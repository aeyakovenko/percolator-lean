/-
  Percolator.InsuranceModule
  Formally verified, standalone, zero-admin-key Insurance LP Share-Pool Program
  for `percolator-lean` (`insurance_module.so`).

  Design:
  1. `CreateMarket` in Core `Percolator.Program` immutably pins `Mkt.insuranceAuth = poolPda`,
     where `poolPda = PDA(["ins_pool", mkt.key, cooldownSlots_le], insModuleProg)`.
  2. `InitPool` (Op 0): One-shot immutable setup verifying `pool` is the exact off-curve PDA
     `SHA-256("ins_pool" || mkt.key || cooldownSlots_le || bump || selfProg || "ProgramDerivedAddress")`,
     owned by this program, fresh (`magic == 0`), and bound to genuine Core `(dex, mkt, quoteMint)`
     with `mkt.insuranceAuth == pool.key`.
  3. `Deposit` (Op 1): Permissionless LP deposit with zero `insFronted` dilution (Issue `#252`):
     - For insurance pools (`kind = 0`), requires `mkt.insFronted == 0` (`PErr.nonzeroState`) BEFORE
       CPI and reads live liquid NAV `I` (`mkt.insurance`, or `mkt.buffer` for `kind = 1`).
     - The first deposit adds `DEAD_INS_SHARES = 1_000` shares (plus one per unit of `nav` already there) to
       `pool.totalShares` that it credits to no receipt, against ERC-4626 donation inflation.
     - Subsequent deposits mint `floor(amount * totalShares / nav)`, so the price of an old share does not fall.
     - CPIs into Core `Op 8 DepositInsurance(amount)` forwarding `owner` as signer.
  4. `Withdraw` (Op 2): LP exit once the pool's waiting times are over, also while `mkt.insFronted > 0`.
     - Enforces optional `cooldownSlots` (`curSlot >= lastDepositSlot + cooldownSlots`).
     - Cash-only pro-rata payout: `payout = floor(burnShares * I / totalShares) <= I`!
     - `insFronted > 0` does not stop a withdrawal, but it pays from the cash that is there: whoever
       leaves gives up their part of later repayments of `F` to those who stay. The cash per share of
       those who stay does not fall. A payout also needs Core to accept the call.
     - If `payout > 0`, PDA-signed CPI (`invoke_signed`) into Core `Op 9 WithdrawInsurance(payout)`.
  5. `CloseReceipt` (Op 3): Reclaims 100% rent lamports of an empty (`shares == 0`) `InsReceipt`. It takes
     exactly two accounts, the receipt and its owner. The address holds nothing afterwards, so later
     instructions of the same transaction find no receipt there.
  6. `minShares` deposit slippage guard (a required field of the 17-byte `Deposit`, 0 for no floor,
     error `IErr.minSharesNotMet`), checked before any state write or CPI.
  7. Optional bank-run-resistant queued exits: `InitPool` may bind `withdrawDelaySlots > 0` into a
     5-seed PDA `["ins_pool", mkt.key, cooldownSlots_le, withdrawDelaySlots_le, bump]` (a zero delay keeps
     the legacy 4-seed address). `RequestWithdraw` (Op 4) queues shares without burning them (the LP
     stays exposed to losses), `CancelWithdraw` (Op 5) clears the queue, and `Withdraw` then needs
     `0 < burn <= pending` and `curSlot >= unlockSlot`.
  8. Reincarnation guard (Issue #54 #5, `F3`): `InitPool` binds `pool.marketId := mkt.marketId`. `Deposit`
     rejects a live Core market whose `marketId` differs (`PErr.marketMismatch`), while `RequestWithdraw` and
     `Withdraw` treat a live market with mismatched `marketId` as 0 NAV / 0 cash (zero Core CPI, burns shares,
     unlocks `CloseReceipt` rent reclaim). A resolved market closed via Core `Op 19` and re-created at the
     SAME pubkey gets a fresh `marketId` from `Dex.nextMarketId`, so it can never inherit an old pool PDA.
-/
import Percolator.Insurance.Impl.CancelDsl
import Percolator.Insurance.Impl.CloseDsl
import Percolator.Insurance.Impl.RequestDsl
import Percolator.Insurance.Impl.ForfeitDsl
import LeanSVM.Math
import Percolator.Insurance.Impl.DepositDsl
import Percolator.Insurance.Impl.InsuranceDsl

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

theorem ins_layout_sizes_valid :
    InsPoolOff.quoteMint + 32 ≤ InsPoolOff.size ∧ InsPoolOff.size % 8 == 0 ∧
    InsRecOff.owner + 32 ≤ InsRecOff.size ∧ InsRecOff.size % 8 == 0 ∧
    InsPoolOff.withdrawDelaySlots + 8 ≤ InsPoolOff.marketId ∧ InsPoolOff.marketId + 8 ≤ InsPoolOff.size ∧
    InsRecOff.minShares + 8 ≤ InsRecOff.size := by
  decide

/-! ### Pure Share-Pool & Cash-Only Exit Formal Proofs (0 `sorry`, 0 custom axioms) -/

/-- Exact shares minted on deposit `amount` at combined NAV `nav = I + F`. -/
def insDepositMintNat (totSh nav amount : Nat) : Nat :=
  if totSh = 0 then
    amount - DEAD_INS_SHARES.toNat
  else if nav = 0 then
    0
  else
    (amount * totSh) / nav

/-- Exact cash-only pro-rata payout on burning `burnShares` against unencumbered cash `I`. -/
def insWithdrawPayoutNat (burnShares ins totSh : Nat) : Nat :=
  if totSh = 0 then 0 else (burnShares * ins) / totSh

/-- **THEOREM 1 (`firstDeposit_locks_dead_shares`)**:
    On the first deposit (`amount > DEAD_INS_SHARES`), `minted = amount - DEAD_INS_SHARES > 0`
    and `newTotalShares = nav + amount`, at least `DEAD_INS_SHARES` more than was minted. -/
theorem firstDeposit_locks_dead_shares (nav amount : Nat) (hAmt : amount > DEAD_INS_SHARES.toNat) :
    let minted := insDepositMintNat 0 nav amount
    let newTotSh := nav + amount
    minted > 0 ∧ minted + DEAD_INS_SHARES.toNat ≤ newTotSh ∧ DEAD_INS_SHARES.toNat ≤ newTotSh - minted := by
  dsimp only [insDepositMintNat]
  simp only [↓reduceIte]
  omega

/-- **THEOREM 2 (`subsequent_deposit_zero_dilution`)**:
    For any subsequent deposit (`totSh > 0`) priced at any `nav = I + F > 0`, floor rounding never favors
    the new LP: `minted * (I + F) ≤ amount * totSh`. `Deposit` refuses an insurance pool while `F > 0`. -/
theorem subsequent_deposit_zero_dilution (totSh ins fronted amount : Nat)
    (hTot : totSh > 0) (hNav : ins + fronted > 0) :
    insDepositMintNat totSh (ins + fronted) amount * (ins + fronted) ≤ amount * totSh := by
  unfold insDepositMintNat
  have h1 : totSh ≠ 0 := by omega
  have h2 : ins + fronted ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Nat.div_mul_le_self (amount * totSh) (ins + fronted)

/-- **THEOREM 3 (`withdraw_cash_only_le_I_and_liveness`)**:
    For ANY LP burning `burnShares ≤ receiptShares ≤ totSh - DEAD_INS_SHARES`:
    1. The payout does not exceed the cash that is there: `payout ≤ I`.
    2. At least `DEAD_INS_SHARES` shares remain: `totSh - burnShares ≥ DEAD_INS_SHARES`.
    This is arithmetic. That a withdrawal succeeds is `WithdrawLive`. -/
theorem withdraw_cash_only_le_I_and_liveness (burnShares ins totSh : Nat)
    (hLive : burnShares + DEAD_INS_SHARES.toNat ≤ totSh) :
    insWithdrawPayoutNat burnShares ins totSh ≤ ins ∧
    DEAD_INS_SHARES.toNat ≤ totSh - burnShares := by
  unfold insWithdrawPayoutNat
  have hPos : 0 < totSh := by
    have : DEAD_INS_SHARES.toNat = 1_000 := rfl
    omega
  have hNe : totSh ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hMul : burnShares * ins ≤ totSh * ins := Nat.mul_le_mul_right ins (by omega)
  have hDiv : (burnShares * ins) / totSh ≤ ins := by
    have := Nat.div_le_div_right (c := totSh) hMul
    rwa [Nat.mul_div_cancel_left ins hPos] at this
  exact ⟨hDiv, by omega⟩

/-- **THEOREM 4 (`staying_lp_cash_per_share_non_decreasing`)**:
    When a departing LP burns `b` shares (`0 < b < S`) for cash-only `payout = floor(b * I / S)`,
    the staying LPs' cash-per-share ratio does not decrease:
      `(I - payout) * S ≥ I * (S - b)`. -/
theorem staying_lp_cash_per_share_non_decreasing (b ins totSh : Nat)
    (hLe : b ≤ totSh) (hPos : totSh > 0) :
    (ins - insWithdrawPayoutNat b ins totSh) * totSh ≥ ins * (totSh - b) := by
  unfold insWithdrawPayoutNat
  have hNe : totSh ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hDm : (b * ins) / totSh * totSh ≤ b * ins := Nat.div_mul_le_self (b * ins) totSh
  have hPayLe : (b * ins) / totSh ≤ ins := by
    have hMul : b * ins ≤ totSh * ins := Nat.mul_le_mul_right ins hLe
    have := Nat.div_le_div_right (c := totSh) hMul
    rwa [Nat.mul_div_cancel_left ins hPos] at this
  have h1 : (ins - (b * ins) / totSh) * totSh + (b * ins) / totSh * totSh = ins * totSh := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPayLe]
  have h2 : ins * (totSh - b) + b * ins = ins * totSh := by
    rw [Nat.mul_comm b ins, ← Nat.mul_add, Nat.sub_add_cancel hLe]
  omega

/-! ### 4 Zero-Admin-Key Instructions -/

/-- Peek the `poolKind` byte of the first account (`0` if absent/short); every handler re-validates the
    pool (`checkInsPool`) so a forged byte only selects a path that then fails the owner/magic checks. -/
def peekPoolKind (input : Ptr) : SolanaM UInt8 := do
  let (n, pool, _, _) ← parseIxOnly input
  if n >= 1 && (← AccountView.dataLen pool) > InsPoolOff.poolKind then
    loadU8 (AccountView.dataPtr pool) InsPoolOff.poolKind
  else pure 0

def handleWithdraw (input : Ptr) : SolanaM Unit := do handleWithdrawK (← peekPoolKind input) input

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitPool input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleWithdraw input
  else if op == 3 then closeReceiptEntry input
  else if op == 4 then requestEntry input
  else if op == 5 then cancelEntry input
  else if op == 6 then forfeitEntry input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.InsuranceModule
