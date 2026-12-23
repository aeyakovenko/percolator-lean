import Percolator.Vault.Impl.VaultPrice
import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandler

/-!
# Percolator.Vault.Impl.VaultDeposit

Op 2: tokens go into Core, booked to the vault's portfolio, and the owner's receipt gets shares at the stored value per
share. The receipt is a new account, which signs once, or the owner's with nothing queued.
 Each active market's mark has reached its feed (`VaultPrice`).
 Nothing dispatches this entry yet.
-/
namespace Percolator.PercolatorVault.Deposit

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslPubkeyQuery (readKey keyIsZero)
open LeanSVM.Writes (putPubkey)
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue

structure Paying where
  (amount least : UInt64)
  fresh : Bool
  /-- The receipt's first word, its vault and owner accounts' keys, shares, cap, share-slots and last accrual. -/
  head : UInt64
  (vault owner : Pubkey)
  (shares minShares cum last : UInt64)
  /-- Of the receipt's request: queued shares, date, slot and cap. -/
  (pending unlock request cap : UInt64)
  /-- Of the vault: all shares, the deposits so far, the cap and the least first deposit. -/
  (total deposited depositCap minDeposit : UInt64)
  /-- Of the portfolio: free cash and locked margin. -/
  (free locked : UInt64)

structure Minted where
  (shares had total deposited : UInt64)

/- Not inlined: several choices on one condition do not certify. -/
/-- A receipt's word as it was before this deposit: nothing, for a new one. -/
@[noinline] def hadOf (fresh : Bool) (word : UInt64) : UInt64 := if fresh then 0 else word
/-- The magic, and the four reserved bytes that share its word. -/
@[noinline] def firstWord (fresh : Bool) (word : UInt64) : UInt64 :=
  MAGIC_PVREC.toUInt64 ||| (if fresh then 0 else word &&& 0xFFFFFFFF00000000)
@[noinline] def lowest (had old new : UInt64) : UInt64 := if had == 0 || new < old then new else old
@[noinline] def earned (fresh : Bool) (cum shares slot last : UInt64) : UInt64 :=
  if fresh then 0 else accrued cum shares 0 slot last
/-- Core's deposit (Op 6) from the owner's token account into the vault's portfolio, with the owner's signature. -/
def coreDeposit : BoundCpiSpecExt (Fin 10) Paying Minted :=
  BoundCpiSpecExt.unsigned (.account 9) 9 1376 16
    (fun a _ _ => IxBytes.u8 6 (IxBytes.u64 a.amount IxBytes.nil))
    (fun _ _ _ =>
      BoundEntries.cons 4 true false <| BoundEntries.cons 5 true false <| BoundEntries.cons 2 false true <|
      BoundEntries.cons 3 true false <| BoundEntries.cons 6 false false <| BoundEntries.cons 7 true false <|
      BoundEntries.cons 8 false false BoundEntries.nil)

/-- The receipt (account 1) is a new account, which signs, or the owner's own of this vault with nothing queued. -/
@[inline] def ownOrNew {l : Nat} (magic : UInt32) : Query (Fin 10) l Unit := do
  if magic == 0 then
    check (← signer 1) Err.missingRequiredSignature
  else
    check (magic == MAGIC_PVREC) PErr.invalidMagic
    check (← same (.field 1 PvRecOff.vault) (.account 0)) VErr.vaultMismatch
    check (← same (.field 1 PvRecOff.owner) (.account 2)) PErr.ownerMismatch
    check ((← word 1 PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending

/-- Accounts: vault, receipt, owner, source, dex, portfolio, mint, dex vault, token program, Core.
    The markets of the open positions follow. -/
def deposit (now : UInt64) : Handler 2 (Fin 10) 17 Paying Minted where
  targets := fun i => if i = 0 then 0 else 1
  specs := [(0, vaultSpec), (1, { writable := true, owner := .program, minSize := PvRecOff.size }),
    (2, { signer := true }),
    (5, { owner := .account 9, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
          errTag := PErr.invalidMagic })]
  distinct := [(0, 1)]
  errAlias := PErr.aliasedAccounts
  read := do
    exactSize 0 Price.vaultSize
    exactSize 1 PvRecOff.size
    exactSize 5 PflOff.size
    check (← same (.account 9) (.field 0 PvOff.percProg)) VErr.progMismatch
    check (← same (.account 4) (.field 0 PvOff.dex)) PErr.dexMismatch
    check (← same (.account 5) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
    -- The vault's AMM is named already, so a depositor knows who prices the trades.
    check (!(← keyIsZero (.field 5 PflOff.matcherCtx))) VErr.matcherNotAllowed
    check ((← word 0 PvOff.ammExitEpoch) == 0) VErr.withdrawAlreadyPending
    let amount ← arg 1
    let least ← arg 9
    check (amount > 0) PErr.invalidParams
    let magic ← tag 1 PvRecOff.magic
    ownOrNew magic
    (legs (5 : Fin 10)).allSlots fun i => do
      let active ← (legs (5 : Fin 10)).byte i LegOff.active.toNat
      let side ← (legs (5 : Fin 10)).byte i LegOff.side.toNat
      if active != 0 && side != SIDE_FLAT then
        check ((← (legs (5 : Fin 10)).word i LegOff.lastRefreshSlot.toNat) == now) PErr.stalePortfolioLeg
        check ((← (legs (5 : Fin 10)).byte i LegOff.bankruptMark.toNat) == 0) PErr.insufficientMargin
        -- A gain not yet paid to the portfolio would be bought below its worth.
        check ((← (legs (5 : Fin 10)).word i LegOff.posPnl.toNat) == 0) PErr.stalePortfolioLeg
        findTrailing ((legs (5 : Fin 10)).key i LegOff.market.toNat) PErr.stalePortfolioLeg PErr.aliasedAccounts
          { owner := .account (some 9), minSize := Market.size, tag := some (MktOff.magic, MAGIC_MARKET),
            errTag := PErr.invalidMagic } do
          exactSize none Market.size
          let leg := legs (some (5 : Fin 10))
          let kSide ← word none (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          check ((← leg.word i LegOff.entryK.toNat) == kSide) PErr.stalePortfolioLeg
          let oracle ← word none MktOff.lastOracleSlot
          check ((← byte none MktOff.status) != STATUS_ACTIVE || oracle == now) PErr.oracleStale
          check (oracle != now || (← leg.byte i LegOff.postOracle.toNat) == 1) PErr.stalePortfolioLeg
          if (← byte none MktOff.status) == STATUS_ACTIVE then
            Price.reached (some 0) none now
          else
            Pure.pure ()
      else
        Pure.pure ()
    return {
      amount, least
      fresh := magic == 0
      head := ← word 1 PvRecOff.magic
      vault := ← readKey 0
      owner := ← readKey 2
      shares := ← word 1 PvRecOff.shares
      minShares := ← word 1 PvRecOff.minShares
      cum := ← word 1 PvRecOff.cumShareSlots
      last := ← word 1 PvRecOff.lastAccrualSlot
      pending := ← word 1 PvRecOff.pendingWithdrawShares
      unlock := ← word 1 PvRecOff.withdrawUnlockSlot
      request := ← word 1 PvRecOff.withdrawRequestSlot
      cap := ← word 1 PvRecOff.exitCapPayout
      total := ← word 0 PvOff.totalShares
      deposited := ← word 0 PvOff.totalDeposited
      depositCap := ← word 0 PvOff.depositCap
      minDeposit := ← word 0 PvOff.minDeposit
      free := ← word 5 PflOff.capital
      locked := ← word 5 PflOff.totalLockedMm }
  compute := fun a _ => do
    let value ← Scalar.add a.free a.locked
    let after ← Scalar.add value a.amount
    Scalar.require (a.depositCap == 0 || after <= a.depositCap) VErr.capExceeded
    Scalar.require
      (if a.total == 0 then a.minDeposit <= a.amount && DEAD_PV_SHARES < a.amount else 0 < value)
      PErr.insufficientFunds
    let shares ← Scalar.ite (a.total == 0) (Scalar.sub a.amount DEAD_PV_SHARES)
      (Scalar.mulDiv a.amount a.total value)
    Scalar.require (0 < shares && a.least <= shares) VErr.minSharesNotMet
    let total ← Scalar.ite (a.total == 0) (Pure.pure after) (Scalar.add a.total shares)
    return ⟨shares, hadOf a.fresh a.shares, total, satAdd64 a.deposited a.amount⟩
  fields := fun i a slot b =>
    if i = 0 then
      .put PvOff.totalShares b.total <|
      .put PvOff.totalDeposited b.deposited .nil
    else
      -- A new receipt has every field written: nothing of its old bytes stays.
      .put PvRecOff.magic (firstWord a.fresh a.head) <|
      .put PvRecOff.pendingWithdrawShares (hadOf a.fresh a.pending) <|
      .put PvRecOff.withdrawUnlockSlot (hadOf a.fresh a.unlock) <|
      .put PvRecOff.withdrawRequestSlot (hadOf a.fresh a.request) <|
      .put PvRecOff.exitCapPayout (hadOf a.fresh a.cap) <|
      putPubkey PvRecOff.vault a.vault <|
      putPubkey PvRecOff.owner a.owner <|
      .put PvRecOff.shares (b.had + b.shares) <|
      .put PvRecOff.lastDepositSlot slot <|
      .put PvRecOff.startSlot slot <|
      .put PvRecOff.minShares (lowest b.had a.minShares (b.had + b.shares)) <|
      .put PvRecOff.cumShareSlots (earned a.fresh a.cum a.shares slot a.last) <|
      .put PvRecOff.lastAccrualSlot slot .nil
  event := fun a slot b => ⟨EVT_PV_DEPOSIT, a.amount, b.shares, b.had + b.shares, slot⟩
  after := fun a slot b p => coreDeposit.toAfter a slot b p

def depositEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry deposit getClockSlot PErr.aliasedAccounts input

end Percolator.PercolatorVault.Deposit
