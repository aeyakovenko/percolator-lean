import OldCall
import Percolator.Insurance.Audit.InsuranceWithdraw
set_option autoImplicit false
/-! The old statements about `Withdraw` (Audit/InsuranceCpi.lean, main at f82c8ed5), on the new market record and with
the opcode of the pool's kind. What else is different is said at each one. -/
namespace Percolator.Insurance.Old.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit

/-- Copied from `AbstractInsuranceSpecsModel`. -/
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt m : Nat) (res : Bool) (hNav : 0 < I + F) (hM : m ≤ (amt * S) / (I + F)) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + m, res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (hLt : b < S) (hP : p ≤ (b * I) / S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)

/-- `insMktMatchesPool` -/
def Matches (c : Chain) (pool mkt : Pubkey) : Prop :=
  let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
  (c.acctOrEmpty mkt).owner = p.core ∧ Percolator.Rec.Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size ∧
  byteArrayReadU32 (c.acctOrEmpty mkt).data 0 = Percolator.Rec.Market.marker ∧
  (Percolator.Rec.Market.readBytes (c.acctOrEmpty mkt).data).marketId = p.marketId
open Classical in
/-- `insWithdrawCash` -/
noncomputable def cash (c : Chain) (pool mkt : Pubkey) : UInt64 :=
  if Matches c pool mkt then
    let m := Percolator.Rec.Market.readBytes (c.acctOrEmpty mkt).data
    if (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind == 0 then m.insurance else m.buffer
  else 0
/-- `insWithdrawPayout` -/
noncomputable def payout (c : Chain) (pool receipt mkt : Pubkey) (burn : UInt64) : UInt64 :=
  let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
  let r := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
  let live := UInt64.ofNat (floorMulDivNat burn.toNat (cash c pool mkt).toNat p.totalShares.toNat)
  let cap := if p.delay > 0 then UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
    else 0xFFFFFFFFFFFFFFFF
  if live <= cap then live else cap

/-- Different: the called program obeys Solana's rules (`CpiPolicyNested`). The old one spoke of an unlinked program
only. 9 bytes of data are refused now, so 17 are there. Another account at the end is refused, so `rest` is gone. -/
def CashOnlyAndBounds : Prop :=
  ∀ (kind : PoolKind) c pid ms sg ix cpi linked, AgaveTxBounds c ms sg ix → CpiPolicyNested pid cpi →
    PinnedUnlinked linked → 0 < ix.size → byteArrayRead ix 0 = kind.withdrawOp →
    insCpiOkL c pid ms sg ix cpi linked = true →
    ∃ pool receipt owner dex mkt dest mint vault tok core p' r',
      ms = [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core] ∧ 17 ≤ ix.size ∧
      let burn := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let cash := cash c pool.key mkt.key
      let payout := payout c pool.key receipt.key mkt.key burn
      let after := runInsCpiL c pid ms sg ix cpi linked
      owner.key ∈ sg ∧ PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
      RecBound c pid receipt.key pool.key owner.key ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ p0.totalShares ∧
      (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) ∧
      (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) ∧
      payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat ∧ payout ≤ cash ∧
      (p0.delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat) ∧
      byteArrayReadU64 ix 9 ≤ payout ∧ 0 < payout ∧
      cash.toNat * (p0.totalShares.toNat - burn.toNat) ≤ (cash.toNat - payout.toNat) * p0.totalShares.toNat ∧
      after.accts pool.key = some p' ∧ after.accts receipt.key = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
      InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0
/-- Different: as above. The cases of the old statement that no longer exist are refusals of more. -/
def RejectsInvalidCall : Prop :=
  ∀ (kind : PoolKind) c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi linked,
    let ms := pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    let burn := byteArrayReadU64 ix 1
    AgaveTxBounds c ms sg ix → CpiPolicyNested pid cpi → PinnedUnlinked linked →
    0 < ix.size → byteArrayRead ix 0 = kind.withdrawOp →
    (owner.key ∉ sg ∨ r0.owner ≠ owner.key ∨ p0.totalShares < r0.shares ∨ ix.size < 17 ∨ burn = 0 ∨ r0.shares < burn ∨
      payout c pool.key receipt.key mkt.key burn < byteArrayReadU64 ix 9 ∨
      (0 < p0.cooldown ∧ c.slot.toNat < r0.depositSlot.toNat + p0.cooldown.toNat) ∨
      (0 < p0.delay ∧ (r0.pending = 0 ∨ r0.pending < burn ∨ c.slot < r0.unlock))) →
    insCpiOkL c pid ms sg ix cpi linked = false

/-- What the old statements ask before a payment (`PoolBound`, `RecBound`, `InsLive`, the timers, `WithdrawPayPre`
without Core's own conditions), for all ten accounts by key. Different: the pool has exactly the size of a pool, its
address is the one that `InitPool` finds now, Core is another program, and the market is there. -/
structure Ready (kind : PoolKind) (c : Chain) (pid pool receipt owner dex mkt dest mint vault tok core : Pubkey) :
    Prop where
  live_ : InsLive c (withdrawMetas pool receipt owner dex mkt dest mint vault tok core)
  pool_ : PoolBound c pid pool core dex mkt mint
  size_ : (c.acctOrEmpty pool).data.size = Rec.Pool.size.toNat
  receipt_ : RecBound c pid receipt pool owner
  kind_ : (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind = kind.byte
  token_ : tok = poolTokenProg
  apart : core ≠ pid
  signs : let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
    DslPdaExt.IsProgramAddress (u32ToLeBytes kind.tag ++ pubkeyToBytes mkt ++ u64ToLeBytes p.cooldown ++
      u64ToLeBytes p.delay) p.bump pid pool
  there : Matches c pool mkt

/-- `WithdrawSettled`. Different: the tokens and the market are read right after the instruction (`Attempt.committed`),
and that they moved needs the real Core. The totals of the dex are gone from Core. -/
def Settled (kind : PoolKind) (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (pool receipt mkt dest mint vault core : Pubkey)
    (pay : UInt64) (pExp : InsPoolView) (rExp : InsReceiptView) : Prop :=
  let after := runInsCpiL c pid ms sg ix cpi linked
  (∃ p' r', after.accts pool = some p' ∧ after.accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = pExp ∧ InsReceiptView.readBytes r'.data = rExp) ∧
  (Deployed core Percolator.Core.program cpi linked →
    ∃ post, dispatch ACC_MEM_LO (Proofs.DepositRun.start c ms sg ix pid cpi linked) = .ok () post ∧
      let now := commitIx c ms sg post
      Transferred c now mint vault dest vault pay ∧
      cashIn kind (Percolator.Core.Audit.marketAt now mkt) + pay.toNat =
        cashIn kind (Percolator.Core.Audit.marketAt c mkt))

/-- `WithdrawLive`. Different: the least that is accepted is named. That Core accepts is assumed for the new call. -/
def Live : Prop :=
  ∀ (kind : PoolKind) c pid pool receipt owner dex mkt dest mint vault tok core sg ix cpi linked,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let burn := byteArrayReadU64 ix 1
    let pay := payout c pool receipt mkt burn
    ∀ (bounds : AgaveTxBounds c ms sg ix) (op : 0 < ix.size ∧ byteArrayRead ix 0 = kind.withdrawOp)
      (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked),
    (ms.map TxAccMeta.key).Nodup → owner ∈ sg → 17 ≤ ix.size →
    Ready kind c pid pool receipt owner dex mkt dest mint vault tok core →
    0 < burn → burn ≤ r0.shares → r0.shares ≤ p0.totalShares →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) →
    (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) →
    0 < byteArrayReadU64 ix 9 → byteArrayReadU64 ix 9 ≤ pay →
    Percolator.Insurance.Audit.Withdraw.CoreAccepts (kind := kind)
      (asCall 10 (ms := ms) bounds (Nat.le_refl 10) op policy unlinked) →
    insCpiOkL c pid ms sg ix cpi linked = true ∧
    Settled kind c pid ms sg ix cpi linked pool receipt mkt dest mint vault core pay (withdrawnPool burn p0)
      (withdrawnReceipt p0 burn r0)
end Percolator.Insurance.Old.Withdraw
