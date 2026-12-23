import WdCondS
import Percolator.Insurance.Proofs.Records
import Percolator.Core.Proofs.Records
import LeanSVM.Verify.DslAuto
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.WithdrawConditions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Rec (Market)

theorem row (kind : PoolKind) : (kind.withdrawOp, CheckedDispatch.exactly InsuranceModule.Withdraw.count
    (Handler.signedEntry (withdrawGate kind) (withdraw kind) (withdrawCpi kind) (dupErr := PErr.aliasedAccounts))
    Err.invalidArgument) ∈ rows := by
  cases kind
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem sized (kind : PoolKind) : Handler.WellSized (withdrawCpi kind) := by
  cases kind
  all_goals
    refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
    all_goals
      simp only [withdrawCpi, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
      first
        | decide
        | exact Nat.le_of_ble_eq_true rfl

theorem safe (kind : PoolKind) (now : UInt64) : (withdraw kind now).toUpdateN.Safe := by
  refine (withdraw kind now).safe
    (tSpecs := fun i => if i = 0 then Pool.account { writable := true } else Receipt.account { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => Pool.set_inside _ f hf
    | 1 => exact fun f hf => Receipt.set_inside _ f hf

theorem bounded (kind : PoolKind) (now : UInt64) : (withdraw kind now).toUpdateN.Bounded := by
  cases kind
  all_goals
    refine (withdraw _ now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
    have poolSize : UInt64.ofNat (x.acct InsuranceModule.Withdraw.pool).data.size = Pool.size :=
      (sat _ (.head _)).exactSize _ rfl
    have receiptSize : UInt64.ofNat (x.acct InsuranceModule.Withdraw.receipt).data.size = Receipt.size :=
      (sat _ (.tail _ (.head _))).exactSize _ rfl
    have mktSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).minSize
      (by decide))
    change 17 ≤ x.ix.size at long
    simp only [withdraw]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InsuranceModule.Withdraw.pool).data.size).toNat
         rw [poolSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InsuranceModule.Withdraw.receipt).data.size).toNat
         rw [receiptSize]
         decide)
      | exact Nat.le_trans (by decide) mktSize
      | exact Nat.le_trans (show _ ≤ 17 by decide) long

theorem size_small {n : Nat} {op : UInt8} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (i : Fin n) :
    (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

/-- The spec of a record of the program `core`, at least this long. -/
theorem sat_foreign {n : Nat} {op : UInt8} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (i core : Fin n)
    (w : Bool) (size : UInt64) (mark : UInt32) (e : UInt64) (some_ : 0 < size) : AccountSpec.Sat d.inputs i
      { writable := w, owner := .account core, minSize := size, tag := some (0, mark), errTag := e } ↔
      (w = true → metaIsWritable d.metas (d.key i) = true) ∧
      IsRecordOf (d.key core) (d.c.acctOrEmpty (d.key i)) size mark := by
  have sized : size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size_small d i)]
  constructor
  · exact fun s => ⟨s.writable, s.lamports rfl, s.owner, sized.mp (s.minSize some_), s.tag 0 mark rfl⟩
  · rintro ⟨writes, live, owned, long, tagged⟩
    refine ⟨writes, nofun, owned, fun _ => sized.mpr long, fun off v same => (nomatch same), fun off v same => ?_,
      fun _ => live, fun m same => (nomatch same)⟩
    cases same
    exact tagged

theorem specs_iff {kind : PoolKind} (d : Audit.Withdraw kind) :
    (∀ p ∈ (withdraw kind d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.pool.writable ∧ IsRecord d.pool.old d.pid Pool.size Pool.marker) ∧
      (d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker) ∧ d.owner.signed ∧
      d.dex.writable ∧ (d.mkt.writable ∧ IsRecordOf d.core.key d.mkt.old Market.size Market.marker) ∧
      d.dest.writable ∧ d.vault.writable := by
  spec_facts [withdraw, Pool.account, Pool.accountOf, Receipt.account, Receipt.accountOf]
  rw [sat_foreign d _ _ _ _ _ _ (by decide)]
  simp only [true_implies]
  exact Iff.rfl

/-- What the handler reads. -/
def view {kind : PoolKind} (d : Audit.Withdraw kind) : WithdrawV where
  shares := byteArrayReadU64 d.ix 1
  least := byteArrayReadU64 d.ix 9
  held := d.receipt.before.shares
  total := d.pool.before.totalShares
  cash := byteArrayReadU64 d.mkt.old.data (poolCashOff kind.byte).toNat
  cooldown := d.pool.before.cooldownSlots
  delay := d.pool.before.withdrawDelaySlots
  lastDeposit := d.receipt.before.lastDepositSlot
  requested := d.receipt.before.pendingWithdrawShares
  requestSlot := d.receipt.before.withdrawRequestSlot
  unlockSlot := d.receipt.before.withdrawUnlockSlot
  limit := d.receipt.before.exitCapPayout
  oldMin := d.receipt.before.minShares

theorem reads_iff {kind : PoolKind} (d : Audit.Withdraw kind) (v : WithdrawV) :
    (withdraw kind d.c.slot).read.eval d.inputs = .ok v ↔ d.core.key ≠ d.pid ∧
      d.pool.before.poolKind = kind.byte ∧ d.pool.before.dex = d.dex.key ∧ d.pool.before.market = d.mkt.key ∧
      d.pool.before.quoteMint = d.mint.key ∧ d.pool.before.percolatorProg = d.core.key ∧
      d.pool.before.marketId = d.mkt.before.marketId ∧ d.receipt.before.pool = d.pool.key ∧
      d.receipt.before.owner = d.owner.key ∧ (d.token.key = splTokenProgId ∨ d.token.key = splToken2022ProgId) ∧
      view d = v := by
  simp only [withdraw]
  query_ok [Pool.eval_q.poolKind, Pool.q.dex, Pool.q.market, Pool.q.quoteMint, Pool.q.percolatorProg,
    Pool.eval_q.marketId, Market.eval_q.marketId, Receipt.q.pool, Receipt.q.owner, Query.arg, Receipt.eval_q.shares,
    Pool.eval_q.totalShares, Pool.eval_q.cooldownSlots, Pool.eval_q.withdrawDelaySlots, Receipt.eval_q.lastDepositSlot,
    Receipt.eval_q.pendingWithdrawShares, Receipt.eval_q.withdrawRequestSlot, Receipt.eval_q.withdrawUnlockSlot,
    Receipt.eval_q.exitCapPayout, Receipt.eval_q.minShares, keyEqConst, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

theorem gate_iff {kind : PoolKind} (d : Audit.Withdraw kind) (own : d.pool.old.owner = d.pid)
    (market : d.pool.before.market = d.mkt.key) :
    (withdrawGate kind).matchesPda d.inputs = true ↔ d.PoolCanSign := by
  have seeds : (poolSigns kind).flatBytes d.inputs = poolSeeds kind d.pool.before.market d.pool.before.cooldownSlots
      d.pool.before.withdrawDelaySlots := by
    rw [market]
    unfold poolSeeds
    rw [List.append_assoc, List.append_assoc]
    rfl
  refine ((poolSigns kind).storedBump_matches_iff_valid _ _ _).trans ?_
  refine (and_iff_right own).trans ?_
  refine ((poolSigns kind).validFor_iff _ _).trans ?_
  rw [seeds]
  exact Iff.rfl

end Percolator.Insurance.Proofs.WithdrawConditions
