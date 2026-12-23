import WdPromS
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.WithdrawPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Rec (Market)
open WithdrawConditions

variable {kind : PoolKind} (d : Audit.Withdraw kind)

theorem onlyAndAlways : Withdraw.OnlyAndAlwaysIfAllowed := by
  refine ⟨?_, fun d => ⟨fun ok => (did d ok).1, works_if d⟩⟩
  exact fun {kind} => Attempt.exactlyOf (inner := Handler.signedEntry (withdrawGate kind) (withdraw kind)
    (withdrawCpi kind) (dupErr := PErr.aliasedAccounts)) (tooMany := Err.invalidArgument) fun d ok =>
    d.row table (row kind) ok (by decide)

theorem pays : Withdraw.PaysThePayout := fun d ok => by
  obtain ⟨may, made⟩ := did d ok
  have core : d.pool.before.percolatorProg = d.core.key := may.1.2.2.2.2.1.2.2.2.2.2.2.2.1
  obtain ⟨one, single, is⟩ := made.called
  rw [data_eq] at is
  exact ⟨one, single, is⟩

/-- `a` with these words written into its data. -/
def withWords (a : ChainAcct) (words : Contract.Words) : ChainAcct :=
  { a with data := DslLifecycle.applyWordsBytes a.data words }

/-- What is written into the receipt. -/
def receiptFields : List Receipt.Put :=
  let left := d.receipt.before.shares - byteArrayReadU64 d.ix 1
  let out := outOf (view d)
  [.shares left, .pendingWithdrawShares out.requested, .withdrawUnlockSlot out.unlockSlot,
    .withdrawRequestSlot out.requestSlot, .exitCapPayout out.limit,
    .minShares (if d.receipt.before.minShares ≤ left then d.receipt.before.minShares else left)]

/-- The two accounts of the program, after the call: only the written fields are new. -/
theorem records (ok : d.ok) :
    d.pool.new = withWords d.pool.old
      (Pool.set [.totalShares (d.pool.before.totalShares - byteArrayReadU64 d.ix 1)]).words ∧
    d.receipt.new = withWords d.receipt.old (Receipt.set (receiptFields d)).words := by
  obtain ⟨may, made⟩ := did d ok
  obtain ⟨⟨count, _, distinct, _, ⟨receipt, _, _, pool, _⟩, _⟩, _⟩ := may
  have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
  have free (i : Fin 10) (apart : i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 7) :
      d.key i ∉ [d.key 3, d.key 4, d.key 5, d.key 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨different _ _ apart.1, different _ _ apart.2.1, different _ _ apart.2.2.1, different _ _ apart.2.2.2⟩
  have first := d.newData ok made.wrote (i := InsuranceModule.Withdraw.pool) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    (free 0 (by decide)) pool.1 Pool.readBytes
  have second := d.newData ok made.wrote (i := InsuranceModule.Withdraw.receipt) (List.mem_ofFn.mpr ⟨1, rfl⟩)
    (free 1 (by decide)) receipt.1 Receipt.readBytes
  rw [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at first second
  exact ⟨first, second⟩

theorem onlyData {R : Type} {a : AttemptAccount R} {words : Contract.Words} (live : a.old.lamports ≠ 0)
    (new : a.new = withWords a.old words) : a.OnlyDataChanges := by
  refine ⟨live, by
    rw [new]
    rfl, ?_⟩
  rw [new]
  exact DslLifecycle.applyWordsBytes_size _ _

theorem stays_record {a : ChainAcct} {pid : Pubkey} (ps : List Receipt.Put)
    (is : IsRecord a pid Receipt.size Receipt.marker) :
    IsRecord (withWords a (Receipt.set ps).words) pid Receipt.size Receipt.marker :=
  ⟨is.1, is.2.1, (DslLifecycle.applyWordsBytes_size _ _).trans is.2.2.1,
    Receipt.set_marker _ _ (Nat.le_of_eq is.2.2.1.symm) is.2.2.2⟩

theorem poolHasFewer : Withdraw.PoolHasFewer := fun d ok => by
  obtain ⟨⟨⟨_, _, _, _, ⟨_, _, _, pool, _⟩, _⟩, _, ⟨_, held, total, _⟩, _⟩, _⟩ := did d ok
  have new := (records d ok).1
  have long : Pool.size.toNat ≤ d.pool.old.data.size := Nat.le_of_eq pool.2.2.1.symm
  have after : d.pool.after = { d.pool.before with
      totalShares := d.pool.before.totalShares - byteArrayReadU64 d.ix 1 } := by
    change Pool.readBytes d.pool.new.data = _
    rw [new]
    exact Pool.readBytes_set _ _ long
  have fewer := Nat.le_trans held total
  refine ⟨?_, ?_, onlyData pool.1 new, ?_⟩
  · rw [after]
  · rw [after]
    change (d.pool.before.totalShares - byteArrayReadU64 d.ix 1).toNat + _ = d.pool.before.totalShares.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fewer)]
    exact Nat.sub_add_cancel fewer
  · rw [new]
    exact ⟨pool.1, pool.2.1, (DslLifecycle.applyWordsBytes_size _ _).trans pool.2.2.1, Pool.set_marker _ _ long
      pool.2.2.2⟩

theorem receiptHasFewer : Withdraw.ReceiptHasFewer := fun {kind} d ok => by
  obtain ⟨⟨⟨_, _, _, _, ⟨receipt, _⟩, _⟩, _, ⟨some_, held, _, _, wait⟩, _⟩, _⟩ := did d ok
  have new := (records d ok).2
  have long : Receipt.size.toNat ≤ d.receipt.old.data.size := Nat.le_of_eq receipt.2.2.1.symm
  let burnt := byteArrayReadU64 d.ix 1
  let left := d.receipt.before.shares - burnt
  have rest : left.toNat + d.shares = d.receipt.before.shares.toNat := by
    change (d.receipt.before.shares - burnt).toNat + _ = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr held)]
    exact Nat.sub_add_cancel held
  have after : d.receipt.after = { d.receipt.before with
      shares := left, pendingWithdrawShares := (outOf (view d)).requested
      withdrawUnlockSlot := (outOf (view d)).unlockSlot, withdrawRequestSlot := (outOf (view d)).requestSlot
      exitCapPayout := (outOf (view d)).limit
      minShares := if d.receipt.before.minShares ≤ left then d.receipt.before.minShares else left } := by
    change Receipt.readBytes d.receipt.new.data = _
    rw [new]
    exact Receipt.readBytes_set _ _ long
  have least : (if d.receipt.before.minShares ≤ left then d.receipt.before.minShares else left) =
      Min.min d.receipt.before.minShares left := rfl
  refine ⟨?_, onlyData receipt.1 new, ?_, fun free => ?_, fun waits => ?_⟩
  · rw [after]
    exact rest
  · rw [new]
    exact stays_record _ receipt
  · have none : (view d).delay = 0 := Classical.not_not.mp free
    rw [after]
    unfold outOf
    simp only [none, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, least]
    rfl
  · obtain ⟨asked, _⟩ := wait waits
    have some_ : (view d).delay ≠ 0 := waits
    have out : outOf (view d) = { payout := UInt64.ofNat (pay (view d)), requested := d.receipt.before.pendingWithdrawShares - burnt, requestSlot := if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else d.receipt.before.withdrawRequestSlot, unlockSlot := if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else d.receipt.before.withdrawUnlockSlot, limit := if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else d.receipt.before.exitCapPayout - UInt64.ofNat (most (view d)) } := by
      unfold outOf
      simp only [some_, ite_false, ne_eq, not_false_eq_true, true_and]
      rfl
    have sub : (d.receipt.before.pendingWithdrawShares - burnt).toNat + d.shares = d.requested := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr asked)]
      exact Nat.sub_add_cancel asked
    rw [after, out, least]
    refine ⟨sub, rfl, ?_⟩
    change (if d.receipt.before.pendingWithdrawShares - burnt = 0 then (0 : UInt64) else
      d.receipt.before.exitCapPayout - UInt64.ofNat (most (view d))).toNat =
      if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else
        d.receipt.before.exitCapPayout.toNat - most (view d)
    split
    · rfl
    · have le : most (view d) ≤ d.receipt.before.exitCapPayout.toNat := share_le asked
      have is := nat (Nat.lt_of_le_of_lt le (UInt64.toNat_lt _))
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [is]; exact le)), is]

theorem othersDoNotLose : Withdraw.OthersDoNotLose := fun d ok => by
  obtain ⟨⟨_, _, ⟨_, held, total, _⟩, _⟩, _⟩ := did d ok
  have le := Nat.le_trans held total
  have part_ : d.payout ≤ d.shares * d.cash / d.total := by
    unfold Audit.Withdraw.payout
    dsimp only
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  refine ⟨Nat.le_trans part_ (share_le le), ?_⟩
  have most_ : d.payout * d.total ≤ d.shares * d.cash :=
    Nat.le_trans (Nat.mul_le_mul_right _ part_) (Nat.div_mul_le_self _ _)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm d.cash d.shares]
  exact Nat.sub_le_sub_left most_ _

end Percolator.Insurance.Proofs.WithdrawPromises
