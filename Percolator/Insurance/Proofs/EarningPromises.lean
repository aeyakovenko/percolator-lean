import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.Hygiene
import Percolator.Insurance.Audit.InsuranceEarning
import Percolator.Insurance.Proofs.CancelPromises
import Percolator.Insurance.Proofs.ClosePromises
import Percolator.Insurance.Proofs.ExitExamples
import Percolator.Insurance.Proofs.InitPoolPromises
import Percolator.Insurance.Proofs.WithdrawPromises

/-! Nobody earns for time before the shares were there: every instruction of this program. -/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.EarningPromises

open LeanSVM LeanSVM.Verify
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- What `NobodyEarnsForEarlierTime` says of one address. -/
def Fair (k : Pubkey) : Prop :=
  let old := d.c.acctOrEmpty k
  let new := d.after.acctOrEmpty k
  let was := Receipt.readBytes old.data
  let is_ := Receipt.readBytes new.data
  IsRecord new d.pid Receipt.size Receipt.marker →
  (HoldsReceipt old d.pid →
    is_.pool = was.pool ∧ (is_.startSlot = d.c.slot ∨ is_.startSlot = was.startSlot ∧ earning is_ ≤ earning was)) ∧
  (¬ HoldsReceipt old d.pid → is_.startSlot = d.c.slot)

/-- An account whose data and owner the call left. -/
theorem fair_kept {k : Pubkey} (data : (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data)
    (owner : (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner) : Fair d k := by
  intro record
  have held : HoldsReceipt (d.c.acctOrEmpty k) d.pid := by
    unfold HoldsReceipt
    rw [← data, ← owner]
    exact record.2
  refine ⟨fun _ => ?_, fun none_ => absurd held none_⟩
  rw [data]
  exact ⟨rfl, .inr ⟨rfl, Nat.le_refl _⟩⟩

/-- An account that the instruction does not name. -/
theorem fair_outside (ok : d.ok) {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Fair d k := by
  have same := d.after_of_onlyChanges ok only out
  exact fair_kept d (congrArg ChainAcct.data same) (congrArg ChainAcct.owner same)

/-- An account of which only the lamports changed. -/
theorem fair_paid (ok : d.ok) {k : Pubkey} {lamports : UInt64}
    (paid : d.committed.acctOrEmpty k = { d.c.acctOrEmpty k with lamports }) : Fair d k := by
  intro record
  have same : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_survivor ok record.1
  exact fair_kept d (by rw [same, paid]) (by rw [same, paid]) record

/-- An account that a call may have written, and the handler did not: one of this program kept its data, and one that
    the called program handed over is empty, so it is no receipt. -/
theorem fair_called (ok : d.ok) {k : Pubkey}
    (ours : (d.c.acctOrEmpty k).owner = d.pid → d.committed.acctOrEmpty k =
      { d.c.acctOrEmpty k with lamports := (d.committed.acctOrEmpty k).lamports })
    (given : (d.c.acctOrEmpty k).owner ≠ d.pid → (d.committed.acctOrEmpty k).owner = d.pid → ∀ i,
      i < (d.committed.acctOrEmpty k).data.size → i < 10240 → (d.committed.acctOrEmpty k).data.get! i = 0) :
    Fair d k := by
  by_cases own : (d.c.acctOrEmpty k).owner = d.pid
  · exact fair_paid d ok (ours own)
  · intro record
    have same : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_survivor ok record.1
    rw [same] at record
    obtain ⟨_, owner, size, marker⟩ := record
    have size : (d.committed.acctOrEmpty k).data.size = Receipt.size.toNat := size
    have large : 4 ≤ Receipt.size.toNat ∧ Receipt.size.toNat ≤ 10240 := by decide
    have zero (i : Nat) (few : i < 4) : byteArrayRead (d.committed.acctOrEmpty k).data i = 0 :=
      given own owner i (by omega) (by omega)
    have blank : byteArrayReadU32 (d.committed.acctOrEmpty k).data 0 = 0 := by
      unfold byteArrayReadU32
      simp only [zero _ (by decide : 0 < 4), zero _ (by decide : 0 + 1 < 4), zero _ (by decide : 0 + 2 < 4),
        zero _ (by decide : 0 + 3 < 4)]
      decide
    exact absurd (blank.symm.trans marker) (by decide)

end

theorem cancel (d : Cancel) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := CancelPromises.cancel_promises
  obtain ⟨only, _, _⟩ := promises.2.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro _
    have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ := promises.2.1 d ok
    have allowed := (promises.1.2 d).mp ok
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [after]
      exact ⟨rfl, .inl rfl⟩
    · rw [after]
  · exact fair_outside d ok only (by simpa using is_)

theorem request (d : Request) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := ExitExamples.request_promises
  obtain ⟨only, _⟩ := promises.2.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro _
    have after := (promises.2.1 d ok).1
    change Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ at after
    have none_ : d.receipt.before.pendingWithdrawShares = 0 := ((promises.1.2 d).mp ok).2.2.2.2.2.2.2.1
    refine ⟨fun _ => ?_, fun absent => ?_⟩
    · rw [after]
      refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
      change _ - d.amount.toNat ≤ _ - d.receipt.before.pendingWithdrawShares.toNat
      rw [none_]
      exact Nat.sub_le_sub_left (Nat.zero_le _) _
    · exact absurd ((promises.1.2 d).mp ok).1.2.2.2.2.2.1.2 absent
  · exact fair_outside d ok only (by simpa using is_)

theorem forfeit (d : Forfeit) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := ExitExamples.forfeit_promises
  obtain ⟨only, poolData, _, poolRecord, _⟩ := promises.2.2.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro _
    have after := promises.2.1 d ok
    change Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ at after
    have held := ((promises.1.2 d).mp ok).1.2.2.2.2.2.1.2
    refine ⟨fun _ => ?_, fun absent => absurd held absent⟩
    rw [after]
    refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    change (0 : Nat) - _ ≤ _
    rw [Nat.zero_sub]
    exact Nat.zero_le _
  · by_cases pool : k = d.pool.key
    · subst pool
      intro record
      have size : d.pool.new.data.size = Pool.size.toNat := poolRecord.2.2.1
      exact absurd (record.2.2.1.symm.trans size) (by decide)
    · exact fair_outside d ok only (by simp [is_, pool])

theorem close (d : CloseReceipt) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := ClosePromises.close_promises
  obtain ⟨closed, paid, only, _⟩ := promises.2.1 d ok
  by_cases is_ : k = d.receipt.key
  · subst is_
    intro record
    have same : d.after.acctOrEmpty d.receipt.key = d.committed.acctOrEmpty d.receipt.key :=
      d.after_survivor ok record.1
    exact absurd (same ▸ record.1) (fun alive => alive closed.1)
  · by_cases owner : k = d.owner.key
    · subst owner
      exact fair_paid d ok paid
    · exact fair_outside d ok only (by simp [is_, owner])

theorem initPool {kind : PoolKind} (d : InitPoolCall kind) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  have promises := InitPoolPromises.promises
  obtain ⟨only, _, paid⟩ := promises.2.2.1 kind d ok
  by_cases pool : k = d.pool.key
  · subst pool
    intro record
    have size := (promises.2.1 kind d ok).2.1.2.2.1
    exact absurd (record.2.2.1.symm.trans size) (by decide)
  · by_cases payer : k = d.payer.key
    · subst payer
      exact fair_paid d ok paid.2
    · exact fair_outside d ok only (by simp [pool, payer])

theorem deposit (d : Deposit) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  by_cases receipt : k = d.receipt.key
  · subst receipt
    intro _
    have after : Receipt.readBytes (d.after.acctOrEmpty d.receipt.key).data = _ :=
      (DepositPromises.receipt_has_more d ok).1
    have allowed := ((DepositPromises.did d ok).1).1
    refine ⟨fun held => ?_, fun _ => ?_⟩
    · have same : d.receipt.before.pool = d.pool.key := by
        rcases allowed.2.2.2.2.2.1 with first | used
        · exact absurd (first.1.symm.trans held.2.2) (by decide)
        · exact used.2.1
      rw [after]
      exact ⟨same.symm, .inl rfl⟩
    · rw [after]
  · by_cases pool : k = d.pool.key
    · subst pool
      intro record
      have size : d.pool.new.data.size = Pool.size.toNat := (DepositPromises.pool_has_more d ok).2.2.2.2.2.1
      exact absurd (record.2.2.1.symm.trans size) (by decide)
    · obtain ⟨_, _, kept⟩ := DepositPromises.ours_kept d ok
      have apart : ∀ i, k ≠ d.inputs.key ((InsuranceModule.deposit d.c.slot).targets i) := fun i => match i with
        | 0 => pool
        | 1 => receipt
      exact fair_called d ok (fun own => (kept.others d apart own).1)
        (fun own now i inside small => kept.given d apart own now inside small)

theorem withdraw {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) : NobodyEarnsForEarlierTime d := fun k => by
  change Fair d k
  by_cases receipt : k = d.receipt.key
  · subst receipt
    intro _
    obtain ⟨fewer, _, _, plain, queued⟩ := WithdrawPromises.receiptHasFewer d ok
    have held := (WithdrawPromises.did d ok).1.1.2.2.2.2.1.2
    refine ⟨fun _ => ?_, fun absent => absurd held absent⟩
    change d.receipt.after.pool = d.receipt.before.pool ∧ (d.receipt.after.startSlot = d.c.slot ∨
      d.receipt.after.startSlot = d.receipt.before.startSlot ∧ earning d.receipt.after ≤ earning d.receipt.before)
    unfold earning
    by_cases waits : d.waits
    · obtain ⟨left, new, _⟩ := queued waits
      have left : d.receipt.after.pendingWithdrawShares.toNat + d.shares =
        d.receipt.before.pendingWithdrawShares.toNat := left
      refine ⟨by rw [new], .inr ⟨by rw [new], ?_⟩⟩
      omega
    · have new := plain waits
      have same : d.receipt.after.pendingWithdrawShares = d.receipt.before.pendingWithdrawShares := by rw [new]
      refine ⟨by rw [new], .inr ⟨by rw [new], ?_⟩⟩
      rw [same]
      omega
  · by_cases pool : k = d.pool.key
    · subst pool
      intro record
      have size : d.pool.new.data.size = Pool.size.toNat := (WithdrawPromises.poolHasFewer d ok).2.2.2.2.2.1
      exact absurd (record.2.2.1.symm.trans size) (by decide)
    · obtain ⟨_, _, kept⟩ := WithdrawPromises.ours_kept d ok
      have apart : ∀ i, k ≠ d.inputs.key ((InsuranceModule.withdraw kind d.c.slot).targets i) := fun i => match i with
        | 0 => pool
        | 1 => receipt
      exact fair_called d ok (fun own => (kept.others d apart own).1)
        (fun own now i inside small => kept.given d apart own now inside small)

/-- An attempt that passes this many accounts, as one of the operation. -/
def named {op : UInt8} (d : Attempt InsuranceModule.dispatch op 0) {n : Nat} (count : d.metas.length = n) :
    Attempt InsuranceModule.dispatch op n := { d with enough := Nat.le_of_eq count.symm }

theorem nobody_earns_earlier : NobodyEarnsEarlier := fun op d ok => by
  have ran : RanCalling (CheckedDispatch.dispatchRows InsuranceModule.rows PErr.invalidInstruction) d.c d.metas d.sg
      d.ix d.pid d.committed d.calls := dispatch_rows ▸ d.ran ok
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran (by decide)
  rw [d.opcode.2] at member
  simp only [InsuranceModule.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact initPool (kind := .insurance) (named d ((InitPoolPromises.promises.1.1 .insurance) d ok)) ok
  · exact deposit (named d (DepositPromises.only_and_always.1 d ok)) ok
  · exact withdraw (kind := .insurance) (named d ((WithdrawPromises.onlyAndAlways.1 .insurance) d ok)) ok
  · exact close (named d (ClosePromises.close_promises.1.1 d ok)) ok
  · exact request (named d (ExitExamples.request_promises.1.1 d ok)) ok
  · exact cancel (named d (CancelPromises.cancel_promises.1.1 d ok)) ok
  · exact forfeit (named d (ExitExamples.forfeit_promises.1.1 d ok)) ok
  · exact initPool (kind := .buffer) (named d ((InitPoolPromises.promises.1.1 .buffer) d ok)) ok
  · exact withdraw (kind := .buffer) (named d ((WithdrawPromises.onlyAndAlways.1 .buffer) d ok)) ok

end Percolator.Insurance.Proofs.EarningPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.EarningPromises."
