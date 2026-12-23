import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.Hygiene
import Percolator.Insurance.Audit.InsuranceEarning
import Percolator.Insurance.Proofs.CancelPromises
import Percolator.Insurance.Proofs.ClosePromises
import Percolator.Insurance.Proofs.ExitExamples
import Percolator.Insurance.Proofs.InitPoolPromises

/-! Nobody earns for time before the shares were there: every instruction that calls no other program's code. -/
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

end Percolator.Insurance.Proofs.EarningPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.EarningPromises."
