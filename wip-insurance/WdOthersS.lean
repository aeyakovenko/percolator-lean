import WdSentS
import CallOurs
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.WithdrawPromises
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open WithdrawConditions

theorem others : Withdraw.NothingElseOfOurs := fun {kind} d q ok pool receipt own => by
  have done := (did d ok).1
  obtain ⟨_, _, _, v, new, read, computed⟩ := ((allowed_iff d).mpr done).1
  have other : d.core.key ≠ d.pid := done.1.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  exact (d.signed_calls_keep_ours (fun _ => withdraw kind) table (row kind) (fun _ => safe kind _)
    (fun _ => bounded kind _) (sized kind) other ok read computed (unsigned := fun _ _ _ => rfl)
    (room := room kind)).others d
    (fun i => match i with
      | 0 => pool
      | 1 => receipt) own
end Percolator.Insurance.Proofs.WithdrawPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawPromises." 
