import DepositSentH
import CallOurs
set_option autoImplicit false
namespace Percolator.Insurance.New.DepositProof
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule

theorem others : Deposit.NothingElseOfOurs := fun d q ok pool receipt own => by
  obtain ⟨⟨met, long⟩, -⟩ := did d ok |>.imp (allowed_iff d).mpr id
  obtain ⟨_, _, _, v, b, read, computed⟩ := met
  have other : d.core.key ≠ d.pid := (did d ok).1.1.2.2.2.2.2.2.1.2.2.2.2.2
  exact (d.calls_keep_ours depositH tableD row (safe _) (bounded _) sized (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => rfl) other ok read computed).others d
    (fun i => match i with
      | 0 => pool
      | 1 => receipt) own

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.New."
end Percolator.Insurance.New.DepositProof
