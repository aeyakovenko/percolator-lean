import LeanSVM.Verify.HandlerMeets
import Percolator.Insurance.Audit.InsuranceProgram

/-! # `InsuranceModule.dispatch` runs only the handlers of its table -/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.InsuranceModule

theorem onlyListed : Percolator.Insurance.Audit.Program.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  rw [dispatch_rows] at ran
  obtain ⟨long, _, member, _⟩ := ran.row bounds (by decide)
  exact ⟨long, show byteArrayRead ix 0 ∈ rows.map Prod.fst from List.mem_map_of_mem (f := Prod.fst) member⟩

end Percolator.Insurance.Proofs.Program

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.Program."
