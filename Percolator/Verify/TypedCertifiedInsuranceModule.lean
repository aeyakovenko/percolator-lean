import LeanSVM.Verify.CheckedDispatch
import Percolator.InsuranceModule
import Percolator.Insurance.Proofs.WithdrawRealCore

/- Checked InsuranceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.InsuranceModule LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 32296
def expectedSha256Hex : String := "efd08690941d5004fc127eb96fd9619bd955611036a7cc36455b863cdc8ea434"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    InsuranceModule.entrypoint input s = (0, post) ↔ InsuranceModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows := InsuranceModule.rows
checked_dispatch dispatch_eq_of_opcode for InsuranceModule.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_insuranceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 9 as certified_insuranceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- The certified bytes did what the dispatch did, so the withdrawal promises (`Withdraw.Promises`, about runs of
that program, for both kinds of pool) hold of them. -/
theorem certified_insuranceModule_withdraw_sound
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hEntry : InsuranceModule.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Insurance.Audit.Withdraw.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Insurance.Proofs.WithdrawRealCore.promises⟩

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
