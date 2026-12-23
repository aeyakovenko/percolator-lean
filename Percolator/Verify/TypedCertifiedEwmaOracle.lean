import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedEwmaAndOcoSpecs

/- Checked EwmaOracle handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEwmaOracle
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView LeanSVM.Math
open Percolator Percolator.EwmaOracle
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 65184
def expectedSha256Hex : String := "ac8154da12b17485d63c0b5bb5d960f7c2e47ad79d45d873fee3aec69a24bb13"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EwmaOracle.entrypoint input s = (0, post) ↔ EwmaOracle.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitEwmaOracle), (1, handleCrank),
    (2, handleTriggerSettle)]
checked_dispatch dispatch_eq_of_opcode for EwmaOracle.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_ewmaOracle_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 3 as certified_ewmaOracle_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF initialization theorem for `EwmaOracle.entrypoint` (Op 0). -/
theorem certified_ewmaOracle_init_pins_authorities
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      type_of% (ewmaOracle_init_pins_authorities x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1,
      ewmaOracle_init_pins_authorities x.ptr s post (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- **Certified-ELF crank** (Op 1). The certified bytes did what the dispatch did, so the crank
sentences (`EwmaCrankProgram.CrankProgram`, about runs of that dispatch) and the step bound hold of
them. -/
theorem certified_ewmaOracle_crank_sound
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      type_of% ewmaOracle_crank_price_clamp_and_horizon :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, ewmaOracle_crank_price_clamp_and_horizon⟩

end Percolator.Verify.TypedCertifiedEwmaOracle
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEwmaOracle."
