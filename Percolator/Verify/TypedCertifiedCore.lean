import LeanSVM.Verify.CheckedDispatch
import Percolator.Core.Program

/- Checked Core handlers. Commit lifting is shared in PromiseCertifiedForward. What a call does is said in
`Percolator/Core/Audit` about `Percolator.Core.program`, the program of this file. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedCore
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.Core
open LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 136128
def expectedSha256Hex : String := "4f7106a10a1d28146d48ff9d9bc40a0b43720619cdd43ddfba6e377e35ad8135"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (Core.program input) s = (0, post) ↔ Core.program input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows := Core.rows
checked_dispatch dispatch_eq_of_opcode for Core.program with rows else Err.invalidInstructionData
  cursor_replay certified_core_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 27 as certified_core_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- A call that succeeds in the program succeeds in the checked ELF, with the same state. -/
theorem certified_core_refines_dispatch_ok
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (ok : Core.program x.ptr s = .ok () post) :
    SolanaM.runEntry (Core.program x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post :=
  ⟨entry_ok_iff.mpr ok, checked_cursor_refines_dispatch_ok art obs ok⟩

/-- A call that the program refuses is refused by the checked ELF. -/
theorem certified_core_refines_dispatch_err {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (refused : Core.program x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedCursorMachineOutcome art x norm post ∧ norm ≠ 0 :=
  checked_cursor_refines_dispatch_err art obs refused

theorem certified_core_chain_txn_commit : CursorChainCommit art Core.program :=
  lift_chain_txn_cursor_to_checked_elf art

end Percolator.Verify.TypedCertifiedCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedCore."
