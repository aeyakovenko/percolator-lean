import LeanSVM.Verify.CheckedDispatch
import Percolator.Matchers.Proofs.LimitPromises

/- Checked Limit book handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedLimitMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.LimitBook
open LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 26136
def expectedSha256Hex : String := "207a6e9a801c3edb8847a0997b707da7d2c504f00680a1ee71c7b9010ad16d61"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (LimitBook.entry input) s = (0, post) ↔ LimitBook.entry input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows := LimitBook.rows
checked_dispatch dispatch_eq_of_opcode for LimitBook.entry with rows else PErr.invalidInstruction
  cursor_replay certified_limitMatcher_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 6 as certified_limitMatcher_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop} {x : Input}

/-- The certified ELF cancels as the promise says. For every `CancelOrder` call of a transaction that succeeds, the
checked machine run agrees with the program, the named order is emptied on the chain and nothing else changes
(`Cancel.Effect`). Every real call starts from a serialized transaction, so this covers all real use. It says nothing
about memory that no transaction can produce. -/
theorem certified_limitMatcher_cancel_clears_slot (d : LimitBook.Audit.Cancel)
    (obs : CheckedCursorRuntimeObligations art LimitBook.entry lowerPriv x d.start) (atInput : x.ptr = ACC_MEM_LO)
    (ok : d.ok) :
    ∃ post, LimitBook.entry x.ptr d.start = .ok () post ∧ CheckedCursorMachineOutcome art x 0 post ∧
      d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key] := by
  have effect := LimitBook.Proofs.effects.2.2.2.1 d ok
  obtain ⟨post, run⟩ := ok
  rw [← atInput] at run
  exact ⟨post, run, checked_cursor_refines_dispatch_ok art obs run, effect⟩

end Percolator.Verify.TypedCertifiedLimitMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedLimitMatcher."
