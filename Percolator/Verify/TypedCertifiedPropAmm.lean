import LeanSVM.Verify.CheckedDispatch
import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.Matchers.Proofs.PropAmmQuote
import Percolator.Matchers.Proofs.PropAmmNote

/- Checked PropAMM handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedPropAmm
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.PropAmm
open LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 20512
def expectedSha256Hex : String := "6d9eaab88bc5cf15ee1b81a39e8ba99bdc9a1e6f76408c5dd6a89105b4858dfc"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (PropAmm.entry input) s = (0, post) ↔ PropAmm.entry input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows := PropAmm.rows
checked_dispatch dispatch_eq_of_opcode for PropAmm.entry with rows else PErr.invalidInstruction
  cursor_replay certified_propAmm_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 4 as certified_propAmm_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop} {x : Input}

/-- The certified ELF updates the settings only as the promise says. For every `Update` call of a transaction that
succeeds, the checked machine run agrees with the program, the owner signed, only the settings change and nothing else
on the chain does. -/
theorem certified_propAmm_config_requires_authority (d : PropAmm.Audit.Update)
    (obs : CheckedCursorRuntimeObligations art PropAmm.entry lowerPriv x d.start) (atInput : x.ptr = ACC_MEM_LO)
    (ok : d.ok) :
    ∃ post, PropAmm.entry x.ptr d.start = .ok () post ∧ CheckedCursorMachineOutcome art x 0 post ∧
      d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have allowed := (PropAmm.Proofs.exactlyWhenAllowed.2 d).1 ok
  have effect := PropAmm.Proofs.effect d ok
  obtain ⟨post, run, accepted⟩ := ok
  rw [← atInput] at run
  exact ⟨post, run, checked_cursor_refines_dispatch_ok art obs run, allowed, effect⟩

/-- The certified ELF quotes as the promises say: every quote of a success is a price within the band, at the mark or
worse for the taker, for a quantity from 1 to the one asked. -/
theorem certified_propAmm_quote_bounds (d : PropAmm.Audit.Quote)
    (obs : CheckedCursorRuntimeObligations art PropAmm.entry lowerPriv x d.start) (atInput : x.ptr = ACC_MEM_LO)
    (ok : d.ok) :
    ∃ post, PropAmm.entry x.ptr d.start = .ok () post ∧ CheckedCursorMachineOutcome art x 0 post ∧
      d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧
      ∀ j < d.count, 0 < PropAmm.Audit.quotePrice d.context.new.data j ∧
        0 < PropAmm.Audit.quoteQty d.context.new.data j ∧
        PropAmm.Audit.quoteQty d.context.new.data j ≤ (d.ask j).qty := by
  have effect := PropAmm.Proofs.quoteEffect d ok
  have good := PropAmm.Proofs.quoteGood d ok
  obtain ⟨post, run, accepted⟩ := ok
  rw [← atInput] at run
  refine ⟨post, run, checked_cursor_refines_dispatch_ok art obs run, effect.1, effect.2.1, effect.2.2.1,
    fun j small => ?_⟩
  obtain ⟨-, -, -, -, -, ⟨priced, -⟩, sized, within⟩ := good j small
  exact ⟨UInt64.lt_iff_toNat_lt.mpr priced, sized, within⟩

/-- The certified ELF notes a real price only as the promise says. -/
theorem certified_propAmm_note_is_the_adapters (d : PropAmm.Audit.Note)
    (obs : CheckedCursorRuntimeObligations art PropAmm.entry lowerPriv x d.start) (atInput : x.ptr = ACC_MEM_LO)
    (ok : d.ok) :
    ∃ post, PropAmm.entry x.ptr d.start = .ok () post ∧ CheckedCursorMachineOutcome art x 0 post ∧
      d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have allowed := (PropAmm.Proofs.noteExactlyWhenAllowed.2 d).1 ok
  have effect := PropAmm.Proofs.noteEffect d ok
  obtain ⟨post, run, accepted⟩ := ok
  rw [← atInput] at run
  exact ⟨post, run, checked_cursor_refines_dispatch_ok art obs run, allowed, effect⟩

end Percolator.Verify.TypedCertifiedPropAmm
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedPropAmm."
