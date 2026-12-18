import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractGovernanceSpecs

/- Checked GovernanceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.GovernanceModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractGovernanceSpecs (gov_lock_credits_exact_amount
  gov_unlock_owner_only_and_disjoint_from_voting
  gov_castVote_no_double_vote_and_locks_past_end)
def expectedElfSize : Nat := 24912
def expectedSha256Hex : String := "3fafe1206ad823152c1b6c02e26ac04c38ac6281ef17f78a57b72397faa3fe9b"
def rows : OpcodeRows :=
  [(0, handleInitGovRealm), (1, handleLockVoteCoins),
    (2, handleUnlockVoteCoins), (3, handleCreateProposal),
    (4, handleCastVote), (5, handleFinalizeProposal),
    (6, handleAllocVoteRecord), (7, handleCloseVoteEscrow),
    (8, handleCloseVoteRecord), (9, handleCloseProposal),
    (10, handleVetoProposal)]
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    GovernanceModule.dispatch input s = selectOp rows GErr.badOp op input s :=
  dispatchRows_eq rows GErr.badOp hOp
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `LockVoteCoins` (Op 1): a succeeding lock is voter-signed, pays the pinned vault and
    credits the escrow by the exact amount (`gov_lock_credits_exact_amount`). -/
theorem certified_governanceModule_lock_sound
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 1 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleLockVoteCoins x.ptr s = .ok () post) :
    GovernanceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (gov_lock_credits_exact_amount x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (gov_lock_credits_exact_amount x.ptr s post hLo hHi hRun)

/-- Certified-ELF `UnlockVoteCoins` (Op 2): a succeeding unlock is owner-signed, past `unlockSlot`, and
    debits the escrow by the exact amount (`gov_unlock_owner_only_and_disjoint_from_voting`). -/
theorem certified_governanceModule_unlock_sound
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleUnlockVoteCoins x.ptr s = .ok () post) :
    GovernanceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (gov_unlock_owner_only_and_disjoint_from_voting x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (gov_unlock_owner_only_and_disjoint_from_voting x.ptr s post hLo hHi hRun)

/-- Certified-ELF `CastVote` (Op 4): a succeeding vote is CPI-free, uses the unused canonical vote record
    and locks the escrow past the voting window (`gov_castVote_no_double_vote_and_locks_past_end`). -/
theorem certified_governanceModule_castVote_sound
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleCastVote x.ptr s = .ok () post) :
    GovernanceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun)

/-- Unknown opcodes (`op ≥ 11`) halt with `GErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_governanceModule_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 11 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x GErr.badOp s ∧ GErr.badOp ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    ((dispatch_eq_of_opcode hOp).trans (selectOp_past hGe (by decide))) (by decide)

theorem certified_governanceModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert GovernanceModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedGovernanceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
