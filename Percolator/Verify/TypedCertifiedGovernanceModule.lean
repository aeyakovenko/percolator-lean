import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.LockPromises
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose

/- Checked GovernanceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Governance.Audit Percolator.Governance.Proofs
open Percolator.Verify.AbstractGovernanceSpecs (gov_castVote_no_double_vote_and_locks_past_end)
def expectedElfSize : Nat := 31192
def expectedSha256Hex : String := "49699283189b493a3f52c0b4319082b1f50d8fd70f739ded7e5ac138aaa6a346"
def rows : OpcodeRows :=
  [(0, handleInitGovRealm), (1, handleLockVoteCoins),
    (2, handleUnlockVoteCoins), (3, handleCreateProposal),
    (4, handleCastVote), (5, handleFinalizeProposal),
    (6, handleAllocVoteRecord), (7, handleCloseVoteEscrow),
    (8, handleCloseVoteRecord), (9, handleCloseProposal),
    (10, handleVetoProposal)]
checked_dispatch dispatch_eq_of_opcode for GovernanceModule.dispatch with rows else GErr.badOp
  cursor_replay certified_governanceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 11 as certified_governanceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)

/-- Certified-ELF `InitGovRealm` (Op 0): when the deployed program succeeds, the realm could be opened (`Allowed`), and
    it ends with the state that `OpenRealm.Effect` describes. -/
theorem certified_governanceModule_openRealm_sound (d : Percolator.Governance.Audit.OpenRealm)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok⟩
       And.intro ((OpenRealm.whoCan d).mp done) (OpenRealm.effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `LockVoteCoins` (Op 1): the deployed program ends with the state that `LockCoins.Effect` describes. -/
theorem certified_governanceModule_lock_sound (d : Percolator.Governance.Audit.LockCoins) (atInput : x.ptr = ACC_MEM_LO)
    (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post (Lock.lock_effect d ⟨post, start ▸ atInput ▸ ok⟩) :=
  .of_dispatch ok

/-- Certified-ELF `UnlockVoteCoins` (Op 2): the deployed program ends with the state that `UnlockCoins.Effect`
describes. -/
theorem certified_governanceModule_unlock_sound (d : Percolator.Governance.Audit.UnlockCoins)
    (atInput : x.ptr = ACC_MEM_LO)
    (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post (Lock.unlock_effect d ⟨post, start ▸ atInput ▸ ok⟩) :=
  .of_dispatch ok

/-- Certified-ELF `CloseVoteEscrow` (Op 7): the deployed program ends with the state that `CloseEscrow.Effect`
describes. -/
theorem certified_governanceModule_close_escrow_sound (d : Percolator.Governance.Audit.CloseEscrow)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post (Close.escrow_effect d ⟨post, start ▸ atInput ▸ ok⟩) :=
  .of_dispatch ok

/-- Certified-ELF `CloseProposal` (Op 9): the deployed program ends with the state that `CloseProposal.Effect`
describes. -/
theorem certified_governanceModule_close_proposal_sound (d : Percolator.Governance.Audit.CloseProposal)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post (Close.proposal_effect d ⟨post, start ▸ atInput ▸ ok⟩) :=
  .of_dispatch ok

/-- Certified-ELF `CreateProposal` (Op 3): when the deployed program succeeds, the proposal could be opened
    (`Allowed`), and it ends with the state that `Propose.Effect` describes. -/
theorem certified_governanceModule_propose_sound (d : Percolator.Governance.Audit.Propose)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok⟩
       And.intro ((Propose.whoCan d).mp done) (Propose.effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `CastVote` (Op 4): a succeeding vote is CPI-free, uses the unused canonical vote record
    and locks the escrow past the voting window (`gov_castVote_no_double_vote_and_locks_past_end`). -/
theorem certified_governanceModule_castVote_sound (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleCastVote x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

end Percolator.Verify.TypedCertifiedGovernanceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
