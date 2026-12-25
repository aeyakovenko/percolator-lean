import LeanSVM.Verify.CheckedDispatch
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote

/- Checked GovernanceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Governance.Audit Percolator.Governance.Proofs
def expectedElfSize : Nat := 30688
def expectedSha256Hex : String := "4097d42bd8d71b609a0f368597d4e6897f5e482eca1c8d7e46f70fe5992b64ce"
def rows : OpcodeRows :=
  [(0, handleInitGovRealm), (1, handleLockVoteCoins),
    (2, handleUnlockVoteCoins), (3, handleCreateProposal),
    (4, handleCastVote), (5, handleFinalizeProposal),
    (6, handleCloseVoteEscrow), (7, handleCloseVoteRecord),
    (8, handleCloseProposal), (9, handleVetoProposal)]
checked_dispatch dispatch_eq_of_opcode for GovernanceModule.dispatch with rows else GErr.badOp
  cursor_replay certified_governanceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 10 as certified_governanceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)

/-- Certified-ELF `InitGovRealm` (Op 0): when the deployed program succeeds, the realm could be opened (`Allowed`), and
    it ends with the state that `OpenRealm.Effect` describes.
It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_openRealm_sound (d : Percolator.Governance.Audit.OpenRealm)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok, accepted⟩
       And.intro ((OpenRealm.whoCan d).mp done) (OpenRealm.effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `LockVoteCoins` (Op 1): the deployed program ends with the state that `LockCoins.Effect` describes.
It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_lock_sound (d : Percolator.Governance.Audit.LockCoins) (atInput : x.ptr = ACC_MEM_LO)
    (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post (Lock.lock_effect d ⟨post, start ▸ atInput ▸ ok, accepted⟩) :=
  .of_dispatch ok

/-- Certified-ELF `UnlockVoteCoins` (Op 2): the deployed program ends with the state that `UnlockCoins.Effect`
describes. It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_unlock_sound (d : Percolator.Governance.Audit.UnlockCoins)
    (atInput : x.ptr = ACC_MEM_LO)
    (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Lock.unlock_effect d ⟨post, start ▸ atInput ▸ ok, accepted⟩) :=
  .of_dispatch ok

/-- Certified-ELF `CloseVoteEscrow` (Op 6): the deployed program ends with the state that `CloseEscrow.Effect`
describes. It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_close_escrow_sound (d : Percolator.Governance.Audit.CloseEscrow)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Close.escrow_effect d ⟨post, start ▸ atInput ▸ ok, accepted⟩) :=
  .of_dispatch ok

/-- Certified-ELF `CloseProposal` (Op 8): the deployed program ends with the state that `CloseProposal.Effect`
describes. It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_close_proposal_sound (d : Percolator.Governance.Audit.CloseProposal)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Close.proposal_effect d ⟨post, start ▸ atInput ▸ ok, accepted⟩) :=
  .of_dispatch ok

/-- Certified-ELF `CreateProposal` (Op 3): when the deployed program succeeds, the proposal could be opened
    (`Allowed`), and it ends with the state that `Propose.Effect` describes.
It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_propose_sound (d : Percolator.Governance.Audit.Propose)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok, accepted⟩
       And.intro ((Propose.whoCan d).mp done) (Propose.effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `CastVote` (Op 4): when the deployed program succeeds, the vote was allowed (`Allowed`), and it ends
    with the state that `Vote.Effect` describes. It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_castVote_sound (d : Percolator.Governance.Audit.Vote)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok, accepted⟩
       And.intro (Vote.vote_onlyIf d done) (Vote.vote_effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `CloseVoteRecord` (Op 7): the deployed program ends with the state that `CloseRecord.Effect`
describes. It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_close_record_sound (d : Percolator.Governance.Audit.CloseRecord)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Vote.record_effect d ⟨post, start ▸ atInput ▸ ok, accepted⟩) :=
  .of_dispatch ok

/-- Certified-ELF `FinalizeProposal` (Op 5): when the deployed program succeeds, the proposal could pass (`Allowed`),
    and it ends with the state that `Finalize.Effect` describes.
It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_finalize_sound (d : Percolator.Governance.Audit.Finalize)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok, accepted⟩
       And.intro ((Decide.finalize_whoCan d).mp done) (Decide.finalize_effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `VetoProposal` (Op 9): when the deployed program succeeds, the veto was allowed (`Allowed`), and it
    ends with the state that `Veto.Effect` describes. It takes as given that Solana accepts what the run leaves. -/
theorem certified_governanceModule_veto_sound (d : Percolator.Governance.Audit.Veto)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok, accepted⟩
       And.intro ((Decide.veto_whoCan d).mp done) (Decide.veto_effect d done)) :=
  .of_dispatch ok

end Percolator.Verify.TypedCertifiedGovernanceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
