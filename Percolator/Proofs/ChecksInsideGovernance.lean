import Percolator.Proofs.ChecksInsideForms
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- The program is its table. -/
theorem governance_rows : dispatch = CheckedDispatch.dispatchRows rows GErr.badOp := rfl

namespace ChecksInside.Governance

theorem initRealmRow : ChecksInside handleInitGovRealm := by
  rw [Percolator.Governance.Proofs.OpenRealm.row_eq]
  exact .exactly _ _ (.signed _ _ _ _ Percolator.Governance.Proofs.OpenRealm.bounded)

theorem lockRow : ChecksInside handleLockVoteCoins := by
  have same : handleLockVoteCoins = CheckedDispatch.exactly LockCoins.count
      (Handler.entry lockHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Lock.lock_bounded)

theorem unlockRow : ChecksInside handleUnlockVoteCoins := by
  have same : handleUnlockVoteCoins = CheckedDispatch.exactly UnlockCoins.count
      (Handler.entry unlockHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Lock.unlock_bounded)

theorem proposeRow : ChecksInside handleCreateProposal := by
  have same : handleCreateProposal = CheckedDispatch.exactly Propose.count
      (Handler.entry proposeHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Propose.propose_bounded)

theorem finalizeRow : ChecksInside handleFinalizeProposal := by
  have same : handleFinalizeProposal = CheckedDispatch.exactly Finalize.count
      (Handler.entry finalizeHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Decide.finalize_bounded)

theorem closeEscrowRow : ChecksInside handleCloseVoteEscrow := by
  have same : handleCloseVoteEscrow = CheckedDispatch.exactly CloseEscrow.count
      (Handler.entry closeEscrowHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Close.escrow_bounded)

theorem closeRecordRow : ChecksInside handleCloseVoteRecord := by
  have same : handleCloseVoteRecord = CheckedDispatch.exactly CloseRecord.count
      (Handler.entry closeRecordHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Vote.record_bounded)

theorem closeProposalRow : ChecksInside handleCloseProposal := by
  have same : handleCloseProposal = CheckedDispatch.exactly CloseProposal.count
      (Handler.entry closeProposalHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Close.proposal_bounded)

theorem vetoRow : ChecksInside handleVetoProposal := by
  have same : handleVetoProposal = CheckedDispatch.exactly Veto.count
      (Handler.entry vetoHandler getClockSlot GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.handler _ _ Percolator.Governance.Proofs.Decide.veto_bounded)

theorem voteRow : ChecksInside handleCastVote := by
  have same : handleCastVote = CheckedDispatch.exactly Vote.count
      (Handler.createEntry voteRecord voteHandler GErr.aliased) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ Percolator.Governance.Proofs.Vote.vote_bounded)

end ChecksInside.Governance

theorem governanceChecksInside : GovernanceChecksInside := by
  unfold GovernanceChecksInside
  rw [governance_rows]
  refine .table _ _ fun r member => ?_
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChecksInside.Governance.initRealmRow
  · exact ChecksInside.Governance.lockRow
  · exact ChecksInside.Governance.unlockRow
  · exact ChecksInside.Governance.proposeRow
  · exact ChecksInside.Governance.voteRow
  · exact ChecksInside.Governance.finalizeRow
  · exact ChecksInside.Governance.closeEscrowRow
  · exact ChecksInside.Governance.closeRecordRow
  · exact ChecksInside.Governance.closeProposalRow
  · exact ChecksInside.Governance.vetoRow

end Percolator
