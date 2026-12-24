import LeanSVM.Verify.Hygiene
import Percolator.Governance.Audit.Governance
import Percolator.Governance.Proofs.Example
import Percolator.Governance.Proofs.ExampleVeto
import Percolator.Governance.Proofs.HistoryVault

/-!
# Proof of `Audit/Governance.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Abi Percolator.Governance.Audit
open Percolator.Governance.Proofs.Example

def unlockCall : UnlockCoins := call 2 8 unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 200) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def vetoCall : Veto := call 9 4 vetoPassChain vetoMs [] vetoProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def closeEscrowCall : CloseEscrow := call 6 2 (emptyEscrowChain 0 100) closeEscrowMs [abiOwnerKey] closeVoteEscrowIx
  (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def closeRecordCall : CloseRecord := call 7 3 (recordChain (openProposal 1) 100) closeVoteMs [abiOwnerKey]
  closeVoteRecordIx (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def closeProposalCall : CloseProposal := call 8 3 (endedProposalChain 0 1 150) closePropMs [] closeProposalIx
  (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem lockPromisesNV : LockPromisesNV :=
  ⟨⟨lockCall, (call_leaves lock_leaves).1⟩, unlockCall, call_ok (by decide +kernel)⟩

theorem decidePromisesNV : DecidePromisesNV := ⟨⟨passCall, call_ok pass_ok⟩, vetoCall, call_ok (by decide +kernel)⟩

theorem votePromisesNV : VotePromisesNV :=
  ⟨⟨voteCall, (call_leaves vote_leaves).1⟩, closeRecordCall, call_ok (by decide +kernel)⟩

theorem closePromisesNV : ClosePromisesNV :=
  ⟨⟨closeEscrowCall, call_ok (by decide +kernel)⟩, closeProposalCall, call_ok (by decide +kernel)⟩

theorem audit_complete : AllPromises := by
  unfold AllPromises
  exact ⟨⟨OpenRealm.whoCan, OpenRealm.effect⟩, openRealmPromisesNV,
    ⟨Lock.lock_effect, Lock.lock_works, Lock.unlock_effect, Lock.unlock_works⟩, lockPromisesNV,
    ⟨Propose.whoCan, Propose.effect⟩, proposePromisesNV,
    ⟨Vote.vote_onlyIf, Vote.vote_works, Vote.vote_effect, Vote.record_whoCan, Vote.record_effect⟩, votePromisesNV,
    ⟨Decide.finalize_whoCan, Decide.finalize_effect, Decide.veto_whoCan, Decide.veto_effect⟩, decidePromisesNV,
    ⟨Close.escrow_whoCan, Close.escrow_effect, Close.proposal_whoCan, Close.proposal_effect⟩, closePromisesNV,
    History.historyPromises, historyPromisesNV⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."
#print axioms audit_complete

end Percolator.Governance.Proofs
