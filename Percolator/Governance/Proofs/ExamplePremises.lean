import Percolator.Governance.Proofs.ExampleVeto

/-!
# The two votes on the veto: what the history sentences assume holds together

After both votes there are two escrows of one realm with all their coins in its vault, a proposal whose voting is open,
and the records of the votes (#426).
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.ExampleVeto
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Abi Percolator.Governance.Audit
open Percolator.Governance.Proofs.Example
open LeanSVM.Verify.ExampleHistory hiding call

theorem onChain_voted2 : OnChain dep voted2 := by
  obtain ⟨⟨_, _, c₀, es, unowned_, path⟩, -⟩ := votes
  obtain ⟨-, one⟩ := move vote1_ok vote1_leaves rfl (by decide +kernel)
  obtain ⟨-, two⟩ := move vote2_ok vote2_leaves rfl (by decide +kernel)
  exact ⟨⟨rfl, by decide, c₀, _, unowned_, path.append (.entry one (.entry two (.nil _)))⟩, by decide⟩

theorem alone_voted2 : OnChainAlone dep voted2 := by
  obtain ⟨es, path⟩ := ended_alone
  obtain ⟨-, pass⟩ := move pass_ok pass_leaves rfl nofun
  obtain ⟨-, lock2⟩ := move lock2_ok lock2_leaves rfl (by decide +kernel)
  obtain ⟨-, veto_⟩ := move openVeto_ok openVeto_leaves rfl (by decide +kernel)
  obtain ⟨-, one⟩ := move vote1_ok vote1_leaves rfl (by decide +kernel)
  obtain ⟨-, two⟩ := move vote2_ok vote2_leaves rfl (by decide +kernel)
  have passed : OneRealm passedChain := one_update one_ended (by decide +kernel)
  have locked_ : OneRealm locked2 := one_update passed (by decide +kernel)
  have open_ : OneRealm vetoOpen := one_update locked_ (by decide +kernel)
  have voted_ : OneRealm voted1 := one_update open_ (by decide +kernel)
  exact ⟨rfl, by decide, by decide, _, _, starts_new, path.append
    (.entry ⟨alone one_ended (by decide +kernel), pass⟩ (.entry ⟨alone passed (by decide +kernel), lock2⟩
    (.entry ⟨alone locked_ (by decide +kernel), veto_⟩ (.entry ⟨alone open_ (by decide +kernel), one⟩
    (.entry ⟨alone voted_ (by decide +kernel), two⟩ (.nil _))))))⟩

/-- `TheVaultHoldsEveryStake`: a realm and two escrows of it. -/
theorem stakes : ∃ (c : Chain) (realm : Pubkey) (escrows : List Pubkey), OnChainAlone dep c ∧
    IsRealm c dep.progId realm ∧ escrows.length = 2 ∧ escrows.Nodup ∧
    (∀ k ∈ escrows, IsEscrow c dep.progId k ∧ (escrowAt c k).realm = realm) ∧
    0 < (escrows.map fun k => (escrowAt c k).amount.toNat).sum := by
  refine ⟨voted2, abiRealmKey, [vote1Call.escrow.key, vote2Call.escrow.key], alone_voted2, ?_, rfl,
    by decide +kernel, ?_, by decide +kernel⟩
  · unfold IsRealm IsRecord
    decide +kernel
  · intro k member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    unfold IsEscrow IsRecord
    rcases member with rfl | rfl <;> decide +kernel

/-- `VotedCoinsStay`: a vote, and a later state while voting is still open. -/
theorem votedCoins : ∃ (d : Vote) (c : Chain), OnChain dep d.c ∧ Stepped dep d ∧ d.ok ∧ Leads dep d.committed c ∧
    c.slot < d.proposal.before.votingEndSlot := by
  obtain ⟨reached, one, -, -, -, -, -, -, ok, -, -⟩ := votes
  obtain ⟨-, two⟩ := move vote2_ok vote2_leaves rfl (by decide +kernel)
  refine ⟨vote1Call, voted2, ⟨reached, by decide⟩, one, ok, ?_, by decide +kernel⟩
  rw [vote1_leaves]
  exact ⟨_, .entry two (.nil _)⟩

/-- `EveryCoinCountsOnce`, `KindsAreKnown`, `VotesAtTheirAddress`: an open proposal with a vote on it. -/
theorem openVote : ∃ (c : Chain) (proposal record : Pubkey), OnChain dep c ∧ IsProposal c dep.progId proposal ∧
    c.slot < (proposalAt c proposal).votingEndSlot ∧ 0 < (proposalAt c proposal).yesVotes.toNat ∧
    IsVote c dep.progId record := by
  refine ⟨voted2, vetoPropKey, recordKey2, onChain_voted2, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · unfold IsProposal IsRecord
    decide +kernel
  · unfold IsVote IsRecord
    decide +kernel

/-- `OnlyTheOwnerChangesAnEscrow`: a step of somebody else while an escrow is there. -/
theorem escrowStep : ∃ (c c' : Chain) (entry : TxEntry) (k : Pubkey), OnChain dep c ∧ EntryStep dep c entry c' ∧
    IsEscrow c dep.progId k ∧ k = vote1Call.escrow.key ∧ k ≠ vote2Call.escrow.key := by
  obtain ⟨reached, -⟩ := votes
  obtain ⟨-, one⟩ := move vote1_ok vote1_leaves rfl (by decide +kernel)
  obtain ⟨_, _, c₀, es, unowned_, path⟩ := reached
  obtain ⟨-, two⟩ := move vote2_ok vote2_leaves rfl (by decide +kernel)
  refine ⟨voted1, voted2, _, vote1Call.escrow.key,
    ⟨⟨rfl, by decide, c₀, _, unowned_, path.append (.entry one (.nil _))⟩, by decide⟩, two, ?_, rfl,
    by decide +kernel⟩
  unfold IsEscrow IsRecord
  decide +kernel

/-- `WhatPassedStays`: a passed proposal that is no veto, and a later state. -/
theorem passedAndLater : ∃ (c c' : Chain) (k : Pubkey), OnChain dep c ∧ Leads dep c c' ∧ c ≠ c' ∧
    IsProposal c dep.progId k ∧ (proposalAt c k).passed ≠ 0 ∧ (proposalAt c k).actionKind ≠ VETO := by
  obtain ⟨-, -, -, -, leads, reached, -⟩ := votes
  refine ⟨passedChain, vetoCall.c, abiPropKey, ⟨reached, by decide⟩, leads, fun same => ?_, ?_, by decide +kernel,
    by decide +kernel⟩
  · have : passedChain.accts vetoPropKey = vetoCall.c.accts vetoPropKey := by rw [← same]
    revert this
    decide +kernel
  · unfold IsProposal IsRecord
    decide +kernel

end Percolator.Governance.Proofs.ExampleVeto
