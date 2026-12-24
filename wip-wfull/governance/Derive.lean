import Percolator.Governance.Audit.Governance
import Percolator.Verify.AbstractGovernanceSpecsCore
import LeanSVM.Verify.RecordAddress

/-! Not for main. The sentences of `AbstractGovernanceSpecs` that go, in terms of whole instructions, each from the new
promises alone (as hypotheses, so no proof of the program is used). -/
set_option autoImplicit false
namespace Percolator.Governance.Derive
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator.GovernanceModule Percolator.Governance.Audit

/-- `gov_castVote_no_double_vote_and_locks_past_end`, checks: signer, own escrow, same realm, voting open, coins, and the
one address of the record. New: the record must be unused, also by an older proposal. -/
theorem vote_checks (only : Vote.OnlyIf) (d : Vote) (ok : d.ok) :
    d.voter.signed ∧ d.escrow.before.owner = d.voter.key ∧ d.escrow.before.realm = d.proposal.before.realm ∧
    d.c.slot.toNat < d.proposal.before.votingEndSlot.toNat ∧ 0 < d.escrow.before.amount.toNat ∧
    AtCanonical (voteSeeds d.proposal.key d.voter.key) d.pid d.record.key ∧ Unused d.record :=
  have a := only d ok
  ⟨a.voter, a.own.1, a.own.2, UInt64.lt_iff_toNat_lt.mp a.isOpen, UInt64.lt_iff_toNat_lt.mp a.coins.1, a.record.1,
    a.record.2⟩

/-- The same theorem, effect: the lock is exactly the later of the two slots, the escrow keeps coins and owner, the yes
votes grow by exactly the stake without wrapping, the record names proposal and voter, and only four accounts change. -/
theorem vote_changes (only : Vote.OnlyIf) (effect : Vote.Effect) (d : Vote) (ok : d.ok) :
    d.escrow.after.unlockSlot.toNat =
      max d.escrow.before.unlockSlot.toNat d.proposal.before.votingEndSlot.toNat ∧
    d.escrow.after.amount = d.escrow.before.amount ∧ d.escrow.after.owner = d.escrow.before.owner ∧
    d.proposal.after.yesVotes.toNat = d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat ∧
    d.record.after.voter = d.voter.key ∧ d.record.after.proposal = d.proposal.key ∧
    d.OnlyChanges [d.proposal.key, d.escrow.key, d.record.key, d.voter.key] := by
  obtain ⟨p, _, e, _, _, _, _, r, _, others, _⟩ := effect d ok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, others⟩
  · rw [e]
    change (if _ then _ else _ : UInt64).toNat = _
    split
    · next le => exact (Nat.max_eq_right (UInt64.le_iff_toNat_le.mp le)).symm
    · next gt => exact (Nat.max_eq_left (Nat.le_of_not_le (mt UInt64.le_iff_toNat_le.mpr gt))).symm
  · rw [e]
  · rw [e]
  · rw [p]
    exact (UInt64.toNat_add ..).trans (Nat.mod_eq_of_lt (only d ok).coins.2)
  · rw [r]
  · rw [r]

/-- `canonicalPda_unique` with `castVote`: two votes of one voter on one proposal name the same record. -/
theorem one_record (only : Vote.OnlyIf) (a b : Vote) (one : a.ok) (two : b.ok) (pid : a.pid = b.pid)
    (proposal : a.proposal.key = b.proposal.key) (voter : a.voter.key = b.voter.key) : a.record.key = b.record.key := by
  have first := (only a one).record.1
  rw [pid, proposal, voter] at first
  exact first.unique (only b two).record.1

/-- `gov_allocVoteRecord_system_only_and_canonical_pda` and the vote's part of `gov_no_mint_authority_or_treasury`: the
record is made at the one address, and only the System program is called. -/
theorem vote_calls (only : Vote.OnlyIf) (effect : Vote.Effect) (d : Vote) (ok : d.ok) :
    (∀ call ∈ d.calls, call.programIs systemProgId) ∧
    AtCanonical (voteSeeds d.proposal.key d.voter.key) d.pid d.record.key ∧
    New d.c.rent d.pid VoteRecord.size d.record :=
  have e := effect d ok
  ⟨e.2.2.2.2.2.2.2.2.2.2, (only d ok).record.1, e.2.2.2.2.1⟩

/-- `gov_closeVoteRecord_owner_signed_and_drains`. The rent goes to the voter; the old program let them name another
account. The address follows from the history, no longer from a check in this instruction. -/
theorem close_record (who : CloseRecord.WhoCan) (effect : CloseRecord.Effect) (address : VotesAtTheirAddress)
    (dep : Deployment) (d : CloseRecord) (pid : d.pid = dep.progId) (chain : OnChain dep d.c) (ok : d.ok) :
    d.voter.signed ∧ d.record.before.voter = d.voter.key ∧
    AtCanonical (voteSeeds d.proposal.key d.voter.key) d.pid d.record.key ∧
    (IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC →
      d.record.before.realm = d.proposal.before.realm → d.record.before.proposalId = d.proposal.before.proposalId →
      d.proposal.before.votingEndSlot.toNat ≤ d.c.slot.toNat) ∧
    ClosedTo d.record d.voter ∧ d.OnlyChanges [d.record.key, d.voter.key] := by
  have a := (who d).mp ok
  have e := effect d ok
  refine ⟨a.voter.1, a.voter.2.2, ?_, fun live realm number => ?_, e.1, e.2.1⟩
  · have there := address dep d.c d.record.key chain (pid ▸ a.record.2)
    change AtCanonical (voteSeeds d.record.before.proposal d.record.before.voter) dep.progId d.record.key at there
    rw [a.proposal, a.voter.2.2, ← pid] at there
    exact there
  · exact Nat.le_of_not_lt fun early =>
      a.over ⟨live, realm.symm, number.symm, UInt64.lt_iff_toNat_lt.mpr early⟩

/-- `gov_closeVoteRecord_later_slots_cannot_cast`. -/
theorem closed_then_no_vote (only : Vote.OnlyIf) (who : CloseRecord.WhoCan) (d : CloseRecord) (closed : d.ok)
    (live : IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC)
    (realm : d.proposal.before.realm = d.record.before.realm)
    (number : d.proposal.before.proposalId = d.record.before.proposalId) (v : Vote)
    (later : d.c.slot.toNat ≤ v.c.slot.toNat)
    (sameEnd : v.proposal.before.votingEndSlot = d.proposal.before.votingEndSlot) : ¬ v.ok := by
  intro ok
  have before := UInt64.lt_iff_toNat_lt.mp (only v ok).isOpen
  rw [sameEnd] at before
  exact ((who d).mp closed).over ⟨live, realm, number, UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt later before)⟩

/-- For Incentives: a vetoed proposal is never seen as passed later, for its number, wherever it is. -/
theorem vetoed_never_passes (number : OneProposalPerNumber) (dep : Deployment) (c c' : Chain) (k k' : Pubkey)
    (chain : OnChain dep c) (leads : Leads dep c c') (is : IsProposal c dep.progId k) (later : IsProposal c' dep.progId k')
    (realm : (proposalAt c k).realm = (proposalAt c' k').realm)
    (id : (proposalAt c k).proposalId = (proposalAt c' k').proposalId) (vetoed : (proposalAt c k).passed = 2) :
    (proposalAt c' k').passed = 2 := by
  rcases (number dep c c' k k' chain leads is later realm id).2.passed with same | ⟨zero, _⟩ | ⟨_, two, _⟩
  · exact same.trans vetoed
  · rw [vetoed] at zero
    cases zero
  · exact two

#print axioms vetoed_never_passes
#print axioms vote_changes
#print axioms close_record
end Percolator.Governance.Derive
