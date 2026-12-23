import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote
import LeanSVM.Verify.RecordAddress
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.TxEnv
import Percolator.Verify.AbstractGovernanceSpecsCore
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Governance.Proofs (Close.proposal_whoCan Decide.finalize_whoCan Decide.finalize_effect
  Lock.lock_effect Lock.unlock_effect Lock.unlock_works
  OpenRealm.whoCan OpenRealm.effect Propose.whoCan Propose.effect
  Vote.vote_onlyIf Vote.vote_effect Vote.record_whoCan Vote.record_effect)
open Percolator.Governance.Audit (Finalize.WhoCan Finalize.Effect LockCoins.Effect UnlockCoins.Effect
  OpenRealm.WhoCan OpenRealm.Effect
  Propose.WhoCan Propose.Effect Vote.OnlyIf Vote.Effect)
/-! ## 2. What follows from the promises of single calls -/
/-- One voter has one record per proposal: whoever votes on it again names the same account. -/
theorem gov_vote_record_unique (first second : Percolator.Governance.Audit.Vote) (one : first.ok) (two : second.ok)
    (samePid : first.pid = second.pid) (sameProposal : first.proposal.key = second.proposal.key)
    (sameVoter : first.voter.key = second.voter.key) : first.record.key = second.record.key := by
  have a := (Vote.vote_onlyIf first one).record.1
  have b := (Vote.vote_onlyIf second two).record.1
  rw [samePid, sameProposal, sameVoter] at a
  exact a.unique b
/-- When a record was closed while its proposal was still there, nobody can vote on that proposal any more. -/
theorem gov_closeVoteRecord_later_slots_cannot_vote (d : Percolator.Governance.Audit.CloseRecord) (closed : d.ok)
    (proposal : IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC ∧
      d.proposal.before.realm = d.record.before.realm ∧ d.proposal.before.proposalId = d.record.before.proposalId)
    (v : Percolator.Governance.Audit.Vote) (later : d.c.slot.toNat ≤ v.c.slot.toNat)
    (sameEnd : v.proposal.before.votingEndSlot = d.proposal.before.votingEndSlot) : ¬ v.ok := by
  intro ok
  have over := ((Vote.record_whoCan d).mp closed).over
  have before := UInt64.lt_iff_toNat_lt.mp (Vote.vote_onlyIf v ok).isOpen
  rw [sameEnd] at before
  exact over ⟨proposal.1, proposal.2.1, proposal.2.2, UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt later before)⟩
/-- An old record never keeps a voter from voting on a new proposal at the same address: they can always close it. All
that is asked is that the record is theirs and names this address, that they sign, and that it is not about the
proposal that is open now (then they have voted on it already). The last premise always holds on Solana. -/
theorem gov_old_record_can_be_closed (d : Percolator.Governance.Audit.CloseRecord)
    (accounts : d.metas.length = 3 ∧ d.Distinct)
    (record : d.record.writable ∧ IsRecord d.record.old d.pid VoteRecord.size VoteRecord.marker)
    (voter : d.voter.signed ∧ d.voter.writable ∧ d.record.before.voter = d.voter.key)
    (proposal : d.record.before.proposal = d.proposal.key)
    (other : ¬ (d.proposal.before.realm = d.record.before.realm ∧
      d.proposal.before.proposalId = d.record.before.proposalId))
    (fits : d.voter.old.lamports.toNat + d.record.old.lamports.toNat < 2 ^ 64) : d.ok :=
  (Vote.record_whoCan d).mpr ⟨accounts, record, voter, proposal, fun still => other ⟨still.2.1, still.2.2.1⟩, fits⟩
/-- After a proposal could be closed, `FinalizeProposal` refuses every proposal with the same end of voting in a realm
    with the same voting period, at that slot and at every later one. -/
theorem gov_closeProposal_later_slots_cannot_finalize (d : Percolator.Governance.Audit.CloseProposal) (closed : d.ok)
    (f : Percolator.Governance.Audit.Finalize) (later : d.c.slot.toNat ≤ f.c.slot.toNat)
    (sameEnd : f.proposal.before.votingEndSlot = d.proposal.before.votingEndSlot)
    (samePeriod : f.realm.before.votingPeriodSlots = d.realm.before.votingPeriodSlots) : ¬ f.ok := by
  intro ok
  have over := ((Close.proposal_whoCan d).mp closed).over
  have before := ((Decide.finalize_whoCan f).mp ok).time.2
  rw [sameEnd, samePeriod] at before
  omega
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm`: the promises in `Governance/Audit/OpenRealm.lean`. The mint has no freeze authority, the vault
       has no delegate and no close authority, and the realm names that vault.
    2. `CreateProposal`: the promises in `Governance/Audit/Propose.lean`. It changes only the realm's next number
       and the new proposal.
    3. `CastVote`: the promises in `Governance/Audit/Vote.lean`. The escrow's owner signs, the escrow keeps its coins
       and its owner, and it is locked at least until voting ends.
    4. `FinalizeProposal`: the promises in `Governance/Audit/Decide.lean`. It changes only `passed` of the proposal.
    5. and 6. `LockVoteCoins` and `UnlockVoteCoins`: the promises in `Governance/Audit/Lock.lean`.
    Each `Effect` lists every account that changes, so no instruction reduces another voter's `amount`, changes an
    `owner`, or moves another escrow's `unlockSlot`. -/
theorem gov_participation_risk_free :
    OpenRealm.WhoCan ∧ OpenRealm.Effect ∧
    Propose.WhoCan ∧ Propose.Effect ∧
    Vote.OnlyIf ∧ Vote.Effect ∧
    Finalize.WhoCan ∧ Finalize.Effect ∧
    LockCoins.Effect ∧ UnlockCoins.Effect :=
  ⟨OpenRealm.whoCan, OpenRealm.effect, Propose.whoCan, Propose.effect,
    Vote.vote_onlyIf, Vote.vote_effect, Decide.finalize_whoCan, Decide.finalize_effect,
    Lock.lock_effect, Lock.unlock_effect⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation and finalization are
    CPI-free. A lock and an unlock change only the escrow record and the two token accounts, so not the mint
    (`LockCoins.Effect`, `UnlockCoins.Effect`). A vote calls only the System program (`Vote.Effect`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleFinalizeProposal input) :=
  ⟨by cpi_free, by cpi_free, by cpi_free⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let ty ← parts.pop.foldrM (fun part ty => `(type_of% @$part ∧ $ty)) (← `(type_of% @$(parts.back!)))
    `($[$doc]? theorem $name : $ty := ⟨$[@$parts],*⟩)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow, and a vote
    calls only the System program (`gov_participation_risk_free`), the single unfreezable vault covers every escrow at
    once (`gov_escrow_solvency_trace`), the owner can always take the coins out when the lock is over (`unlock_works`),
    and the program holds no mint authority or treasury (`gov_no_mint_authority_or_treasury`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  Lock.unlock_works ∧ gov_no_mint_authority_or_treasury
/-- User story: no vote counts twice. A vote makes the record at the one address of `(proposal, voter)`, which must not
    be there yet, and the record cannot be closed while one can still vote. These are facts about single calls. -/
story_theorem story_gov_no_vote_counts_twice := Vote.vote_onlyIf ∧ Vote.vote_effect ∧ gov_vote_record_unique ∧
  Vote.record_whoCan ∧ gov_old_record_can_be_closed
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins until the window ends, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := Decide.finalize_whoCan ∧ Decide.finalize_effect ∧
  strictMajority_iff ∧ Vote.vote_onlyIf ∧ Vote.vote_effect ∧ Lock.unlock_effect
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
