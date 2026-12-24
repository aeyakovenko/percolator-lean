import Percolator.Governance.Proofs.History

/-!
# Goal (percolator-lean#383): the tally of a proposal is exactly the votes that were cast on it

Replace every `sorry`. Do not change the two statements `TallyIsTheVotes` and `tallyIsTheVotes`. The warm-ups may be
changed, split or dropped. Compiles against branch `core-switch-next` (checked at 0efb449c).

Models to copy from
* `Percolator/Governance/Proofs/History.lean`: `everyCoinCountsOnce`, `votedCoinsStay`, `noDoubleVote`, `onlyOne`,
  `OnChain.keeps`, `OnChain.leads`, `after_step`, `stepped`, `path_trans`
* `Percolator/Governance/Proofs/HistoryRecords.lean`: what each instruction keeps (`Change.proposal`, `Change.grew`)
* `Percolator/Governance/Proofs/HistoryStep.lean`: `ours_step`, `carry`
* `Percolator/Governance/Proofs/Vote.lean`: `vote_effect`, `vote_onlyIf`, `vote_record`, `written_is`
* `.lake/packages/lean-svm/LeanSVM/Verify/PromiseHistory.lean`: `HistoryPath`, `Stepped`, `InRow`

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`, `bv_decide`, `maxHeartbeats`,
`admit` or new axioms. Lines at most 120 characters.
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Proofs.History

/-- Warm-up: votes in a row stay in a row while the history goes on. -/
theorem inRow_later (dep : Deployment) (c c' c'' : Chain) (ds : List Vote) (row : InRow dep c ds c')
    (more : ∃ between, HistoryPath (EntryStep dep) c' between c'') : InRow dep c ds c'' := by
  sorry

/-- Warm-up: one more vote at the end. -/
theorem inRow_snoc (dep : Deployment) (c : Chain) (ds : List Vote) (d : Vote) (row : InRow dep c ds d.c)
    (step : Stepped dep d) : InRow dep c (ds ++ [d]) d.committed := by
  sorry

/-- Warm-up: a successful vote adds the coins of the escrow, and nothing wraps. -/
theorem vote_adds (d : Vote) (ok : d.ok) :
    d.proposal.after.yesVotes.toNat = d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat := by
  sorry

/-- **The tally is exactly the votes.** Take any history that starts where the program owns no account, and any
proposal at its end. No votes cast on it in such a history add up to more than its tally, and there are votes cast on
it that add up to exactly its tally. A vote counts the coins of its escrow. A vote is on this proposal if it was cast
at its address, on the same realm and number. Nobody is in such a list twice (`NoDoubleVote`). There is no tally of
"no" votes: the program only counts "yes". -/
def TallyIsTheVotes : Prop := ∀ (dep : Deployment) (c₀ c : Chain) (history : List TxEntry) (k : Pubkey),
  OnChain dep c₀ → (∀ a, (c₀.acctOrEmpty a).owner ≠ dep.progId) → HistoryPath (EntryStep dep) c₀ history c →
  IsProposal c dep.progId k →
  let p := proposalAt c k
  (∀ ds : List Vote, InRow dep c₀ ds c →
    (∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = p.realm ∧
      d.proposal.before.proposalId = p.proposalId) →
    (ds.map fun d => d.escrow.before.amount.toNat).sum ≤ p.yesVotes.toNat) ∧
  ∃ ds : List Vote, InRow dep c₀ ds c ∧
    (∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = p.realm ∧
      d.proposal.before.proposalId = p.proposalId) ∧
    (ds.map fun d => d.escrow.before.amount.toNat).sum = p.yesVotes.toNat

theorem tallyIsTheVotes : TallyIsTheVotes := by
  sorry

end Percolator.Governance.Audit
