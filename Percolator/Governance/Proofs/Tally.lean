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
  set_option tactic.hygienic false in induction ds generalizing c
  · have h_lem := @path_trans
    simp_all only [InRow]
    obtain ⟨w, h⟩ := more
    obtain ⟨w_1, h_1⟩ := row
    (grind [InRow, path_trans])
  · simp_all only [InRow, and_self]

/-- Warm-up: one more vote at the end. -/
theorem inRow_snoc (dep : Deployment) (c : Chain) (ds : List Vote) (d : Vote) (row : InRow dep c ds d.c)
    (step : Stepped dep d) : InRow dep c (ds ++ [d]) d.committed := by
  set_option tactic.hygienic false in induction ds generalizing c
  · have h_lem := @HistoryPath.nil
    simp_all only [InRow, List.nil_append, true_and]
    obtain ⟨w, h⟩ := row
    apply Exists.intro
    · apply @h_lem
  · simp_all only [InRow, List.cons_append, and_self]

/-- Warm-up: a successful vote adds the coins of the escrow, and nothing wraps. -/
theorem vote_adds (d : Vote) (ok : d.ok) :
    d.proposal.after.yesVotes.toNat = d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat := by
  have h_use := Proofs.Vote.vote_effect d ok
  have h_use_1 := Proofs.Vote.vote_onlyIf d ok
  simp_all only [UInt64.toNat_add, Nat.reducePow, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one,
    Nat.reduceAdd, gt_iff_lt]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  (grind [Vote.Allowed])

/-- Before a successful vote, the proposal account holds `d.proposal.before`. -/
theorem vote_proposal_before (dep : Deployment) (d : Vote) (step : Stepped dep d) (ok : d.ok) :
    IsProposal d.c dep.progId d.proposal.key ∧
      proposalAt d.c d.proposal.key = d.proposal.before := by
  have h_old : d.proposal.old = d.c.acctOrEmpty d.proposal.key :=
    by
    have h_use := Eq.refl (d.c.acctOrEmpty d.proposal.key)
    simp_all only [Stepped]
    obtain ⟨left, right⟩ := step
    rfl
  have h_use := Proofs.Vote.vote_onlyIf d ok
  simp_all only [Stepped, IsProposal, proposalAt]
  obtain ⟨left, right⟩ := step
  apply And.intro
  · (grind [Stepped, Vote.Allowed, IsProposal, proposalAt])
  · rfl

/-- After a successful vote, the proposal account holds `d.proposal.after`. -/
theorem vote_proposal_after (dep : Deployment) (d : Vote) (step : Stepped dep d) (ok : d.ok) :
    IsProposal d.committed dep.progId d.proposal.key ∧
      proposalAt d.committed d.proposal.key = d.proposal.after := by
  have h_eff :
    d.proposal.after =
        { d.proposal.before with yesVotes := d.proposal.before.yesVotes + d.escrow.before.amount } ∧
      d.proposal.OnlyDataChanges :=
    by
    have h_use := Proofs.Vote.vote_effect d ok
    simp_all only [Stepped, and_self]
  have h_alw : IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC :=
    by
    have h_use := Proofs.Vote.vote_onlyIf d ok
    simp_all only [Stepped, IsRecord, ne_eq]
    obtain ⟨left, right⟩ := step
    obtain ⟨left_1, right_1⟩ := h_eff
    (grind [Vote.Allowed, Stepped, IsProposal, IsRecord, Is, proposalAt])
  have h_is : Is d.pid GovProposal.size GOV_PROP_MAGIC d.proposal.old :=
    by
    have h_use := Is.of_record h_alw
    simp_all only [Stepped, IsRecord, ne_eq, Is, and_self]
  have h_now :
    Is d.pid GovProposal.size GOV_PROP_MAGIC (d.committed.acctOrEmpty d.proposal.key) ∧
      (d.committed.acctOrEmpty d.proposal.key).data = (d.after.acctOrEmpty d.proposal.key).data :=
    by
    have h_use :=
      written_is ok h_eff.2 h_is.1 h_is.2.1 ((congrArg GovProposal.magic h_eff.1).trans h_is.2.2)
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use
    apply And.intro
    · exact left_1
    · exact right_1
  have h_live : (d.committed.acctOrEmpty d.proposal.key).lamports ≠ 0 :=
    by
    have h_use := written_live ok h_eff.2
    simp_all only [Stepped, IsRecord, ne_eq, Is, and_self]
    obtain ⟨left, right⟩ := step
    obtain ⟨left_1, right_1⟩ := h_eff
    obtain ⟨left_2, right_2⟩ := h_alw
    obtain ⟨left_3, right_3⟩ := h_now
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_3, right_4⟩ := left_3
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_4⟩ := right_4
    simp_all only
    exact h_use
  have h_use := h_now
  have h_use_1 := h_live
  have h_use_2 := congrArg GovProposal.readBytes h_now.2
  simp_all only [Stepped, IsRecord, ne_eq, Is, and_self, and_true, not_false_eq_true, true_and,
    IsProposal, proposalAt]
  obtain ⟨left, right⟩ := step
  obtain ⟨left_1, right_1⟩ := h_eff
  obtain ⟨left_2, right_2⟩ := h_alw
  obtain ⟨left_3, right_3⟩ := h_now
  obtain ⟨left_4, right_4⟩ := h_use
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_6, right_3⟩ := right_3
  obtain ⟨left_4, right_5⟩ := left_4
  obtain ⟨left_7, right_2⟩ := right_2
  simp_all only
  exact left_1

/-- A proposal's yes votes cannot decrease along a path. -/
theorem proposal_votes_le (dep : Deployment) (c₁ c₂ : Chain) (k : Pubkey)
    (on₁ : OnChain dep c₁) (leads : Leads dep c₁ c₂)
    (is₁ : IsProposal c₁ dep.progId k) (is₂ : IsProposal c₂ dep.progId k)
    (realm : (proposalAt c₁ k).realm = (proposalAt c₂ k).realm)
    (num : (proposalAt c₁ k).proposalId = (proposalAt c₂ k).proposalId) :
    (proposalAt c₁ k).yesVotes.toNat ≤ (proposalAt c₂ k).yesVotes.toNat := by
  have h_use := oneProposalPerNumber dep c₁ c₂ k k on₁ leads is₁ is₂ realm num
  have h_lem := @Continues.votes
  have h_lem_1 := @UInt64.le_iff_toNat_le
  simp_all only [true_and]

/-- A single vote bounds the tally at any later chain where the proposal still exists. -/
theorem vote_step_le (dep : Deployment) (d : Vote) (c' : Chain)
    (on_dc : OnChain dep d.c) (step : Stepped dep d) (ok : d.ok)
    (leads : Leads dep d.committed c') (is' : IsProposal c' dep.progId d.proposal.key)
    (realm : d.proposal.before.realm = (proposalAt c' d.proposal.key).realm)
    (num : d.proposal.before.proposalId = (proposalAt c' d.proposal.key).proposalId) :
    d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat ≤
      (proposalAt c' d.proposal.key).yesVotes.toNat := by
  have h_use := vote_adds d ok
  have h_use_1 := vote_proposal_after dep d step ok
  have h_use_2 := after_step on_dc step
  have h_use_3 := Proofs.Vote.vote_effect d ok
  have h_lem := @proposal_votes_le
  simp_all only [UInt64.toNat_add, Nat.reducePow, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one,
    Nat.reduceAdd, ge_iff_le]
  obtain ⟨left, right⟩ := h_use_1
  obtain ⟨left_1, right_1⟩ := h_use_3
  obtain ⟨left_2, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_1⟩ := right_1
  obtain ⟨left_8, right_1⟩ := right_1
  obtain ⟨left_9, right_1⟩ := right_1
  obtain ⟨left_10, right_1⟩ := right_1
  (grind [proposal_votes_le])

/-- Upper bound for a nonempty sequence of votes: `before.yesVotes` plus all votes is at most `yesVotes` at `c`. -/
theorem tally_upper_cons (dep : Deployment) (c₀ c : Chain) (k : Pubkey) (d : Vote) (ds : List Vote)
    (on₀ : OnChain dep c₀) (row : InRow dep c₀ (d :: ds) c) (is : IsProposal c dep.progId k)
    (ok : d.ok) (key : d.proposal.key = k)
    (realm : d.proposal.before.realm = (proposalAt c k).realm)
    (num : d.proposal.before.proposalId = (proposalAt c k).proposalId)
    (rest : ∀ d' ∈ ds, d'.ok ∧ d'.proposal.key = k ∧ d'.proposal.before.realm = (proposalAt c k).realm ∧
      d'.proposal.before.proposalId = (proposalAt c k).proposalId) :
    d.proposal.before.yesVotes.toNat + ((d :: ds).map fun v => v.escrow.before.amount.toNat).sum ≤
      (proposalAt c k).yesVotes.toNat := by
  set_option tactic.hygienic false in induction ds generalizing c₀ d
  · have h_lem := @vote_step_le
    have h_lem_1 := @vote_proposal_before
    have h_lem_2 := @OnChain.leads
    have h_lem_3 := @after_step
    subst key
    simp_all only [InRow, Leads, forall_exists_index, List.not_mem_nil, false_implies, implies_true,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ge_iff_le]
    obtain ⟨left, right⟩ := row
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨w_1, h_1⟩ := right
    have fwd :
      IsProposal d.c dep.progId d.proposal.key ∧
        proposalAt d.c d.proposal.key = d.proposal.before :=
      vote_proposal_before dep d left ok
    simp_all only [true_and]
    (grind [InRow, Leads, vote_step_le, vote_proposal_before, OnChain.leads, after_step])
  · have h_lem := @vote_step_le
    have h_lem_1 := @vote_proposal_before
    have h_lem_2 := @OnChain.leads
    have h_lem_3 := @after_step
    subst key
    simp_all only [InRow, Leads, forall_exists_index, List.mem_cons, or_true, and_self,
      implies_true, List.map_cons, List.sum_cons, forall_const, and_imp, forall_eq_or_imp,
      ge_iff_le]
    obtain ⟨left, right⟩ := row
    obtain ⟨left_1, right_1⟩ := rest
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_1, right_2⟩ := left_1
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_2⟩ := right_2
    obtain ⟨w_1, h_1⟩ := left_2
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_4, right_2⟩ := right_2
    have fwd :
      IsProposal d.c dep.progId d.proposal.key ∧
        proposalAt d.c d.proposal.key = d.proposal.before :=
      vote_proposal_before dep d left ok
    have fwd_1 :
      IsProposal head.c dep.progId head.proposal.key ∧
        proposalAt head.c head.proposal.key = head.proposal.before :=
      vote_proposal_before dep head left_2 left_1
    simp_all only [true_and]
    obtain ⟨left_5, right_3⟩ := fwd_1
    (grind [InRow, Leads, vote_step_le, vote_proposal_before, OnChain.leads, after_step])

/-- Upper bound: any list of votes cast on the proposal in the history sums to at most its tally. -/
theorem tally_upper (dep : Deployment) (c₀ c : Chain) (k : Pubkey) (ds : List Vote)
    (on₀ : OnChain dep c₀) (row : InRow dep c₀ ds c) (is : IsProposal c dep.progId k)
    (votes : ∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = (proposalAt c k).realm ∧
      d.proposal.before.proposalId = (proposalAt c k).proposalId) :
    (ds.map fun d => d.escrow.before.amount.toNat).sum ≤ (proposalAt c k).yesVotes.toNat := by
  set_option tactic.hygienic false in cases h_case_14 : ds
  · subst h_case_14
    simp_all only [List.map_cons, List.sum_cons, List.not_mem_nil, false_implies, implies_true,
      List.map_nil, List.sum_nil, Nat.zero_le]
  · have h_lem := @tally_upper_cons
    subst h_case_14
    simp_all only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp, ge_iff_le]
    obtain ⟨left, right⟩ := votes
    obtain ⟨left, right_1⟩ := left
    obtain ⟨left_1, right_1⟩ := right_1
    obtain ⟨left_2, right_1⟩ := right_1
    subst left_1
    (grind [tally_upper_cons])

/-- Invariant for the attained direction: every live proposal at `x` has a matching vote list from `c₀` to `x`. -/
def HasVotes (dep : Deployment) (c₀ x : Chain) : Prop :=
  (∃ between, HistoryPath (EntryStep dep) c₀ between x) ∧
  ∀ k, IsProposal x dep.progId k →
    let p := proposalAt x k
    ∃ ds : List Vote, InRow dep c₀ ds x ∧
      (∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = p.realm ∧
        d.proposal.before.proposalId = p.proposalId) ∧
      (ds.map fun d => d.escrow.before.amount.toNat).sum = p.yesVotes.toNat

theorem hasVotes_keep_one (dep : Deployment) (c₀ x y : Chain) (k : Pubkey) (p : GovProposal)
    (leads : ∃ between, HistoryPath (EntryStep dep) x between y)
    (live : Live dep.progId x) (has : HasVotes dep c₀ x)
    (was : at_ dep.progId x k = .proposal p) (is' : IsProposal y dep.progId k)
    (moved : Moved p (proposalAt y k)) (sameVotes : (proposalAt y k).yesVotes = p.yesVotes) :
    let q := proposalAt y k
    ∃ ds : List Vote, InRow dep c₀ ds y ∧
      (∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = q.realm ∧
        d.proposal.before.proposalId = q.proposalId) ∧
      (ds.map fun d => d.escrow.before.amount.toNat).sum = q.yesVotes.toNat := by
  intro q
  have h_use := Moved.content moved
  have h_use_1 := of_proposal_at live was
  have h_lem := @inRow_later
  simp_all only [HasVotes, forall_exists_index, q]
  obtain ⟨w, h⟩ := leads
  obtain ⟨left, right⟩ := has
  obtain ⟨left_1, right_1⟩ := h_use
  obtain ⟨left_2, right_2⟩ := h_use_1
  obtain ⟨w_1, h_1⟩ := left
  obtain ⟨left, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  subst right_2
  (grind [HasVotes, inRow_later])

theorem hasVotes_zero (dep : Deployment) (c₀ y : Chain) (k : Pubkey)
    (path : ∃ between, HistoryPath (EntryStep dep) c₀ between y)
    (zero : (proposalAt y k).yesVotes = 0) :
    let q := proposalAt y k
    ∃ ds : List Vote, InRow dep c₀ ds y ∧
      (∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = q.realm ∧
        d.proposal.before.proposalId = q.proposalId) ∧
      (ds.map fun d => d.escrow.before.amount.toNat).sum = q.yesVotes.toNat := by
  intro q
  have h_use := path
  simp_all only [UInt64.toNat_zero, q]
  obtain ⟨w, h⟩ := h_use
  (refine ⟨[], ?_⟩)
  simp_all only [InRow, List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil,
    and_self, and_true]
  (grind [InRow])

theorem hasVotes_of_change_eq (dep : Deployment) (c₀ x y : Chain) (e : TxEntry) (signers : List Pubkey)
    (step : EntryStep dep x e y) (live : Live dep.progId x) (has : HasVotes dep c₀ x)
    (change : Change dep.progId signers x y) (live' : Live dep.progId y)
    (noVote : ∀ k p q, at_ dep.progId x k = .proposal p → at_ dep.progId y k = .proposal q →
      q.yesVotes = p.yesVotes) :
    HasVotes dep c₀ y := by
  have h_lead : ∃ between, HistoryPath (EntryStep dep) x between y :=
    by
    have h_use :
      ∀ {x_0 : List TxEntry} {x_1 : Chain},
        HistoryPath (EntryStep dep) y x_0 x_1 → HistoryPath (EntryStep dep) x (e :: x_0) x_1 :=
      HistoryPath.entry step
    have h_lem := @HistoryPath.nil
    have h_lem_4 := @path_trans
    simp_all only [HasVotes, and_imp, forall_exists_index, UInt64.toNat_zero]
    obtain ⟨left, right⟩ := has
    obtain ⟨w, h⟩ := left
    apply @h_lem_4
    · apply @h_lem
    · apply @h_use
      · apply @h_lem
  have h_use :
    ∀ {x_0 : Pubkey} {x_1 : GovProposal},
      at_ dep.progId y x_0 = Rec.proposal x_1 →
        (∃ (p : GovProposal), at_ dep.progId x x_0 = Rec.proposal p ∧ Moved p x_1) ∨
          ∃ (R : GovRealm),
            ∃ (S : GovRealm),
              at_ dep.progId x x_1.realm = Rec.realm R ∧
                at_ dep.progId y x_1.realm = Rec.realm S ∧
                  x_1.proposalId = R.nextProposalId ∧
                    S.nextProposalId.toNat = R.nextProposalId.toNat + 1 ∧
                      IsKind x_1.actionKind ∧
                        (∀ (x_2 : Pubkey) (p : GovProposal),
                            at_ dep.progId y x_2 = Rec.proposal p →
                              x_2 ≠ x_0 → at_ dep.progId x x_2 = Rec.proposal p) ∧
                          x_1.yesVotes = 0 :=
    Change.proposal change
  have h_lem := @hasVotes_keep_one
  have h_lem_1 := @hasVotes_zero
  have h_lem_2 := @proposal_of
  have h_lem_3 := @path_trans
  simp_all only [HasVotes, ne_eq, exists_and_left, and_imp, forall_exists_index, UInt64.toNat_zero]
  obtain ⟨left, right⟩ := has
  obtain ⟨w, h⟩ := h_lead
  obtain ⟨w_1, h_1⟩ := left
  (grind [HasVotes, hasVotes_keep_one, proposal_of, path_trans])

theorem vote_other_proposal (dep : Deployment) (d : Vote) (step : Stepped dep d) (ok : d.ok)
    (live : Live dep.progId d.c) {k : Pubkey} (other : k ≠ d.proposal.key)
    (is' : IsProposal d.committed dep.progId k) :
    at_ dep.progId d.c k = .proposal (proposalAt d.committed k) := by
  have h_only : d.OnlyChanges [d.proposal.key, d.escrow.key, d.record.key, d.voter.key] :=
    by
    have h_use := Proofs.Vote.vote_effect d ok
    simp_all only [ne_eq, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, not_false_eq_true, implies_true]
  have h_eonly : d.escrow.OnlyDataChanges :=
    by
    have h_use := Proofs.Vote.vote_effect d ok
    simp_all only [ne_eq, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, not_false_eq_true, implies_true, true_and]
  have h_eold : Is d.pid VoteEscrow.size GOV_ESCROW_MAGIC d.escrow.old :=
    by
    have h_use := Is.of_record (Proofs.Vote.vote_onlyIf d ok).escrow.2
    simp_all only [ne_eq, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp]
  have h_ekey : d.escrow.key = d.key 1 :=
    by
    have h_use := Eq.refl (d.key 1)
    simp_all only [ne_eq, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, Fin.isValue]
    rfl
  have h_esize : (d.committed.acctOrEmpty d.escrow.key).data.size = VoteEscrow.size.toNat :=
    by
    have h_use := written ok h_eonly
    have h_use_1 := h_eonly.2.2
    have h_use_2 := h_eold.2.1
    have h_use_3 := h_ekey
    simp_all only [ne_eq, Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_imp]
    exact h_use_1
  have h_esc : ¬IsProposal d.committed dep.progId d.escrow.key :=
    by
    have h_use := h_esize
    simp_all only [ne_eq, IsProposal, IsRecord, Attempt.OnlyChanges, Fin.isValue, List.mem_cons,
      List.not_mem_nil, or_false, not_or, and_imp, not_and, not_false_eq_true]
    intro a a_1 a_2
    simp_all only [not_false_eq_true, Fin.isValue]
    obtain ⟨left, right⟩ := is'
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    exact absurd a_2 (by decide)
  have h_rec : ¬IsProposal d.committed dep.progId d.record.key :=
    by
    have h_use := vote_record d ok
    have h_use_1 := step.1
    have h_lem := @proposal_of
    have fwd :
      at_ dep.progId (Attempt.committed d) k = Rec.proposal (proposalAt (Attempt.committed d) k) :=
      proposal_of is'
    simp_all only [ne_eq, Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_imp, at_, not_false_eq_true]
    have fwd :
      at_ dep.progId (Attempt.committed d) k = Rec.proposal (proposalAt (Attempt.committed d) k) :=
      proposal_of is'
    simp_all only [Fin.isValue, at_, not_false_eq_true]
    apply Not.intro
    intro a
    have fwd :
      at_ dep.progId (Attempt.committed d) d.record.key =
        Rec.proposal (proposalAt (Attempt.committed d) d.record.key) :=
      proposal_of a
    simp_all only [Fin.isValue, reduceCtorEq]
  have h_paid : d.voter.committed = { d.voter.old with lamports := d.voter.committed.lamports } :=
    by
    have h_use := Proofs.Vote.vote_effect d ok
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right⟩ := right
    obtain ⟨left_9, right⟩ := right
    (grind [Paid, Attempt.OnlyChanges, at_])
  have h_vot_data :
    (d.committed.acctOrEmpty d.voter.key).data = (d.c.acctOrEmpty d.voter.key).data :=
    by
    have h_use := congrArg ChainAcct.data h_paid
    exact h_use
  have h_vot_owner :
    (d.committed.acctOrEmpty d.voter.key).owner = (d.c.acctOrEmpty d.voter.key).owner :=
    by
    have h_use := congrArg ChainAcct.owner h_paid
    exact h_use
  have h_vot_at : at_ dep.progId d.c d.voter.key = at_ dep.progId d.committed d.voter.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        look x_0 (d.c.acctOrEmpty d.voter.key) =
          look x_0 ((Attempt.committed d).acctOrEmpty d.voter.key) :=
      look_congr h_vot_owner.symm h_vot_data.symm
    simp_all only [ne_eq, Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_imp, at_]
  have h_use := h_only
  have h_use_1 := h_vot_at
  have h_use_2 := proposal_of is'
  by_cases h_case_28 : k = d.escrow.key
  · by_cases h_case_29 : k = d.record.key
    · by_cases h_case_30 : k = d.voter.key
      · subst h_case_28
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, not_false_eq_true, at_, or_self_left, implies_true, ne_eq]
      · subst h_case_28
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, not_false_eq_true, at_, or_self_left, implies_true, ne_eq]
    · by_cases h_case_30 : k = d.voter.key
      · subst h_case_28
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, at_, not_false_eq_true, implies_true, ne_eq]
      · subst h_case_28
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, at_, not_false_eq_true, implies_true, ne_eq]
  · by_cases h_case_29 : k = d.record.key
    · by_cases h_case_30 : k = d.voter.key
      · subst h_case_29
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          or_self, not_or, and_imp, at_, not_false_eq_true, implies_true, ne_eq]
      · subst h_case_29
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, not_true_eq_false]
    · by_cases h_case_30 : k = d.voter.key
      · subst h_case_30
        simp_all only [Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, not_false_eq_true, at_, implies_true, ne_eq]
      ·
        simp_all only [ne_eq, Attempt.OnlyChanges, Fin.isValue, List.mem_cons, List.not_mem_nil,
          or_false, not_or, and_imp, at_, not_false_eq_true, implies_true]

theorem hasVotes_vote_same (dep : Deployment) (c₀ : Chain) (d : Vote)
    (step : Stepped dep d) (ok : d.ok) (has : HasVotes dep c₀ d.c)
    (is' : IsProposal d.committed dep.progId d.proposal.key) :
    ∃ ds : List Vote, InRow dep c₀ ds d.committed ∧
      (∀ v ∈ ds, v.ok ∧ v.proposal.key = d.proposal.key ∧
        v.proposal.before.realm = (proposalAt d.committed d.proposal.key).realm ∧
        v.proposal.before.proposalId = (proposalAt d.committed d.proposal.key).proposalId) ∧
      (ds.map fun v => v.escrow.before.amount.toNat).sum =
        (proposalAt d.committed d.proposal.key).yesVotes.toNat := by
  have h_before :
    IsProposal d.c dep.progId d.proposal.key ∧ proposalAt d.c d.proposal.key = d.proposal.before :=
    by
    have h_use := vote_proposal_before dep d step ok
    simp_all only [HasVotes, and_self]
  have h_after :
    IsProposal d.committed dep.progId d.proposal.key ∧
      proposalAt d.committed d.proposal.key = d.proposal.after :=
    by
    have h_use := vote_proposal_after dep d step ok
    simp_all only [HasVotes, and_self]
  have h_adds :
    d.proposal.after.yesVotes.toNat =
      d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat :=
    by
    have h_use := vote_adds d ok
    simp_all only [HasVotes, Nat.add_left_cancel_iff]
  have h_eff :
    d.proposal.after =
      { d.proposal.before with yesVotes := d.proposal.before.yesVotes + d.escrow.before.amount } :=
    by
    have h_use := (Proofs.Vote.vote_effect d ok).1
    simp_all only [HasVotes, UInt64.toNat_add, Nat.reducePow, Nat.mod_succ_eq_iff_lt,
      Nat.succ_eq_add_one, Nat.reduceAdd]
  have h_use :
    ∀ (x_0 : List Vote), InRow dep c₀ x_0 d.c → InRow dep c₀ (x_0 ++ [d]) (Attempt.committed d) :=
    fun (x_0 : List Vote) (x_1 : InRow dep c₀ x_0 d.c) => inRow_snoc dep c₀ x_0 d x_1 step
  simp_all only [HasVotes, UInt64.toNat_add, Nat.reducePow, Nat.mod_succ_eq_iff_lt,
    Nat.succ_eq_add_one, Nat.reduceAdd]
  obtain ⟨left, right⟩ := has
  obtain ⟨left_1, right_1⟩ := h_before
  obtain ⟨left_2, right_2⟩ := h_after
  obtain ⟨w, h⟩ := left
  (grind [HasVotes])

theorem hasVotes_vote_other (dep : Deployment) (c₀ : Chain) (d : Vote) (e : TxEntry)
    (entry : EntryStep dep d.c e d.committed) (step : Stepped dep d) (ok : d.ok)
    (live : Live dep.progId d.c) (has : HasVotes dep c₀ d.c) {k : Pubkey}
    (other : k ≠ d.proposal.key) (is' : IsProposal d.committed dep.progId k) :
    ∃ ds : List Vote, InRow dep c₀ ds d.committed ∧
      (∀ v ∈ ds, v.ok ∧ v.proposal.key = k ∧
        v.proposal.before.realm = (proposalAt d.committed k).realm ∧
        v.proposal.before.proposalId = (proposalAt d.committed k).proposalId) ∧
      (ds.map fun v => v.escrow.before.amount.toNat).sum =
        (proposalAt d.committed k).yesVotes.toNat := by
  have h_use := vote_other_proposal dep d step ok live other is'
  have h_use_1 :=
    hasVotes_keep_one dep c₀ d.c d.committed k (proposalAt d.committed k)
      ⟨[_], HistoryPath.entry entry (HistoryPath.nil _)⟩ live has
  have h_use_2 := Moved.refl (proposalAt d.committed k)
  simp_all only [ne_eq, forall_const]

theorem hasVotes_vote_at (dep : Deployment) (c₀ : Chain) (d : Vote)
    (step : Stepped dep d) (ok : d.ok)
    (live : Live dep.progId d.c) (has : HasVotes dep c₀ d.c) (k : Pubkey)
    (is' : IsProposal d.committed dep.progId k) :
    ∃ ds : List Vote, InRow dep c₀ ds d.committed ∧
      (∀ v ∈ ds, v.ok ∧ v.proposal.key = k ∧
        v.proposal.before.realm = (proposalAt d.committed k).realm ∧
        v.proposal.before.proposalId = (proposalAt d.committed k).proposalId) ∧
      (ds.map fun v => v.escrow.before.amount.toNat).sum =
        (proposalAt d.committed k).yesVotes.toNat := by
  by_cases h_case_2 : k = d.proposal.key
  · have h_lem := @hasVotes_vote_same
    have h_lem_1 := @hasVotes_vote_other
    subst h_case_2
    have fwd :
      ∃ (ds : List Vote),
        InRow dep c₀ ds (Attempt.committed d) ∧
          (∀ (v : Vote),
              v ∈ ds →
                Attempt.ok v ∧
                  v.proposal.key = d.proposal.key ∧
                    v.proposal.before.realm =
                        (proposalAt (Attempt.committed d) d.proposal.key).realm ∧
                      v.proposal.before.proposalId =
                        (proposalAt (Attempt.committed d) d.proposal.key).proposalId) ∧
            List.sum (List.map (fun (v : Vote) => v.escrow.before.amount.toNat) ds) =
              (proposalAt (Attempt.committed d) d.proposal.key).yesVotes.toNat :=
      hasVotes_vote_same dep c₀ d step ok has is'
    simp_all only [Stepped, and_imp, ne_eq]
  · have h_lem := @hasVotes_vote_same
    have h_lem_1 := @hasVotes_vote_other
    simp_all only [Stepped, and_imp, ne_eq]
    obtain ⟨left, right⟩ := step
    (grind [Stepped, hasVotes_vote_same, hasVotes_vote_other])

theorem hasVotes_vote (dep : Deployment) (c₀ x y : Chain) (e : TxEntry) (d : Vote)
    (notToken : dep.progId ≠ splTokenProgId) (step : EntryStep dep x e y)
    (ran : Ran d dep x e y) (live : Live dep.progId x) (has : HasVotes dep c₀ x) :
    Live dep.progId y ∧ HasVotes dep c₀ y := by
  have h_step : Stepped dep d := by
    have h_use := step
    have h_lem := @hasVotes_vote_at
    have h_lem_1 := @path_trans
    have h_lem_2 := @HistoryPath.nil
    simp_all only [ne_eq, Ran, HasVotes, Stepped, and_imp, forall_exists_index, and_self]
  have h_live : Live dep.progId y := by
    have h_use := vote_step d
    have h_lem := @hasVotes_vote_at
    have h_lem_1 := @path_trans
    have h_lem_2 := @HistoryPath.nil
    simp_all only [ne_eq, Ran, HasVotes, not_false_eq_true, Step, forall_const, and_imp,
      forall_exists_index]
  have h_use := has.1
  have h_use_1 :
    ∀ {x_0 : List TxEntry} {x_1 : Chain},
      HistoryPath (EntryStep dep) y x_0 x_1 → HistoryPath (EntryStep dep) x (e :: x_0) x_1 :=
    HistoryPath.entry step
  have h_lem := @hasVotes_vote_at
  have h_lem_1 := @path_trans
  have h_lem_2 := @HistoryPath.nil
  simp_all only [ne_eq, Ran, HasVotes, true_and, and_imp, forall_exists_index]
  obtain ⟨left, right⟩ := ran
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  subst left_2 left_3 right
  apply And.intro
  · apply @h_lem_1
    · exact h
    · apply @h_use_1
      · apply @h_lem_2
  · intro k a
    (grind [Ran, HasVotes, hasVotes_vote_at, path_trans, HistoryPath.nil])

theorem changed_mem {op : UInt8} {n : Nat} {d : Attempt dispatch op n} {pid k : Pubkey} {keys : List Pubkey}
    (only : d.OnlyChanges keys) (diff : at_ pid d.committed k ≠ at_ pid d.c k) : k ∈ keys := by
  have h_use := only
  simp_all only [Attempt.OnlyChanges, at_, ne_eq, not_false_eq_true, not_true_eq_false,
    implies_true, imp_self, imp_false, Classical.not_not]
  (grind [Attempt.OnlyChanges, at_])

theorem changed_proposal_mem {op : UInt8} {n : Nat} {d : Attempt dispatch op n} {pid k : Pubkey}
    {keys : List Pubkey} {p q : GovProposal} (only : d.OnlyChanges keys)
    (was : at_ pid d.c k = .proposal p) (seen : at_ pid d.committed k = .proposal q)
    (diff : p ≠ q) : k ∈ keys := by
  have h_use : ∀ {x_0 x_1 : Pubkey}, at_ x_0 d.committed x_1 ≠ at_ x_0 d.c x_1 → x_1 ∈ keys :=
    changed_mem only
  simp_all only [Rec.proposal.injEq, ne_eq, implies_true]
  (grind [Rec.proposal.inj])

theorem written_account {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R : Type} {read : ByteArray → R} {i : Fin n} (only : (d.account i read).OnlyDataChanges) :
    (d.committed.acctOrEmpty (d.account i read).key).data =
      (d.after.acctOrEmpty (d.account i read).key).data ∧
    (d.committed.acctOrEmpty (d.account i read).key).owner =
      (d.c.acctOrEmpty (d.account i read).key).owner ∧
    (d.committed.acctOrEmpty (d.account i read).key).lamports =
      (d.c.acctOrEmpty (d.account i read).key).lamports := by
  have h_key : (d.account i read).key = d.key i :=
    by
    have h_use := Eq.refl (d.key i)
    simp_all only
    rfl
  have h_use := written ok only
  simp_all only [and_self]

theorem openRealm_yesVotes (dep : Deployment) (d : OpenRealm) (ok : d.ok) (k : Pubkey)
    (p q : GovProposal) (was : at_ dep.progId d.c k = .proposal p)
    (seen : at_ dep.progId d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_eff :
    (∃ bump,
        CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key bump ∧
          d.realm.after =
            { magic := GOV_REALM_MAGIC, escAuthBump := bump, mint := d.mint.key,
              votingPeriodSlots := d.period, nextProposalId := 0, escrowVault := d.vault.key }) ∧
      d.realm.OnlyDataChanges ∧ d.OnlyChanges [d.realm.key] ∧ d.calls = [] :=
    by
    have h_use := Proofs.OpenRealm.effect d ok
    simp_all only [and_self]
  have h_alw : d.Allowed := by
    have h_lem := @Proofs.OpenRealm.whoCan
    simp_all only [OpenRealm.WhoCan]
  have h_rnew : d.realm.new = d.after.acctOrEmpty (d.account 0 GovRealm.readBytes).key :=
    by
    have h_use := Eq.refl d.realm.new
    simp_all only [Fin.isValue]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_1, right_1⟩ := h
    obtain ⟨left_2, right⟩ := right
    rfl
  have h_rkey : d.realm.key = (d.account 0 GovRealm.readBytes).key :=
    by
    have h_use := Eq.refl d.realm.key
    simp_all only [Fin.isValue]
  have h_rsize : (d.committed.acctOrEmpty d.realm.key).data.size = GovRealm.size.toNat :=
    by
    have h_use := written_account ok h_eff.2.1
    have h_use_1 := h_eff.2.1.2.2
    have h_use_2 := h_alw
    simp_all only [Fin.isValue, GovRealm.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_2, right_1⟩ := right_1
    obtain ⟨left_3, right_2⟩ := h
    obtain ⟨left_4, right⟩ := right
    (grind [OpenRealm.Allowed, IsRecord, Is])
  have h_use := changed_proposal_mem h_eff.2.2.1 was seen
  have h_use_1 := of_proposal seen
  have h_use_2 := h_rsize
  by_cases h_case_30 : p = q
  · subst h_case_30
    simp_all only [Fin.isValue, GovRealm.size, UInt64.reduceToNat, ne_eq, not_true_eq_false,
      List.mem_cons, List.not_mem_nil, or_true, implies_true, Is, GovProposal.size]
  · have fwd : k ∈ [d.realm.key] := h_use h_case_30
    simp_all only [Fin.isValue, GovRealm.size, UInt64.reduceToNat, ne_eq, implies_true, Is,
      GovProposal.size, List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, false_and,
      and_false]

theorem lock_yesVotes (dep : Deployment) (d : LockCoins) (ok : d.ok)
    (notToken : dep.progId ≠ splTokenProgId) (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId d.c k = .proposal p)
    (seen : at_ dep.progId d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_eff :
    d.Allowed ∧
      Transferred d.c d.committed d.mint.key d.coins.key d.vault.key d.voter.key d.amount ∧
        d.escrow.after =
            { magic := GOV_ESCROW_MAGIC, realm := d.realm.key, owner := d.voter.key,
              amount := if d.IsNew then d.amount else d.escrow.before.amount + d.amount,
              unlockSlot := if d.IsNew then 0 else d.escrow.before.unlockSlot } ∧
          d.escrow.OnlyDataChanges ∧
            d.OnlyChanges [d.escrow.key, d.coins.key, d.vault.key] ∧ OneTransfer d.calls :=
    by
    have h_use := Proofs.Lock.lock_effect d ok
    simp_all only [ne_eq, and_self]
  have h_size : d.escrow.old.data.size = VoteEscrow.size.toNat :=
    by
    have h_use := h_eff.1
    simp_all only [ne_eq, true_and, VoteEscrow.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [LockCoins.Allowed, IsRecord, Is])
  have h_esize : (d.committed.acctOrEmpty d.escrow.key).data.size = VoteEscrow.size.toNat :=
    by
    have h_use := written_account ok h_eff.2.2.2.1
    have h_use_1 := h_eff.2.2.2.1.2.2
    have h_use_2 := h_size
    simp_all only [ne_eq, VoteEscrow.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    exact h_use_1
  have h_use := changed_proposal_mem h_eff.2.2.2.2.1 was seen
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      x_0 = d.coins.key ∨ x_0 = d.vault.key →
        at_ dep.progId d.c x_0 = Rec.none ∧ at_ dep.progId (Attempt.committed d) x_0 = Rec.none :=
    token_none notToken h_eff.2.1
  have h_use_2 := of_proposal seen
  have h_use_3 := h_esize
  by_cases h_case_31 : p = q
  · subst h_case_31
    simp_all only [ne_eq, VoteEscrow.size, UInt64.reduceToNat, forall_eq_or_imp, forall_eq,
      not_true_eq_false, List.mem_cons, List.not_mem_nil, or_true, implies_true, Is,
      GovProposal.size]
  · have fwd : k ∈ [d.escrow.key, d.coins.key, d.vault.key] := h_use h_case_31
    simp_all only [ne_eq, VoteEscrow.size, UInt64.reduceToNat, implies_true, forall_eq_or_imp,
      forall_eq, Is, GovProposal.size, List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right_2⟩ := h_use_2
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_1, right_3⟩ := left_1
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_2, right_4⟩ := left_2
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_4⟩ := right_4
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right⟩ := right
    subst right_2
    (grind [Is])

theorem unlock_yesVotes (dep : Deployment) (d : UnlockCoins) (ok : d.ok)
    (notToken : dep.progId ≠ splTokenProgId) (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId d.c k = .proposal p)
    (seen : at_ dep.progId d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_eff :
    d.Allowed ∧
      Transferred d.c d.committed d.mint.key d.vault.key d.coins.key d.authority.key d.amount ∧
        d.escrow.after = { d.escrow.before with amount := d.escrow.before.amount - d.amount } ∧
          d.escrow.OnlyDataChanges ∧
            d.OnlyChanges [d.escrow.key, d.coins.key, d.vault.key] ∧ OneTransfer d.calls :=
    by
    have h_use := Proofs.Lock.unlock_effect d ok
    simp_all only [ne_eq, and_self]
  have h_size : d.escrow.old.data.size = VoteEscrow.size.toNat :=
    by
    have h_use := h_eff.1
    simp_all only [ne_eq, true_and, VoteEscrow.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [UnlockCoins.Allowed, IsRecord, Is])
  have h_esize : (d.committed.acctOrEmpty d.escrow.key).data.size = VoteEscrow.size.toNat :=
    by
    have h_use := written_account ok h_eff.2.2.2.1
    have h_use_1 := h_eff.2.2.2.1.2.2
    have h_use_2 := h_size
    simp_all only [ne_eq, VoteEscrow.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    exact h_use_1
  have h_use := changed_proposal_mem h_eff.2.2.2.2.1 was seen
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      x_0 = d.vault.key ∨ x_0 = d.coins.key →
        at_ dep.progId d.c x_0 = Rec.none ∧ at_ dep.progId (Attempt.committed d) x_0 = Rec.none :=
    token_none notToken h_eff.2.1
  have h_use_2 := of_proposal seen
  have h_use_3 := h_esize
  by_cases h_case_44 : p = q
  · subst h_case_44
    simp_all only [ne_eq, VoteEscrow.size, UInt64.reduceToNat, forall_eq_or_imp, forall_eq,
      not_true_eq_false, List.mem_cons, List.not_mem_nil, or_true, implies_true, Is,
      GovProposal.size]
  · have fwd : k ∈ [d.escrow.key, d.coins.key, d.vault.key] := h_use h_case_44
    simp_all only [ne_eq, VoteEscrow.size, UInt64.reduceToNat, implies_true, forall_eq_or_imp,
      forall_eq, Is, GovProposal.size, List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right_2⟩ := h_use_2
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_1, right_3⟩ := left_1
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_2, right_4⟩ := left_2
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_4⟩ := right_4
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right⟩ := right
    subst right_2
    (grind [Is])

theorem openLockUnlock_yesVotes (dep : Deployment) (x y : Chain) (e : TxEntry)
    (notToken : dep.progId ≠ splTokenProgId) (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId x k = .proposal p) (seen : at_ dep.progId y k = .proposal q)
    (h : (∃ d : OpenRealm, Ran d dep x e y) ∨ (∃ d : LockCoins, Ran d dep x e y) ∨
      (∃ d : UnlockCoins, Ran d dep x e y)) :
    q.yesVotes = p.yesVotes := by
  have h_lem := @openRealm_yesVotes
  have h_lem_1 := @lock_yesVotes
  have h_lem_2 := @unlock_yesVotes
  simp_all only [ne_eq, Ran]
  (grind [Ran, openRealm_yesVotes, lock_yesVotes, unlock_yesVotes])

theorem propose_yesVotes (dep : Deployment) (d : Propose) (pid : d.pid = dep.progId) (ok : d.ok)
    (k : Pubkey) (p q : GovProposal) (was : at_ dep.progId d.c k = .proposal p)
    (seen : at_ dep.progId d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_eff :
    d.proposal.after =
        { magic := GOV_PROP_MAGIC, passed := 0, realm := d.realm.key,
          proposalId := d.realm.before.nextProposalId, actionKind := byteArrayRead d.ix 1,
          targetKind := byteArrayRead d.ix 2, newValue := byteArrayReadU64 d.ix 3,
          targetKey := byteArrayReadPubkey d.ix 11, receiptProgram := byteArrayReadPubkey d.ix 43,
          votingEndSlot := d.c.slot + d.realm.before.votingPeriodSlots,
          snapshotSupply := d.mint.old.splSupply, yesVotes := 0 } ∧
      d.realm.after = { d.realm.before with nextProposalId := d.realm.before.nextProposalId + 1 } ∧
        d.proposal.OnlyDataChanges ∧
          d.realm.OnlyDataChanges ∧ d.OnlyChanges [d.realm.key, d.proposal.key] ∧ d.calls = [] :=
    by
    have h_use := Proofs.Propose.effect d ok
    simp_all only [and_self]
  have h_alw : d.Allowed := by
    have h_lem := @Proofs.Propose.whoCan
    simp_all only [Propose.WhoCan]
  have h_rnew : d.realm.new = d.after.acctOrEmpty (d.account 0 GovRealm.readBytes).key :=
    by
    have h_use := Eq.refl d.realm.new
    simp_all only [Fin.isValue]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    rfl
  have h_rkey : d.realm.key = (d.account 0 GovRealm.readBytes).key :=
    by
    have h_use := Eq.refl d.realm.key
    simp_all only [Fin.isValue]
  have h_rsize : (d.committed.acctOrEmpty d.realm.key).data.size = GovRealm.size.toNat :=
    by
    have h_use := written_account ok h_eff.2.2.2.1
    have h_use_1 := h_eff.2.2.2.1.2.2
    have h_use_2 := h_alw
    simp_all only [Fin.isValue, GovRealm.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    (grind [Propose.Allowed, IsRecord, Is])
  have h_unused : at_ dep.progId d.c d.proposal.key = .none :=
    by
    have h_use := free_of_unused h_alw.proposal.2.2
    have h_use_1 := pid
    simp_all only [at_, Fin.isValue, GovRealm.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    exact h_use
  have h_use := changed_proposal_mem h_eff.2.2.2.2.1 was seen
  have h_use_1 := of_proposal seen
  have h_use_2 := h_rsize
  have h_use_3 := h_unused
  by_cases h_case_51 : p = q
  · subst h_case_51
    simp_all only [Fin.isValue, GovRealm.size, UInt64.reduceToNat, ne_eq, not_true_eq_false,
      List.mem_cons, List.not_mem_nil, or_true, implies_true, Is, GovProposal.size]
  · have fwd : k ∈ [d.realm.key, d.proposal.key] := h_use h_case_51
    simp_all only [Fin.isValue, GovRealm.size, UInt64.reduceToNat, ne_eq, implies_true, Is,
      GovProposal.size, List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_1, right_2⟩ := left_1
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    subst right_1
    (grind [Is])

theorem finalize_yesVotes (dep : Deployment) (d : Finalize) (ok : d.ok) (k : Pubkey)
    (p q : GovProposal) (was : at_ dep.progId d.c k = .proposal p)
    (seen : at_ dep.progId d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_eff :
    d.proposal.after = { d.proposal.before with passed := 1 } ∧
      d.proposal.OnlyDataChanges ∧ d.OnlyChanges [d.proposal.key] ∧ d.calls = [] :=
    by
    have h_use := Proofs.Decide.finalize_effect d ok
    simp_all only [and_self]
  have h_data :
    (d.committed.acctOrEmpty d.proposal.key).data = (d.after.acctOrEmpty d.proposal.key).data :=
    by
    have h_use := written_account ok h_eff.2.1
    simp_all only
  have h_before : d.proposal.before = GovProposal.readBytes (d.c.acctOrEmpty d.proposal.key).data :=
    by
    have h_use := Eq.refl d.proposal.before
    simp_all only
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    rfl
  have h_after :
    d.proposal.after = GovProposal.readBytes ((Attempt.after d).acctOrEmpty d.proposal.key).data :=
    by
    have h_use := Eq.refl d.proposal.after
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    exact h_use
  have h_use := changed_proposal_mem h_eff.2.2.1 was seen
  have h_use_1 := of_proposal was
  have h_use_2 := of_proposal seen
  have h_use_3 := congrArg GovProposal.readBytes h_data
  by_cases h_case_65 : p = q
  · subst h_case_65
    simp_all only [ne_eq, not_true_eq_false, List.mem_cons, List.not_mem_nil, or_true, implies_true]
  · have fwd : k ∈ [d.proposal.key] := h_use h_case_65
    simp_all only [ne_eq, implies_true, List.mem_cons, List.not_mem_nil, or_false]

theorem proposeFinalize_yesVotes (dep : Deployment) (x y : Chain) (e : TxEntry)
    (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId x k = .proposal p) (seen : at_ dep.progId y k = .proposal q)
    (h : (∃ d : Propose, Ran d dep x e y) ∨ (∃ d : Finalize, Ran d dep x e y)) :
    q.yesVotes = p.yesVotes := by
  have h_lem := @propose_yesVotes
  have h_lem_1 := @finalize_yesVotes
  simp_all only [Ran]
  (grind [Ran, propose_yesVotes, finalize_yesVotes])

theorem nonVote_yesVotes_1 (dep : Deployment) (x y : Chain) (e : TxEntry)
    (notToken : dep.progId ≠ splTokenProgId) (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId x k = .proposal p) (seen : at_ dep.progId y k = .proposal q)
    (h : (∃ d : OpenRealm, Ran d dep x e y) ∨ (∃ d : LockCoins, Ran d dep x e y) ∨
      (∃ d : UnlockCoins, Ran d dep x e y) ∨ (∃ d : Propose, Ran d dep x e y) ∨
      (∃ d : Finalize, Ran d dep x e y)) :
    q.yesVotes.toNat = p.yesVotes.toNat := by
  have h_use : ∀ {x_0 x_1 : UInt64}, x_0 = x_1 → x_0.toNat = x_1.toNat := congrArg UInt64.toNat
  simp_all only [ne_eq, implies_true]
  cases h with
  | inl
    h_1 =>
    have fwd : q.yesVotes = p.yesVotes :=
      (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry) (x_4 : x_0.progId ≠ splTokenProgId)
            (x_5 : Pubkey) (x_6 x_7 : GovProposal) (x_8 : at_ x_0.progId x_1 x_5 = Rec.proposal x_6)
            (x_9 : at_ x_0.progId x_2 x_5 = Rec.proposal x_7)
            (x_10 : ∃ (d : OpenRealm), Ran d x_0 x_1 x_3 x_2) =>
          openLockUnlock_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 (Or.inl x_10))
        dep x y e notToken k p q was seen h_1
    simp_all only
  | inr h_2 =>
    cases h_2 with
    | inl
      h =>
      have fwd : q.yesVotes = p.yesVotes :=
        (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry)
              (x_4 : x_0.progId ≠ splTokenProgId) (x_5 : Pubkey) (x_6 x_7 : GovProposal)
              (x_8 : at_ x_0.progId x_1 x_5 = Rec.proposal x_6)
              (x_9 : at_ x_0.progId x_2 x_5 = Rec.proposal x_7)
              (x_10 : ∃ (d : LockCoins), Ran d x_0 x_1 x_3 x_2) =>
            openLockUnlock_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 (Or.inr (Or.inl x_10)))
          dep x y e notToken k p q was seen h
      simp_all only
    | inr h_1 =>
      cases h_1 with
      | inl
        h =>
        have fwd : q.yesVotes = p.yesVotes :=
          (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry)
                (x_4 : x_0.progId ≠ splTokenProgId) (x_5 : Pubkey) (x_6 x_7 : GovProposal)
                (x_8 : at_ x_0.progId x_1 x_5 = Rec.proposal x_6)
                (x_9 : at_ x_0.progId x_2 x_5 = Rec.proposal x_7)
                (x_10 : ∃ (d : UnlockCoins), Ran d x_0 x_1 x_3 x_2) =>
              openLockUnlock_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9
                (Or.inr (Or.inr x_10)))
            dep x y e notToken k p q was seen h
        simp_all only
      | inr h_2 =>
        cases h_2 with
        | inl
          h =>
          have fwd : q.yesVotes = p.yesVotes :=
            (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry) (x_4 : Pubkey)
                  (x_5 x_6 : GovProposal) (x_7 : at_ x_0.progId x_1 x_4 = Rec.proposal x_5)
                  (x_8 : at_ x_0.progId x_2 x_4 = Rec.proposal x_6)
                  (x_9 : ∃ (d : Propose), Ran d x_0 x_1 x_3 x_2) =>
                proposeFinalize_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 (Or.inl x_9))
              dep x y e k p q was seen h
          simp_all only
        | inr
          h_1 =>
          have fwd : q.yesVotes = p.yesVotes :=
            (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry) (x_4 : Pubkey)
                  (x_5 x_6 : GovProposal) (x_7 : at_ x_0.progId x_1 x_4 = Rec.proposal x_5)
                  (x_8 : at_ x_0.progId x_2 x_4 = Rec.proposal x_6)
                  (x_9 : ∃ (d : Finalize), Ran d x_0 x_1 x_3 x_2) =>
                proposeFinalize_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 (Or.inr x_9))
              dep x y e k p q was seen h_1
          simp_all only

theorem closedTo_src_none {op : UInt8} {n : Nat} {d : Attempt dispatch op n}
    {R S : Type} {i j : Fin n} {readR : ByteArray → R} {readS : ByteArray → S}
    (closed : ClosedTo (d.account i readR) (d.account j readS)) (pid : Pubkey) :
    at_ pid d.committed (d.account i readR).key = .none := by
  have h_src : (d.account i readR).committed.data.size = 0 :=
    by
    have h_use := closed
    have h_lem := @look_empty
    (grind [ClosedTo, AttemptAccount.Closed, at_, look_empty])
  have h_comm : (d.account i readR).committed = d.committed.acctOrEmpty (d.account i readR).key :=
    by
    have h_use := Eq.refl (d.account i readR).committed
    have h_lem := @look_empty
    have fwd : look pid (d.account i readR).committed = Rec.none := look_empty h_src
    simp_all only [ByteArray.size_eq_zero_iff]
    rfl
  have h_lem := @look_empty
  have fwd : look pid (d.account i readR).committed = Rec.none := look_empty h_src
  simp_all only [ByteArray.size_eq_zero_iff, at_]

theorem closedTo_dst_same {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R S : Type} {i j : Fin n} {readR : ByteArray → R} {readS : ByteArray → S}
    (closed : ClosedTo (d.account i readR) (d.account j readS)) (pid : Pubkey)
    (live : (d.c.acctOrEmpty (d.account j readS).key).lamports ≠ 0) :
    at_ pid d.committed (d.account j readS).key = at_ pid d.c (d.account j readS).key := by
  have h_j : (d.account j readS).key = d.key j :=
    by
    have h_use := Eq.refl (d.key j)
    have h_lem := @look_congr
    simp_all only [ne_eq]
    rfl
  have h_new : (d.account j readS).new = d.after.acctOrEmpty (d.account j readS).key :=
    by
    have h_use := Eq.refl (d.account j readS).new
    have h_lem := @look_congr
    simp_all only [ne_eq]
    rfl
  have h_old : (d.account j readS).old = d.c.acctOrEmpty (d.account j readS).key :=
    by
    have h_use := Eq.refl (d.account j readS).old
    have h_lem := @look_congr
    simp_all only [ne_eq]
    rfl
  have h_comm : (d.account j readS).committed = d.committed.acctOrEmpty (d.account j readS).key :=
    by
    have h_use := Eq.refl (d.account j readS).committed
    have h_lem := @look_congr
    simp_all only [ne_eq]
    rfl
  have h_full : (d.after.acctOrEmpty (d.key j)).lamports ≠ 0 :=
    by
    have h_use := closed
    have h_use_1 := live
    have h_lem := @UInt64.toNat_inj
    have h_lem_1 := @look_congr
    apply Not.intro
    intro a
    (grind [ClosedTo, UInt64.toNat_inj, at_, look_congr])
  have h_surv : d.after.acctOrEmpty (d.key j) = d.committed.acctOrEmpty (d.key j) :=
    by
    have h_use := d.after_survivor ok h_full
    have h_lem := @look_congr
    simp_all only [ne_eq]
  have h_eq :
    d.committed.acctOrEmpty (d.account j readS).key =
      { d.c.acctOrEmpty (d.account j readS).key with
        lamports := (d.after.acctOrEmpty (d.account j readS).key).lamports } :=
    by
    have h_use := closed
    have h_use_1 := h_surv
    have h_lem := @look_congr
    (grind [ClosedTo, at_, look_congr])
  have h_use := congrArg ChainAcct.owner h_eq
  have h_use_1 := congrArg ChainAcct.data h_eq
  have h_lem := @look_congr
  have fwd :
    look pid (d.committed.acctOrEmpty (d.account j readS).key) =
      look pid
        (let __src := d.c.acctOrEmpty (d.account j readS).key;
        { key := __src.key, owner := __src.owner,
          lamports := (d.after.acctOrEmpty (d.account j readS).key).lamports, data := __src.data,
          executable := __src.executable }) :=
    look_congr h_use h_use_1
  exact fwd

theorem closedTo_proposal_eq {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R S : Type} {i j : Fin n} {readR : ByteArray → R} {readS : ByteArray → S}
    (closed : ClosedTo (d.account i readR) (d.account j readS))
    (only : d.OnlyChanges [(d.account i readR).key, (d.account j readS).key])
    {pid k : Pubkey} (live : Live pid d.c) {p q : GovProposal}
    (was : at_ pid d.c k = .proposal p) (seen : at_ pid d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_use := changed_proposal_mem only was seen
  have h_use_1 := closedTo_src_none closed pid
  have h_use_2 := closedTo_dst_same ok closed pid
  by_cases h_case_22 : p = q
  · subst h_case_22
    simp_all only [Live, ne_eq, not_true_eq_false, List.mem_cons, List.not_mem_nil, or_true,
      implies_true]
  · have fwd : k ∈ [(d.account i readR).key, (d.account j readS).key] := h_use h_case_22
    simp_all only [Live, ne_eq, not_false_eq_true, imp_self, List.mem_cons, List.not_mem_nil,
      or_false]
    (grind [Live])

theorem close_yesVotes (dep : Deployment) (x y : Chain) (e : TxEntry)
    (notToken : dep.progId ≠ splTokenProgId) (live : Live dep.progId x) (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId x k = .proposal p) (seen : at_ dep.progId y k = .proposal q)
    (h : (∃ d : CloseEscrow, Ran d dep x e y) ∨ (∃ d : CloseRecord, Ran d dep x e y) ∨
      (∃ d : CloseProposal, Ran d dep x e y)) :
    q.yesVotes = p.yesVotes := by
  have h_lem := @Proofs.Close.escrow_effect
  have h_lem_1 := @Proofs.Vote.record_effect
  have h_lem_2 := @Proofs.Close.proposal_effect
  have h_lem_3 := @closedTo_proposal_eq
  simp_all only [ne_eq, Ran, CloseEscrow.Effect, CloseRecord.Effect, CloseProposal.Effect]
  (grind [Ran, CloseEscrow.Effect, CloseRecord.Effect, CloseProposal.Effect,
      Proofs.Close.escrow_effect, Proofs.Vote.record_effect, Proofs.Close.proposal_effect,
      closedTo_proposal_eq])

theorem veto_yesVotes_one (dep : Deployment) (d : Veto) (ok : d.ok) (k : Pubkey)
    (p q : GovProposal) (was : at_ dep.progId d.c k = .proposal p)
    (seen : at_ dep.progId d.committed k = .proposal q) :
    q.yesVotes = p.yesVotes := by
  have h_eff :
    d.veto.after = { d.veto.before with passed := 1 } ∧
      d.proposal.after = { d.proposal.before with passed := 2 } ∧
        d.veto.OnlyDataChanges ∧
          d.proposal.OnlyDataChanges ∧ d.OnlyChanges [d.veto.key, d.proposal.key] ∧ d.calls = [] :=
    by
    have h_use := Proofs.Decide.veto_effect d ok
    simp_all only [and_self]
  have h_vdata :
    (d.committed.acctOrEmpty d.veto.key).data = (d.after.acctOrEmpty d.veto.key).data :=
    by
    have h_use := written_account ok h_eff.2.2.1
    simp_all only
  have h_pdata :
    (d.committed.acctOrEmpty d.proposal.key).data = (d.after.acctOrEmpty d.proposal.key).data :=
    by
    have h_use := written_account ok h_eff.2.2.2.1
    simp_all only
  have h_vbefore : d.veto.before = GovProposal.readBytes (d.c.acctOrEmpty d.veto.key).data :=
    by
    have h_use := Eq.refl d.veto.before
    simp_all only
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    rfl
  have h_vafter :
    d.veto.after = GovProposal.readBytes ((Attempt.after d).acctOrEmpty d.veto.key).data :=
    by
    have h_use := Eq.refl d.veto.after
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    exact h_use
  have h_pbefore :
    d.proposal.before = GovProposal.readBytes (d.c.acctOrEmpty d.proposal.key).data :=
    by
    have h_use := Eq.refl d.proposal.before
    simp_all only
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    rfl
  have h_pafter :
    d.proposal.after = GovProposal.readBytes ((Attempt.after d).acctOrEmpty d.proposal.key).data :=
    by
    have h_use := Eq.refl d.proposal.after
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    exact h_use
  have h_use := changed_proposal_mem h_eff.2.2.2.2.1 was seen
  have h_use_1 := of_proposal was
  have h_use_2 := of_proposal seen
  have h_use_3 := congrArg GovProposal.readBytes h_vdata
  have h_use_4 := congrArg GovProposal.readBytes h_pdata
  by_cases h_case_103 : p = q
  · subst h_case_103
    simp_all only [ne_eq, not_true_eq_false, List.mem_cons, List.not_mem_nil, or_true, implies_true]
  · have fwd : k ∈ [d.veto.key, d.proposal.key] := h_use h_case_103
    simp_all only [ne_eq, implies_true, List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨left, right⟩ := h_eff
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right_2⟩ := h_use_2
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    subst right_1 right_2
    (grind [])

theorem veto_yesVotes (dep : Deployment) (x y : Chain) (e : TxEntry)
    (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId x k = .proposal p) (seen : at_ dep.progId y k = .proposal q)
    (h : ∃ d : Veto, Ran d dep x e y) :
    q.yesVotes = p.yesVotes := by
  simp_all only [Ran]
  obtain ⟨w, h⟩ := h
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  subst left_2 left_3 right
  have fwd : q.yesVotes = p.yesVotes := veto_yesVotes_one dep w left k p q was seen
  simp_all only

theorem nonVote_yesVotes_2 (dep : Deployment) (x y : Chain) (e : TxEntry)
    (notToken : dep.progId ≠ splTokenProgId) (live : Live dep.progId x) (k : Pubkey) (p q : GovProposal)
    (was : at_ dep.progId x k = .proposal p) (seen : at_ dep.progId y k = .proposal q)
    (h : (∃ d : CloseEscrow, Ran d dep x e y) ∨ (∃ d : CloseRecord, Ran d dep x e y) ∨
      (∃ d : CloseProposal, Ran d dep x e y) ∨ (∃ d : Veto, Ran d dep x e y)) :
    q.yesVotes.toNat = p.yesVotes.toNat := by
  have h_use : ∀ {x_0 x_1 : UInt64}, x_0 = x_1 → x_0.toNat = x_1.toNat := congrArg UInt64.toNat
  simp_all only [ne_eq, implies_true, forall_exists_index]
  cases h with
  | inl
    h_1 =>
    have fwd : q.yesVotes = p.yesVotes :=
      (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry) (x_4 : x_0.progId ≠ splTokenProgId)
            (x_5 : Live x_0.progId x_1) (x_6 : Pubkey) (x_7 x_8 : GovProposal)
            (x_9 : at_ x_0.progId x_1 x_6 = Rec.proposal x_7)
            (x_10 : at_ x_0.progId x_2 x_6 = Rec.proposal x_8)
            (x_11 : ∃ (d : CloseEscrow), Ran d x_0 x_1 x_3 x_2) =>
          close_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 (Or.inl x_11))
        dep x y e notToken live k p q was seen h_1
    simp_all only
  | inr h_2 =>
    cases h_2 with
    | inl
      h =>
      have fwd : q.yesVotes = p.yesVotes :=
        (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry)
              (x_4 : x_0.progId ≠ splTokenProgId) (x_5 : Live x_0.progId x_1) (x_6 : Pubkey)
              (x_7 x_8 : GovProposal) (x_9 : at_ x_0.progId x_1 x_6 = Rec.proposal x_7)
              (x_10 : at_ x_0.progId x_2 x_6 = Rec.proposal x_8)
              (x_11 : ∃ (d : CloseRecord), Ran d x_0 x_1 x_3 x_2) =>
            close_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 (Or.inr (Or.inl x_11)))
          dep x y e notToken live k p q was seen h
      simp_all only
    | inr h_1 =>
      cases h_1 with
      | inl
        h =>
        have fwd : q.yesVotes = p.yesVotes :=
          (fun (x_0 : Deployment) (x_1 x_2 : Chain) (x_3 : TxEntry)
                (x_4 : x_0.progId ≠ splTokenProgId) (x_5 : Live x_0.progId x_1) (x_6 : Pubkey)
                (x_7 x_8 : GovProposal) (x_9 : at_ x_0.progId x_1 x_6 = Rec.proposal x_7)
                (x_10 : at_ x_0.progId x_2 x_6 = Rec.proposal x_8)
                (x_11 : ∃ (d : CloseProposal), Ran d x_0 x_1 x_3 x_2) =>
              close_yesVotes x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 (Or.inr (Or.inr x_11)))
            dep x y e notToken live k p q was seen h
        simp_all only
      | inr
        h_2 =>
        have fwd : q.yesVotes = p.yesVotes := veto_yesVotes dep x y e k p q was seen h_2
        simp_all only

theorem hasVotes_ours (dep : Deployment) (c₀ x y : Chain)
    (ms : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (program : dep.entrypoint = dispatch) (notToken : dep.progId ≠ splTokenProgId)
    (step : EntryStep dep x (.ours ms signers data calls) y)
    (live : Live dep.progId x) (has : HasVotes dep c₀ x) :
    Live dep.progId y ∧ HasVotes dep c₀ y := by
  have h_ours : Change dep.progId signers x y ∧ Live dep.progId y :=
    by
    have h_use := ours_step program notToken step live
    simp_all only [ne_eq, and_self]
  have h_desc :
    (∃ d : OpenRealm, Ran d dep x (.ours ms signers data calls) y) ∨
      (∃ d : LockCoins, Ran d dep x (.ours ms signers data calls) y) ∨
        (∃ d : UnlockCoins, Ran d dep x (.ours ms signers data calls) y) ∨
          (∃ d : Propose, Ran d dep x (.ours ms signers data calls) y) ∨
            (∃ d : Vote, Ran d dep x (.ours ms signers data calls) y) ∨
              (∃ d : Finalize, Ran d dep x (.ours ms signers data calls) y) ∨
                (∃ d : CloseEscrow, Ran d dep x (.ours ms signers data calls) y) ∨
                  (∃ d : CloseRecord, Ran d dep x (.ours ms signers data calls) y) ∨
                    (∃ d : CloseProposal, Ran d dep x (.ours ms signers data calls) y) ∨
                      (∃ d : Veto, Ran d dep x (.ours ms signers data calls) y) :=
    by
    have h_use := described dep x y ms signers data calls program step
    simp_all only [ne_eq]
  have h_use := hasVotes_vote dep c₀ x y (.ours ms signers data calls)
  have h_use_1 :=
    hasVotes_of_change_eq dep c₀ x y (.ours ms signers data calls) signers step live has h_ours.1
      h_ours.2
  have h_use_2 := nonVote_yesVotes_1 dep x y (.ours ms signers data calls)
  have h_use_3 := nonVote_yesVotes_2 dep x y (.ours ms signers data calls)
  set_option tactic.hygienic false in cases h_case_85 : h_desc
  · subst h_case_85
    simp_all only [ne_eq, not_false_eq_true, true_and, forall_const, true_or]
    obtain ⟨left, right⟩ := h_ours
    obtain ⟨w, h⟩ := h
    (grind [])
  · subst h_case_85
    simp_all only [ne_eq, not_false_eq_true, true_and, forall_const]
    obtain ⟨left, right⟩ := h_ours
    (grind [])

theorem isProposal_of_at_eq {pid : Pubkey} {x y : Chain} (live : Live pid x)
    (same : at_ pid y = at_ pid x) {k : Pubkey} (is : IsProposal y pid k) :
    IsProposal x pid k ∧ proposalAt x k = proposalAt y k := by
  have h_use := (congrFun same k).symm.trans (proposal_of is)
  have h_use_1 :
    ∀ {x_0 : Pubkey} {x_1 : GovProposal},
      at_ pid x x_0 = Rec.proposal x_1 → IsProposal x pid x_0 ∧ x_1 = proposalAt x x_0 :=
    of_proposal_at live
  have fwd : IsProposal x pid k ∧ proposalAt y k = proposalAt x k := h_use_1 h_use
  simp_all only [Rec.proposal.injEq, true_and, and_self]

theorem hasVotes_of_eq (dep : Deployment) (c₀ x y : Chain)
    (leads : ∃ between, HistoryPath (EntryStep dep) x between y)
    (same : at_ dep.progId y = at_ dep.progId x)
    (live : Live dep.progId x) (has : HasVotes dep c₀ x) : HasVotes dep c₀ y := by
  have h_use :
    ∀ {x_0 : Pubkey},
      IsProposal y dep.progId x_0 →
        IsProposal x dep.progId x_0 ∧ proposalAt x x_0 = proposalAt y x_0 :=
    isProposal_of_at_eq live same
  have h_lem := @inRow_later
  have h_lem_1 := @path_trans
  simp_all only [HasVotes, forall_exists_index]
  obtain ⟨w, h⟩ := leads
  obtain ⟨left, right⟩ := has
  obtain ⟨w_1, h_1⟩ := left
  (grind [HasVotes, inRow_later, path_trans])

theorem hasVotes_entry (dep : Deployment) (c₀ x y : Chain) (e : TxEntry)
    (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (notToken : dep.progId ≠ splTokenProgId)
    (step : EntryStep dep x e y) (live : Live dep.progId x) (has : HasVotes dep c₀ x) :
    Live dep.progId y ∧ HasVotes dep c₀ y := by
  have h_other :
    ∀ p, EntryStep dep x (.other p) y → at_ dep.progId y = at_ dep.progId x ∧ Live dep.progId y :=
    by
    intro p
    intro _
    have h_use :
      ∀ {x_0 : Chain} {x_1 : Pubkey} {x_2 : Chain},
        EntryStep dep x_0 (TxEntry.other x_1) x_2 →
          Live dep.progId x_0 → at_ dep.progId x_2 = at_ dep.progId x_0 ∧ Live dep.progId x_2 :=
      other_step notSystem
    simp_all only [ne_eq, not_false_eq_true]
    (grind [hasVotes_ours, HistoryPath.entry, HistoryPath.nil])
  have h_use := hasVotes_of_eq dep c₀ x y
  set_option tactic.hygienic false in cases h_case_63 : e
  · have h_lem := @hasVotes_ours
    subst h_case_63
    simp_all only [ne_eq, not_false_eq_true, forall_const, forall_exists_index]
    (grind [hasVotes_ours, HistoryPath.entry, HistoryPath.nil])
  · have h_lem_1 := @HistoryPath.entry
    have h_lem_2 := @HistoryPath.nil
    subst h_case_63
    have fwd : at_ dep.progId y = at_ dep.progId x ∧ Live dep.progId y := h_other programId step
    simp_all only [ne_eq, not_false_eq_true, and_self, implies_true, forall_const,
      forall_exists_index, true_and]
    obtain ⟨left, right⟩ := fwd
    apply h_use
    · apply @h_lem_1
      · exact step
      · apply @h_lem_2

theorem hasVotes_reap (dep : Deployment) (c₀ c₁ : Chain)
    (live : Live dep.progId c₁) (has : HasVotes dep c₀ c₁) :
    Live dep.progId (reapZeroLamportAccounts c₁) ∧ HasVotes dep c₀ (reapZeroLamportAccounts c₁) := by
  have h_use := reap_step live
  have h_use_1 := hasVotes_of_eq dep c₀ c₁ (reapZeroLamportAccounts c₁)
  have h_lem := @HistoryPath.reap
  have h_lem_1 := @HistoryPath.nil
  simp_all only [forall_const, forall_exists_index, true_and]
  obtain ⟨left, right⟩ := h_use
  apply h_use_1
  · apply @h_lem
    apply @h_lem_1

theorem hasVotes_time (dep : Deployment) (c₀ c₁ c₂ : Chain)
    (slot : c₁.slot.toNat ≤ c₂.slot.toNat) (accts : c₂.accts = c₁.accts)
    (live : Live dep.progId c₁) (has : HasVotes dep c₀ c₁) :
    Live dep.progId c₂ ∧ HasVotes dep c₀ c₂ := by
  have h_same : at_ dep.progId c₂ = at_ dep.progId c₁ :=
    by
    have h_use := accts
    simp_all only
    (grind [at_, Chain.acctOrEmpty, HistoryPath.nil])
  have h_live : Live dep.progId c₂ := by
    intro k
    intro _
    have h_use := live
    have h_use_1 := accts
    have h_use_2 := h_same
    simp_all only [Live, ne_eq, Chain.acctOrEmpty, not_false_eq_true, implies_true]
  have h_use := hasVotes_of_eq dep c₀ c₁ c₂
  have h_use_1 :
    ∀ {x_0 : Chain → TxEntry → Chain → Prop} {x_1 : List TxEntry} {x_2 : Chain},
      HistoryPath x_0 c₂ x_1 x_2 → HistoryPath x_0 c₁ x_1 x_2 :=
    HistoryPath.time slot accts
  have h_lem := @HistoryPath.nil
  simp_all only [forall_const, forall_exists_index, true_and]
  apply h_use
  · apply @h_use_1
    apply @h_lem

theorem tally_attained_path (dep : Deployment) (c₀ x c : Chain) (rest : List TxEntry)
    (on₀ : OnChain dep c₀) (path : HistoryPath (EntryStep dep) x rest c)
    (live : Live dep.progId x) (has : HasVotes dep c₀ x) : HasVotes dep c₀ c := by
  have h_ep : dep.entrypoint = dispatch :=
    by
    have h_use := on₀.1.1
    simp_all only [ne_eq]
  have h_sys : dep.progId ≠ systemProgId :=
    by
    have h_use := on₀.1.2.1
    simp_all only [ne_eq, not_false_eq_true]
  have h_tok : dep.progId ≠ splTokenProgId :=
    by
    have h_use := on₀.2
    simp_all only [ne_eq, not_false_eq_true]
  set_option tactic.hygienic false in induction path
  · simp_all only [ne_eq, not_false_eq_true]
  · have h_lem := @hasVotes_entry
    simp_all only [ne_eq, not_false_eq_true]
    (grind [hasVotes_entry, hasVotes_reap, hasVotes_time])
  · have h_lem_1 := @hasVotes_reap
    simp_all only [ne_eq, not_false_eq_true, forall_const]
    (grind [hasVotes_entry, hasVotes_reap, hasVotes_time])
  · have h_lem_2 := @hasVotes_time
    simp_all only [ne_eq, not_false_eq_true]
    (grind [hasVotes_entry, hasVotes_reap, hasVotes_time])

theorem tally_attained (dep : Deployment) (c₀ c : Chain) (history : List TxEntry) (k : Pubkey)
    (on₀ : OnChain dep c₀) (fresh : ∀ a, (c₀.acctOrEmpty a).owner ≠ dep.progId)
    (path : HistoryPath (EntryStep dep) c₀ history c) (is : IsProposal c dep.progId k) :
    let p := proposalAt c k
    ∃ ds : List Vote, InRow dep c₀ ds c ∧
      (∀ d ∈ ds, d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = p.realm ∧
        d.proposal.before.proposalId = p.proposalId) ∧
      (ds.map fun d => d.escrow.before.amount.toNat).sum = p.yesVotes.toNat := by
  intro p
  have h_live₀ : Live dep.progId c₀ :=
    by
    have h_use := OnChain.good on₀
    have fwd : (c₀.acctOrEmpty k).owner ≠ dep.progId := fresh k
    simp_all only [ne_eq, not_false_eq_true]
  have h_has₀ : HasVotes dep c₀ c₀ := by
    have h_use := fresh
    have h_lem := @HistoryPath.nil
    have h_lem_1 := @proposal_of
    have fwd : (c₀.acctOrEmpty k).owner ≠ dep.progId := fresh k
    have fwd_1 : look dep.progId (c₀.acctOrEmpty k) = Rec.none := look_foreign fwd
    have fwd_2 : at_ dep.progId c k = Rec.proposal (proposalAt c k) := proposal_of is
    simp_all only [ne_eq, not_false_eq_true, implies_true, at_, HasVotes]
    apply And.intro
    · apply Exists.intro
      · apply @h_lem
    · intro k_1 a
      have fwd : at_ dep.progId c₀ k_1 = Rec.proposal (proposalAt c₀ k_1) := proposal_of a
      have fwd_1 : ¬(c₀.acctOrEmpty k_1).owner = dep.progId := h_use k_1
      have fwd_2 : look dep.progId (c₀.acctOrEmpty k_1) = Rec.none := look_foreign fwd_1
      simp_all only [at_, not_false_eq_true, reduceCtorEq]
  have h_use := tally_attained_path dep c₀ c₀ c history on₀ path h_live₀ h_has₀
  have fwd : (c₀.acctOrEmpty k).owner ≠ dep.progId := fresh k
  simp_all only [ne_eq, HasVotes, not_false_eq_true, p]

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
  intro dep
  intro c₀
  intro c
  intro history
  intro k
  intro _
  intro _
  intro _
  intro _
  intro p
  rename_i a a_1 a_2 a_3
  have fwd :
    have p := proposalAt c k;
    ∃ (ds : List Vote),
      InRow dep c₀ ds c ∧
        (∀ (d : Vote),
            d ∈ ds →
              Attempt.ok d ∧
                d.proposal.key = k ∧
                  d.proposal.before.realm = p.realm ∧ d.proposal.before.proposalId = p.proposalId) ∧
          List.sum (List.map (fun (d : Vote) => d.escrow.before.amount.toNat) ds) =
            p.yesVotes.toNat :=
    tally_attained dep c₀ c history k a a_1 a_2 a_3
  simp_all only [ne_eq, not_false_eq_true, implies_true, and_true, p]
  intro ds a_4 a_5
  have fwd_1 :
    List.sum (List.map (fun (d : Vote) => d.escrow.before.amount.toNat) ds) ≤
      (proposalAt c k).yesVotes.toNat :=
    tally_upper dep c₀ c k ds a a_4 a_3 a_5
  simp_all only [not_false_eq_true, implies_true]

end Percolator.Governance.Audit
