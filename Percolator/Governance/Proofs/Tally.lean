import Percolator.Governance.Proofs.History

/-!
# The tally of a proposal is exactly the votes that were cast on it

No votes add up to more than the tally: `OneProposalPerNumber` leads from the tally after one vote to the tally before
the next (`tally_le`). And there are votes that add up to it: along the history, every proposal has a list of them
(`Tallied`). Only `CastVote` changes the votes of a proposal that is there (`vote_or_same`).
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Tally
open LeanSVM Percolator.GovernanceModule Percolator.Governance.Audit
open LeanSVM.Verify hiding Ran
open Percolator.Governance.Proofs.History

/-- Votes in a row stay in a row while the history goes on. -/
theorem inRow_later (dep : Deployment) (c c' c'' : Chain) (ds : List Vote) (row : InRow dep c ds c')
    (more : Leads dep c' c'') : InRow dep c ds c'' := by
  induction ds generalizing c with
  | nil =>
    obtain ⟨_, first⟩ := row
    obtain ⟨_, then_⟩ := more
    exact path_trans first then_
  | cons d ds ih => exact ⟨row.1, row.2.1, ih _ row.2.2⟩

/-- One more vote at the end. -/
theorem inRow_snoc (dep : Deployment) (c : Chain) (ds : List Vote) (d : Vote) (row : InRow dep c ds d.c)
    (step : Stepped dep d) : InRow dep c (ds ++ [d]) d.committed := by
  induction ds generalizing c with
  | nil => exact ⟨row, step, _, .nil _⟩
  | cons e ds ih => exact ⟨row.1, row.2.1, ih _ row.2.2⟩

/-- A successful vote adds the coins of the escrow, and nothing wraps. -/
theorem vote_adds (d : Vote) (ok : d.ok) :
    d.proposal.after.yesVotes.toNat = d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat := by
  rw [(Proofs.Vote.vote_effect d ok).1]
  exact MathAuto.toNat_add_eq (Proofs.Vote.vote_onlyIf d ok).coins.2

theorem inRow_leads (dep : Deployment) (c c' : Chain) (ds : List Vote) (row : InRow dep c ds c') :
    Leads dep c c' := by
  induction ds generalizing c with
  | nil => exact row
  | cons d ds ih =>
    obtain ⟨⟨_, first⟩, step, rest⟩ := row
    obtain ⟨_, then_⟩ := ih _ rest
    obtain ⟨_, last⟩ := path_trans (.entry step.2 (.nil _)) then_
    exact path_trans first last

/-- What a vote does to the records that are proposals. -/
theorem vote_proposals (d : Vote) (ok : d.ok) :
    at_ d.pid d.c d.proposal.key = .proposal d.proposal.before ∧
    at_ d.pid d.committed d.proposal.key = .proposal d.proposal.after ∧
    ∀ k q, k ≠ d.proposal.key → at_ d.pid d.committed k = .proposal q → at_ d.pid d.c k = .proposal q := by
  have allowed := Proofs.Vote.vote_onlyIf d ok
  obtain ⟨after, only, escrowAfter, escrowOnly, -, -, -, -, paid, others, -⟩ := Proofs.Vote.vote_effect d ok
  have is := Is.of_record allowed.proposal.2
  have escrowIs := Is.of_record allowed.escrow.2
  have now := written_is ok only (tag := GOV_PROP_MAGIC) is.1 is.2.1
    ((congrArg GovProposal.magic after).trans is.2.2)
  have escrowNow := written_is ok escrowOnly (tag := GOV_ESCROW_MAGIC) escrowIs.1 escrowIs.2.1
    ((congrArg VoteEscrow.magic escrowAfter).trans escrowIs.2.2)
  refine ⟨look_proposal is, ?_, fun k q other seen => ?_⟩
  · refine (look_proposal now.1).trans ?_
    rw [now.2]
    rfl
  by_cases isR : k = d.record.key
  · subst isR
    exact nomatch seen.symm.trans (vote_record d ok)
  by_cases isE : k = d.escrow.key
  · subst isE
    exact nomatch seen.symm.trans (look_escrow escrowNow.1)
  by_cases isV : k = d.voter.key
  · subst isV
    have same : look d.pid d.voter.committed = look d.pid d.voter.old :=
      look_congr ((congrArg ChainAcct.owner paid.2).trans rfl) ((congrArg ChainAcct.data paid.2).trans rfl)
    exact same.symm.trans seen
  have rest : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other, isE, isR, isV⟩)
  exact (congrArg (look d.pid) rest).symm.trans seen

/-- No proposal that was there before has other yes votes. -/
def SameVotes (pid : Pubkey) (a b : Chain) : Prop :=
  ∀ k p q, at_ pid a k = .proposal p → at_ pid b k = .proposal q → q.yesVotes = p.yesVotes

theorem sameVotes_of {pid : Pubkey} {a b : Chain} (keys : List Pubkey)
    (others : ∀ k, k ∉ keys → b.acctOrEmpty k = a.acctOrEmpty k)
    (listed : ∀ k ∈ keys, ∀ p q, at_ pid a k = .proposal p → at_ pid b k = .proposal q → q.yesVotes = p.yesVotes) :
    SameVotes pid a b := by
  intro k p q was seen
  by_cases here : k ∈ keys
  · exact listed k here p q was seen
  · have same : at_ pid b k = at_ pid a k := congrArg (look pid) (others k here)
    rw [same, was] at seen
    rw [Rec.proposal.inj seen]

theorem sameVotes_closes {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok) {R S : Type} {i j : Fin n}
    {readR : ByteArray → R} {readS : ByteArray → S} (closed : ClosedTo (d.account i readR) (d.account j readS))
    (others : d.OnlyChanges [d.key i, d.key j]) (full : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) :
    SameVotes d.pid d.c d.committed := by
  refine sameVotes_of [d.key i, d.key j] others fun k here p q was seen => ?_
  have gone : at_ d.pid d.committed (d.key i) = .none := look_empty closed.1.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · exact nomatch seen.symm.trans gone
  · have same : at_ d.pid d.committed (d.key j) = at_ d.pid d.c (d.key j) := (received ok closed full).1.look
    rw [same, was] at seen
    rw [Rec.proposal.inj seen]

theorem sameVotes_openRealm (d : OpenRealm) (ok : d.ok) : SameVotes d.pid d.c d.committed := by
  have allowed := (Proofs.OpenRealm.whoCan d).mp ok
  obtain ⟨-, -, others, -⟩ := Proofs.OpenRealm.effect d ok
  refine sameVotes_of [d.realm.key] others fun k here p q was _ => ?_
  obtain rfl := List.mem_singleton.mp here
  have free : at_ d.pid d.c d.realm.key = .none := free_of_unused allowed.realm.2.2
  exact nomatch was.symm.trans free

theorem sameVotes_lock (d : LockCoins) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    SameVotes d.pid d.c d.committed := by
  obtain ⟨allowed, sent, after, only, others, -⟩ := Proofs.Lock.lock_effect d ok
  have owned : d.escrow.old.owner = d.pid ∧ d.escrow.old.data.size = VoteEscrow.size.toNat := by
    have := allowed.escrow.2
    split at this
    · exact ⟨this.2.2.1, this.2.2.2.1⟩
    · exact ⟨this.1.2.1, this.1.2.2.1⟩
  have now := written_is ok only (tag := GOV_ESCROW_MAGIC) owned.1 owned.2 (congrArg VoteEscrow.magic after)
  refine sameVotes_of [d.escrow.key, d.coins.key, d.vault.key] others fun k here p q was seen => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | ends
  · exact nomatch seen.symm.trans (look_escrow now.1)
  · exact nomatch seen.symm.trans (token_none notToken sent ends).2

theorem sameVotes_unlock (d : UnlockCoins) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    SameVotes d.pid d.c d.committed := by
  obtain ⟨allowed, sent, -, -, others, -⟩ := Proofs.Lock.unlock_effect d ok
  have is := Is.of_record allowed.escrow.2.1
  refine sameVotes_of [d.escrow.key, d.coins.key, d.vault.key] others fun k here p q was seen => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | isC | isV
  · have old : at_ d.pid d.c d.escrow.key = .escrow d.escrow.before := look_escrow is
    exact nomatch was.symm.trans old
  · exact nomatch seen.symm.trans (token_none notToken sent (.inr isC)).2
  · exact nomatch seen.symm.trans (token_none notToken sent (.inl isV)).2

theorem sameVotes_propose (d : Propose) (ok : d.ok) : SameVotes d.pid d.c d.committed := by
  have allowed := (Proofs.Propose.whoCan d).mp ok
  obtain ⟨-, -, -, -, others, -⟩ := Proofs.Propose.effect d ok
  have isRealm := Is.of_record allowed.realm.2
  refine sameVotes_of [d.realm.key, d.proposal.key] others fun k here p q was _ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · have old : at_ d.pid d.c d.realm.key = .realm d.realm.before := look_realm isRealm
    exact nomatch was.symm.trans old
  · have free : at_ d.pid d.c d.proposal.key = .none := free_of_unused allowed.proposal.2.2
    exact nomatch was.symm.trans free

/-- A proposal of which only the data changes, and not its votes. -/
theorem votes_written {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok) {i : Fin n}
    (only : (d.account i GovProposal.readBytes).OnlyDataChanges)
    (is : Is d.pid GovProposal.size GOV_PROP_MAGIC (d.c.acctOrEmpty (d.key i)))
    (magic : (d.account i GovProposal.readBytes).after.magic = (d.account i GovProposal.readBytes).before.magic)
    (votes : (d.account i GovProposal.readBytes).after.yesVotes =
      (d.account i GovProposal.readBytes).before.yesVotes)
    {p q : GovProposal} (was : at_ d.pid d.c (d.key i) = .proposal p)
    (seen : at_ d.pid d.committed (d.key i) = .proposal q) : q.yesVotes = p.yesVotes := by
  have now := written_is ok only (tag := GOV_PROP_MAGIC) is.1 is.2.1 (magic.trans is.2.2)
  have old : at_ d.pid d.c (d.key i) = .proposal (d.account i GovProposal.readBytes).before := look_proposal is
  have new : at_ d.pid d.committed (d.key i) = .proposal (d.account i GovProposal.readBytes).after := by
    refine (look_proposal now.1).trans ?_
    rw [now.2]
    rfl
  rw [Rec.proposal.inj (seen.symm.trans new), Rec.proposal.inj (was.symm.trans old)]
  exact votes

theorem sameVotes_finalize (d : Finalize) (ok : d.ok) : SameVotes d.pid d.c d.committed := by
  have allowed := (Proofs.Decide.finalize_whoCan d).mp ok
  obtain ⟨after, only, others, -⟩ := Proofs.Decide.finalize_effect d ok
  have is := Is.of_record allowed.proposal.2
  refine sameVotes_of [d.proposal.key] others fun k here p q was seen => ?_
  obtain rfl := List.mem_singleton.mp here
  exact votes_written ok only is (by rw [after]) (by rw [after]) was seen

theorem sameVotes_veto (d : Veto) (ok : d.ok) : SameVotes d.pid d.c d.committed := by
  have allowed := (Proofs.Decide.veto_whoCan d).mp ok
  obtain ⟨vetoAfter, after, vetoOnly, only, others, -⟩ := Proofs.Decide.veto_effect d ok
  have vetoIs := Is.of_record allowed.veto.2
  have is := Is.of_record allowed.proposal.2
  refine sameVotes_of [d.veto.key, d.proposal.key] others fun k here p q was seen => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · exact votes_written ok vetoOnly vetoIs (by rw [vetoAfter]) (by rw [vetoAfter]) was seen
  · exact votes_written ok only is (by rw [after]) (by rw [after]) was seen

/-- An instruction of the program is a vote, or it leaves the votes of every proposal as they were. -/
theorem vote_or_same {dep : Deployment} {a b : Chain} {ms : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} (program : dep.entrypoint = dispatch)
    (notToken : dep.progId ≠ splTokenProgId) (live : Live dep.progId a)
    (step : EntryStep dep a (.ours ms signers data calls) b) :
    (∃ d : Vote, Ran d dep a (.ours ms signers data calls) b) ∨ SameVotes dep.progId a b := by
  have go {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ran : Ran d dep a (.ours ms signers data calls) b)
      (holds : d.ok → d.pid ≠ splTokenProgId → Live d.pid d.c → SameVotes d.pid d.c d.committed) :
      SameVotes dep.progId a b := by
    obtain ⟨ok, pid, start, stop, -⟩ := ran
    rw [← pid] at notToken live ⊢
    rw [← start] at live ⊢
    rw [← stop]
    exact holds ok notToken live
  rcases described dep a b ms signers data calls program step with ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ |
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩
  · exact .inr (go ran fun ok _ _ => sameVotes_openRealm d ok)
  · exact .inr (go ran fun ok token _ => sameVotes_lock d ok token)
  · exact .inr (go ran fun ok token _ => sameVotes_unlock d ok token)
  · exact .inr (go ran fun ok _ _ => sameVotes_propose d ok)
  · exact .inl ⟨d, ran⟩
  · exact .inr (go ran fun ok _ _ => sameVotes_finalize d ok)
  · refine .inr (go ran fun ok _ _ => ?_)
    have allowed := (Proofs.Close.escrow_whoCan d).mp ok
    obtain ⟨closed, others, -⟩ := Proofs.Close.escrow_effect d ok
    exact sameVotes_closes ok closed others allowed.escrow.2.1
  · refine .inr (go ran fun ok _ _ => ?_)
    have allowed := (Proofs.Vote.record_whoCan d).mp ok
    obtain ⟨closed, others, -⟩ := Proofs.Vote.record_effect d ok
    exact sameVotes_closes ok closed others allowed.record.2.1
  · refine .inr (go ran fun ok _ _ => ?_)
    have allowed := (Proofs.Close.proposal_whoCan d).mp ok
    obtain ⟨closed, others, -⟩ := Proofs.Close.proposal_effect d ok
    exact sameVotes_closes ok closed others allowed.proposal.2.1
  · exact .inr (go ran fun ok _ _ => sameVotes_veto d ok)

/-- The votes `ds` are all on the proposal `p` at `k`, and add up to its tally. -/
def Adds (k : Pubkey) (p : GovProposal) (ds : List Vote) : Prop :=
  (∀ d ∈ ds, VoteOn d k p) ∧
  (ds.map fun d => d.escrow.before.amount.toNat).sum = p.yesVotes.toNat

/-- Every proposal in `x` has votes in a row since `c₀` that add up to its tally. -/
def Tallied (dep : Deployment) (c₀ x : Chain) : Prop :=
  ∀ k p, at_ dep.progId x k = .proposal p → ∃ ds, InRow dep c₀ ds x ∧ Adds k p ds

theorem Tallied.same {dep : Deployment} {c₀ a b : Chain} (tallied : Tallied dep c₀ a)
    (records : at_ dep.progId b = at_ dep.progId a)
    (more : Leads dep a b) : Tallied dep c₀ b := by
  intro k p seen
  rw [records] at seen
  obtain ⟨ds, row, adds⟩ := tallied k p seen
  exact ⟨ds, inRow_later dep _ _ _ ds row more, adds⟩

theorem Tallied.ours {dep : Deployment} {c₀ a b : Chain} {ms : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} (tallied : Tallied dep c₀ a) (on : OnChain dep a)
    (reached : Leads dep c₀ a) (step : EntryStep dep a (.ours ms signers data calls) b) : Tallied dep c₀ b := by
  have program : dep.entrypoint = dispatch := on.1.1
  have live := (OnChain.good on).1
  have change := (ours_step program on.2 step live).1
  have more : Leads dep a b := ⟨_, .entry step (.nil _)⟩
  intro k q seen
  -- an old proposal with the same votes keeps its list
  have keep {p : GovProposal} (was : at_ dep.progId a k = .proposal p) (realm : q.realm = p.realm)
      (number : q.proposalId = p.proposalId) (votes : q.yesVotes = p.yesVotes) :
      ∃ ds, InRow dep c₀ ds b ∧ Adds k q ds := by
    obtain ⟨ds, row, each, sum⟩ := tallied k p was
    refine ⟨ds, inRow_later dep _ _ _ ds row more, fun d listed => ?_, by rw [votes]; exact sum⟩
    unfold VoteOn
    rw [realm, number]
    exact each d listed
  have new (none : q.yesVotes = 0) : ∃ ds, InRow dep c₀ ds b ∧ Adds k q ds := by
    exact ⟨[], inRow_later dep _ _ _ [] reached more, nofun, by rw [none]; rfl⟩
  rcases vote_or_same program on.2 live step with ⟨d, ran⟩ | same
  · obtain ⟨ok, pid, start, stop, entry⟩ := ran
    obtain ⟨before, after, others⟩ := vote_proposals d ok
    rw [pid, start] at before
    rw [pid, stop] at after
    have effect := (Proofs.Vote.vote_effect d ok).1
    by_cases here : k = d.proposal.key
    · subst here
      obtain rfl := Rec.proposal.inj (seen.symm.trans after)
      obtain ⟨ds, row, each, sum⟩ := tallied _ _ before
      have stepped_ : Stepped dep d := by
        refine ⟨pid, ?_⟩
        rw [start, stop, ← entry]
        exact step
      refine ⟨ds ++ [d], stop ▸ inRow_snoc dep c₀ ds d (start ▸ row) stepped_, fun e listed => ?_, ?_⟩
      · unfold VoteOn
        rw [effect]
        rcases List.mem_append.mp listed with listed | listed
        · exact each e listed
        · obtain rfl := List.mem_singleton.mp listed
          exact ⟨ok, rfl, rfl, rfl⟩
      · rw [vote_adds d ok, ← sum]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          Nat.add_zero]
    · have was := others k q here (by rw [pid, stop]; exact seen)
      rw [pid, start] at was
      exact keep was rfl rfl rfl
  · rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨_, _, -, -, -, -, -, -, none, -⟩
    · exact keep was moved.content.1 moved.content.2.1 (same k p q was seen)
    · exact new none

/-- The proposal of a vote of a history, right after it and right before. -/
theorem vote_at (dep : Deployment) (d : Vote) (on : OnChain dep d.c) (step : Stepped dep d) (ok : d.ok) :
    IsProposal d.committed dep.progId d.proposal.key ∧ proposalAt d.committed d.proposal.key = d.proposal.after ∧
    IsProposal d.c dep.progId d.proposal.key ∧ proposalAt d.c d.proposal.key = d.proposal.before := by
  obtain ⟨before, after, -⟩ := vote_proposals d ok
  rw [step.1] at before after
  obtain ⟨is', now⟩ := of_proposal_at (OnChain.good (after_step on step)).1 after
  obtain ⟨is, was⟩ := of_proposal_at (OnChain.good on).1 before
  exact ⟨is', now.symm, is, was.symm⟩

/-- The votes before a vote, and all after it, are within the tally at the end. -/
theorem tally_le (dep : Deployment) (c : Chain) (k : Pubkey) (is : IsProposal c dep.progId k) (ds : List Vote) :
    ∀ (a : Chain) (d : Vote), OnChain dep a → InRow dep a (d :: ds) c →
    (∀ e ∈ d :: ds, VoteOn e k (proposalAt c k)) →
    d.proposal.before.yesVotes.toNat + ((d :: ds).map fun e => e.escrow.before.amount.toNat).sum ≤
      (proposalAt c k).yesVotes.toNat := by
  induction ds with
  | nil =>
    intro a d on row each
    obtain ⟨⟨_, path⟩, step, rest⟩ := row
    have onC := OnChain.leads on ⟨_, path⟩
    have on' := after_step onC step
    obtain ⟨ok, key, realm, number⟩ := each d List.mem_cons_self
    obtain ⟨isAfter, atAfter, -⟩ := vote_at dep d onC step ok
    rw [key] at isAfter atAfter
    have so := (oneProposalPerNumber dep d.committed c k k on' (inRow_leads dep _ _ [] rest) isAfter is
      (by rw [atAfter, (Proofs.Vote.vote_effect d ok).1]; exact realm)
      (by rw [atAfter, (Proofs.Vote.vote_effect d ok).1]; exact number)).2
    have votes := UInt64.le_iff_toNat_le.mp so.votes
    rw [atAfter, vote_adds d ok] at votes
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using votes
  | cons e es ih =>
    intro a d on row each
    obtain ⟨⟨_, path⟩, step, rest⟩ := row
    have onC := OnChain.leads on ⟨_, path⟩
    have on' := after_step onC step
    have later := ih d.committed e on' rest fun x listed => each x (List.mem_cons_of_mem _ listed)
    obtain ⟨ok, key, realm, number⟩ := each d List.mem_cons_self
    obtain ⟨ok', key', realm', number'⟩ := each e (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨⟨_, path'⟩, step', -⟩ := rest
    have onE := OnChain.leads on' ⟨_, path'⟩
    obtain ⟨isAfter, atAfter, -⟩ := vote_at dep d onC step ok
    obtain ⟨-, -, isBefore, atBefore⟩ := vote_at dep e onE step' ok'
    rw [key] at isAfter atAfter
    rw [key'] at isBefore atBefore
    have so := (oneProposalPerNumber dep d.committed e.c k k on' ⟨_, path'⟩ isAfter isBefore
      (by rw [atAfter, atBefore, (Proofs.Vote.vote_effect d ok).1]; exact realm.trans realm'.symm)
      (by rw [atAfter, atBefore, (Proofs.Vote.vote_effect d ok).1]; exact number.trans number'.symm)).2
    have votes := UInt64.le_iff_toNat_le.mp so.votes
    rw [atAfter, atBefore, vote_adds d ok] at votes
    rw [List.map_cons, List.sum_cons]
    omega

theorem tallied_of {dep : Deployment} {c₀ a b : Chain} {history : List TxEntry}
    (path : HistoryPath (EntryStep dep) a history b) (on : OnChain dep c₀)
    (reached : Leads dep c₀ a) (live : Live dep.progId a)
    (tallied : Tallied dep c₀ a) : Tallied dep c₀ b := by
  have onAt {x : Chain} (so : Leads dep c₀ x) : OnChain dep x :=
    OnChain.leads on so
  have further {x y : Chain} (so : Leads dep c₀ x) (more : Leads dep x y) : Leads dep c₀ y := by
    obtain ⟨_, first⟩ := so
    obtain ⟨_, then_⟩ := more
    exact path_trans first then_
  induction path with
  | nil => exact tallied
  | @entry a b _ e _ step _ ih =>
    have next := further reached ⟨_, .entry step (.nil _)⟩
    refine ih next (OnChain.good (onAt next)).1 ?_
    cases e with
    | ours ms signers data calls => exact tallied.ours (onAt reached) reached step
    | other p =>
      exact tallied.same (other_step on.1.2.1 step live).1 ⟨_, .entry step (.nil _)⟩
  | @reap a _ _ _ ih =>
    have more : Leads dep a (reapZeroLamportAccounts a) := ⟨_, .reap (.nil _)⟩
    have next := further reached more
    exact ih next (OnChain.good (onAt next)).1 (tallied.same (reap_step live).1 more)
  | @time a b _ _ slot accts _ ih =>
    have more : Leads dep a b := ⟨_, .time slot accts (.nil _)⟩
    have next := further reached more
    refine ih next (OnChain.good (onAt next)).1 (tallied.same ?_ more)
    funext k
    exact congrArg (look dep.progId) (by simp only [Chain.acctOrEmpty, accts])

theorem tallyIsTheVotes : TallyIsTheVotes := by
  intro dep c₀ c history k on fresh path is
  dsimp only
  have onC : OnChain dep c := OnChain.leads on ⟨_, path⟩
  constructor
  · intro ds row each
    cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds =>
      exact Nat.le_trans (Nat.le_add_left _ _) (tally_le dep c k is ds c₀ d on row each)
  · have start : Tallied dep c₀ c₀ := fun x p seen =>
      nomatch seen.symm.trans (look_foreign (fresh x))
    exact tallied_of path on ⟨_, .nil _⟩ (OnChain.good on).1 start k _ (proposal_of is)

end Percolator.Governance.Proofs.Tally

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Tally."
