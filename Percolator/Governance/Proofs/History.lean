import LeanSVM.Verify.RecordAddress
import Percolator.Governance.Audit.History
import Percolator.Governance.Proofs.HistoryRecords

/-!
# Proofs of `Governance/Audit/History.lean`

`Good` is what holds of the records in every chain that the program can be in. The sentences about two times follow
with `carry` from a fact about one proposal, one record or one escrow.
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Proofs.History

theorem Continues.refl (a : GovProposal) : Continues a a := ⟨rfl, UInt64.le_refl _, .inl rfl⟩

theorem Continues.moved {a p q : GovProposal} (so : Continues a p) (moved : Moved p q) : Continues a q := by
  obtain ⟨same, votes, passed⟩ := so
  obtain ⟨same', votes', passed'⟩ := moved
  refine ⟨?_, UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp votes) votes'), ?_⟩
  · rw [same', same]
  · have kind : p.actionKind = a.actionKind := by rw [same]
    rcases passed' with keep | ⟨zero, one⟩ | ⟨one, two, notVeto⟩
    · rw [keep]
      exact passed
    · rcases passed with was | ⟨_, was⟩ | ⟨_, was, _⟩
      · exact .inr (.inl ⟨was.symm.trans zero, one⟩)
      · exact absurd (was.symm.trans zero) (by decide)
      · exact absurd (was.symm.trans zero) (by decide)
    · refine .inr (.inr ⟨?_, two, kind ▸ notVeto⟩)
      rcases passed with was | ⟨was, _⟩ | ⟨was, _⟩
      · rw [← was, one]
        decide
      · rw [was]
        decide
      · exact was

theorem Continues.content {a b : GovProposal} (so : Continues a b) :
    b.realm = a.realm ∧ b.proposalId = a.proposalId ∧ b.actionKind = a.actionKind ∧
      b.votingEndSlot = a.votingEndSlot := by
  rw [so.same]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Percolator.Governance.Audit

namespace Percolator.Governance.Proofs.History
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Audit

variable {pid : Pubkey} {signers : List Pubkey} {c c' : Chain} {f : Pubkey → Rec} {s : Nat}

/-! ### What always holds -/

/-- The coins of the escrow at `k`. -/
def coinsAt (f : Pubkey → Rec) (k : Pubkey) : Nat :=
  match f k with
  | .escrow E => E.amount.toNat
  | _ => 0

/-- The escrow `e` voted on the proposal `p` at `k`, and is still locked. -/
def Counted (f : Pubkey → Rec) (k : Pubkey) (p : GovProposal) (e : Pubkey) : Prop :=
  ∃ E v, f e = .escrow E ∧ E.realm = p.realm ∧ p.votingEndSlot ≤ E.unlockSlot ∧
    f v = .vote { proposalId := p.proposalId, proposal := k, voter := E.owner, realm := p.realm }

structure Good (pid : Pubkey) (f : Pubkey → Rec) (s : Nat) : Prop where
  number : ∀ k p, f k = .proposal p → ∃ R, f p.realm = .realm R ∧ p.proposalId.toNat < R.nextProposalId.toNat ∧
    p.votingEndSlot.toNat ≤ s + R.votingPeriodSlots.toNat
  unique : ∀ k k' p q, f k = .proposal p → f k' = .proposal q → p.realm = q.realm → p.proposalId = q.proposalId →
    k = k'
  kind : ∀ k p, f k = .proposal p → IsKind p.actionKind
  address : ∀ k V, f k = .vote V → AtCanonical (voteSeeds V.proposal V.voter) pid k
  coins : ∀ k p, f k = .proposal p → s < p.votingEndSlot.toNat → ∃ escrows : List Pubkey, escrows.Nodup ∧
    (∀ e ∈ escrows, Counted f k p e) ∧ p.yesVotes.toNat ≤ (escrows.map (coinsAt f)).sum

theorem sum_le {f g : Pubkey → Nat} (keys : List Pubkey) (each : ∀ k ∈ keys, f k ≤ g k) :
    (keys.map f).sum ≤ (keys.map g).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each k List.mem_cons_self) (ih fun x listed => each x (List.mem_cons_of_mem _ listed))

theorem Moved.content {p q : GovProposal} (moved : Moved p q) :
    q.realm = p.realm ∧ q.proposalId = p.proposalId ∧ q.actionKind = p.actionKind ∧
      q.votingEndSlot = p.votingEndSlot := by
  rw [moved.same]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An escrow that voted stays counted while the vote is open. -/
theorem Counted.after (change : Change pid signers c c') {k e : Pubkey} {p q : GovProposal}
    (counted : Counted (at_ pid c) k p e) (was : at_ pid c k = .proposal p) (moved : Moved p q)
    (early : c.slot < p.votingEndSlot) :
    Counted (at_ pid c') k q e ∧ coinsAt (at_ pid c) e ≤ coinsAt (at_ pid c') e := by
  obtain ⟨E, v, escrow, realm, locked, vote⟩ := counted
  obtain ⟨F, now, owner, realm', amount, slot⟩ := change.escrowAfter escrow
    (UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp early) (UInt64.le_iff_toNat_le.mp locked)))
  have voteNow := change.voteAfter vote was rfl rfl early
  obtain ⟨sameRealm, sameNumber, -, sameEnd⟩ := moved.content
  refine ⟨⟨F, v, now, by rw [realm', realm, sameRealm], ?_, by rw [voteNow, owner, sameRealm, sameNumber]⟩, ?_⟩
  · rw [sameEnd]
    exact UInt64.le_trans locked slot
  · unfold coinsAt
    rw [escrow, now]
    exact amount

theorem Good.after (good : Good pid (at_ pid c) c.slot.toNat) (change : Change pid signers c c') :
    Good pid (at_ pid c') c.slot.toNat := by
  constructor
  · intro k q seen
    rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨R, S, realm, now, number, next, -, -, -, ends⟩
    · obtain ⟨R, realm, less, ends⟩ := good.number k p was
      obtain ⟨S, now, onward⟩ := change.realm realm
      obtain ⟨sameRealm, sameNumber, -, sameEnd⟩ := moved.content
      have period : S.votingPeriodSlots = R.votingPeriodSlots := by rw [onward.1]
      exact ⟨S, by rw [sameRealm, now], by
        rw [sameNumber]
        exact Nat.lt_of_lt_of_le less onward.2, by
        rw [sameEnd, period]
        exact ends⟩
    · obtain ⟨S', now', onward⟩ := change.realm realm
      obtain rfl := Rec.realm.inj (now.symm.trans now')
      have period : S.votingPeriodSlots = R.votingPeriodSlots := by rw [onward.1]
      refine ⟨S, now, ?_, ?_⟩
      · rw [number]
        omega
      · rw [period]
        exact ends
  · intro k k' q q' seen seen' realms numbers
    refine Classical.byContradiction fun differ => ?_
    -- a proposal that was there has a smaller number than a new one
    have fresh {x y : Pubkey} {a b : GovProposal} (old : at_ pid c x = .proposal a) {R : GovRealm}
        (realm : at_ pid c b.realm = .realm R) (number : b.proposalId = R.nextProposalId) (same : a.realm = b.realm)
        (equal : a.proposalId = b.proposalId) : False := by
      obtain ⟨R', realm', less, -⟩ := good.number x a old
      rw [same, realm] at realm'
      obtain rfl := Rec.realm.inj realm'
      rw [equal, number] at less
      exact Nat.lt_irrefl _ less
    rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨R, S, realm, -, number, -, -, others, -⟩
    · rcases change.proposal seen' with ⟨p', was', moved'⟩ | ⟨R, S, realm, -, number, -, -, others, -⟩
      · obtain ⟨r, n, -⟩ := moved.content
        obtain ⟨r', n', -⟩ := moved'.content
        exact differ (good.unique k k' p p' was was' (r.symm.trans (realms.trans r'))
          (n.symm.trans (numbers.trans n')))
      · exact fresh (y := k') (others k q seen differ) realm number realms numbers
    · exact fresh (y := k) (others k' q' seen' (Ne.symm differ)) realm number realms.symm numbers.symm
  · intro k q seen
    rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨_, _, -, -, -, -, kind, -⟩
    · rw [moved.content.2.2.1]
      exact good.kind k p was
    · exact kind
  · intro k V seen
    rcases change.voteBefore seen with was | address
    · exact good.address k V was
    · exact address
  · intro k q seen early
    rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨_, _, -, -, -, -, -, -, none, -⟩
    · rw [moved.content.2.2.2] at early
      obtain ⟨escrows, distinct, counted, sum⟩ := good.coins k p was early
      have open_ : c.slot < p.votingEndSlot := UInt64.lt_iff_toNat_lt.mpr early
      have kept (e : Pubkey) (listed : e ∈ escrows) := (counted e listed).after change was moved open_
      have more := sum_le escrows fun e listed => (kept e listed).2
      by_cases same : q.yesVotes = p.yesVotes
      · exact ⟨escrows, distinct, fun e listed => (kept e listed).1, by
          rw [same]
          exact Nat.le_trans sum more⟩
      · obtain ⟨e, v, E, escrow, realm, free, address, total, vote, R, there, fits, now⟩ :=
          change.grew was seen same
        obtain ⟨R', there', -, ends⟩ := good.number k p was
        obtain rfl := Rec.realm.inj (there.symm.trans there')
        refine ⟨e :: escrows, List.nodup_cons.mpr ⟨fun listed => ?_, distinct⟩, fun x listed => ?_, ?_⟩
        · obtain ⟨E', v', escrow', -, -, vote'⟩ := counted e listed
          obtain rfl := Rec.escrow.inj (escrow.symm.trans escrow')
          obtain rfl := AtCanonical.unique (good.address v' _ vote') address
          exact nomatch vote'.symm.trans free
        · rcases List.mem_cons.mp listed with rfl | listed
          · obtain ⟨r, n, -, last⟩ := moved.content
            refine ⟨_, v, now, realm.trans r.symm, ?_, by rw [vote, r, n]⟩
            rw [last, ← Vote.later]
            refine UInt64.le_iff_toNat_le.mpr ?_
            rw [LeanSVM.Verify.maxU64_toNat, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
            exact Nat.le_trans ends (Nat.le_max_right _ _)
          · exact (kept x listed).1
        · have mine : coinsAt (at_ pid c') e = E.amount.toNat := by
            unfold coinsAt
            rw [now]
          simp only [List.map_cons, List.sum_cons]
          rw [mine]
          omega
    · exact ⟨[], List.nodup_nil, nofun, by
        rw [none]
        exact Nat.le_refl _⟩

theorem Good.later {t : Nat} (good : Good pid f s) (more : s ≤ t) : Good pid f t :=
  { good with
    coins := fun k p there early => good.coins k p there (Nat.lt_of_le_of_lt more early)
    number := fun k p there => by
      obtain ⟨R, realm, less, ends⟩ := good.number k p there
      exact ⟨R, realm, less, Nat.le_trans ends (Nat.add_le_add_right more _)⟩ }

/-- In every chain that the program can be in, the records are good and have lamports. -/
theorem OnChain.good {dep : Deployment} (on : OnChain dep c) :
    Live dep.progId c ∧ Good dep.progId (at_ dep.progId c) c.slot.toNat := by
  obtain ⟨⟨program, notSystem, c₀, _, fresh, path⟩, notToken⟩ := on
  have none (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (fresh.unowned k)
  have no {k : Pubkey} {r : Rec} (there : at_ dep.progId c₀ k = r) (is : r ≠ .none) : False :=
    is (there.symm.trans (none k))
  exact carry program notSystem notToken (Good dep.progId) (fun _ _ _ change good => good.after change)
    (fun _ _ _ more good => good.later more) path (fun k there => absurd (none k) there)
    ⟨fun _ _ there => (no there nofun).elim, fun _ _ _ _ there => (no there nofun).elim,
      fun _ _ there => (no there nofun).elim, fun _ _ there => (no there nofun).elim,
      fun _ _ there => (no there nofun).elim⟩

/-! ### From records to accounts -/

theorem proposal_of {k : Pubkey} (is : Audit.IsProposal c pid k) : at_ pid c k = .proposal (Audit.proposalAt c k) :=
  look_proposal (Is.of_record is)

theorem of_proposal_at (live : Live pid c) {k : Pubkey} {p : GovProposal} (seen : at_ pid c k = .proposal p) :
    Audit.IsProposal c pid k ∧ p = Audit.proposalAt c k :=
  ⟨⟨live k fun none => (nomatch seen.symm.trans none), (of_proposal seen).1⟩, (of_proposal seen).2⟩

theorem of_escrow_at (live : Live pid c) {k : Pubkey} {E : VoteEscrow} (seen : at_ pid c k = .escrow E) :
    Audit.IsEscrow c pid k ∧ E = Audit.escrowAt c k :=
  ⟨⟨live k fun none => (nomatch seen.symm.trans none), (of_escrow seen).1⟩, (of_escrow seen).2⟩

theorem of_vote_at (live : Live pid c) {k : Pubkey} {V : VoteRecord} (seen : at_ pid c k = .vote V) :
    Audit.IsVote c pid k ∧ V = Audit.voteAt c k :=
  ⟨⟨live k fun none => (nomatch seen.symm.trans none), (of_vote seen).1⟩, (of_vote seen).2⟩

theorem path_trans {R : Chain → TxEntry → Chain → Prop} {a b d : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (then_ : HistoryPath R b fs d) : ∃ all, HistoryPath R a all d := by
  induction first with
  | nil => exact ⟨_, then_⟩
  | entry step _ ih =>
    obtain ⟨_, rest⟩ := ih then_
    exact ⟨_, .entry step rest⟩
  | reap _ ih =>
    obtain ⟨_, rest⟩ := ih then_
    exact ⟨_, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨_, rest⟩ := ih then_
    exact ⟨_, .time slot accts rest⟩

theorem OnChain.leads {dep : Deployment} (on : OnChain dep c) (leads : Leads dep c c') : OnChain dep c' := by
  obtain ⟨⟨program, notSystem, c₀, _, fresh, path⟩, notToken⟩ := on
  obtain ⟨_, more⟩ := leads
  obtain ⟨_, all⟩ := path_trans path more
  exact ⟨⟨program, notSystem, c₀, _, fresh, all⟩, notToken⟩

/-- A fact about the records that every instruction keeps in a good chain, and that time does not end. -/
theorem OnChain.keeps {dep : Deployment} (on : OnChain dep c) (leads : Leads dep c c')
    (Inv : (Pubkey → Rec) → Nat → Prop)
    (ours : ∀ a b signers, Good dep.progId (at_ dep.progId a) a.slot.toNat → Change dep.progId signers a b →
      Inv (at_ dep.progId a) a.slot.toNat → Inv (at_ dep.progId b) a.slot.toNat)
    (later : ∀ f s t, s ≤ t → Inv f s → Inv f t) (start : Inv (at_ dep.progId c) c.slot.toNat) :
    Inv (at_ dep.progId c') c'.slot.toNat := by
  obtain ⟨live, good⟩ := OnChain.good on
  obtain ⟨⟨program, notSystem, -⟩, notToken⟩ := on
  obtain ⟨_, path⟩ := leads
  exact (carry program notSystem notToken (fun f s => Good dep.progId f s ∧ Inv f s)
    (fun a b signers change both => ⟨both.1.after change, ours a b signers both.1 change both.2⟩)
    (fun f s t more both => ⟨both.1.later more, later f s t more both.2⟩) path live ⟨good, start⟩).2.2

/-- What an instruction of a history did to the records. -/
theorem stepped {dep : Deployment} {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (on : OnChain dep d.c)
    (step : Stepped dep d) : Change dep.progId d.sg d.c d.committed :=
  (ours_step on.1.1 on.2 step.2 (OnChain.good on).1).1

theorem after_step {dep : Deployment} {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (on : OnChain dep d.c)
    (step : Stepped dep d) : OnChain dep d.committed :=
  OnChain.leads on ⟨_, .entry step.2 (.nil _)⟩

/-! ### The sentences about proposals -/

theorem kindsAreKnown : KindsAreKnown := fun _ _ k on is =>
  (OnChain.good on).2.kind k _ (proposal_of is)

/-- Every proposal with the realm and number of `a` is `a`, at `k`, and no new one gets that number. -/
def OnlyOne (k : Pubkey) (a : GovProposal) (f : Pubkey → Rec) (_ : Nat) : Prop :=
  (∃ R, f a.realm = .realm R ∧ a.proposalId.toNat < R.nextProposalId.toNat) ∧
  ∀ k' q, f k' = .proposal q → q.realm = a.realm → q.proposalId = a.proposalId → k' = k ∧ Continues a q

theorem OnlyOne.after {k : Pubkey} {a : GovProposal} {t : Nat} (one : OnlyOne k a (at_ pid c) t)
    (change : Change pid signers c c') : OnlyOne k a (at_ pid c') t := by
  obtain ⟨⟨R, realm, less⟩, only⟩ := one
  obtain ⟨S, now, onward⟩ := change.realm realm
  refine ⟨⟨S, now, Nat.lt_of_lt_of_le less onward.2⟩, fun k' q seen r n => ?_⟩
  rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨R', _, realm', -, number, -⟩
  · obtain ⟨r', n', -⟩ := moved.content
    obtain ⟨here, so⟩ := only k' p was (r'.symm.trans r) (n'.symm.trans n)
    exact ⟨here, so.moved moved⟩
  · rw [r, realm] at realm'
    obtain rfl := Rec.realm.inj realm'
    rw [← n, number] at less
    exact absurd less (Nat.lt_irrefl _)

theorem onlyOne {dep : Deployment} (on : OnChain dep c) (leads : Leads dep c c') {k : Pubkey} {a : GovProposal}
    (there : at_ dep.progId c k = .proposal a) : OnlyOne k a (at_ dep.progId c') c'.slot.toNat := by
  have good := (OnChain.good on).2
  refine OnChain.keeps on leads (OnlyOne k a) (fun _ _ _ _ change one => one.after change) (fun _ _ _ _ one => one)
    ⟨by
      obtain ⟨R, realm, less, -⟩ := good.number k a there
      exact ⟨R, realm, less⟩, fun k' q seen r n => ?_⟩
  obtain rfl := good.unique k' k q a seen there r n
  obtain rfl := Rec.proposal.inj (seen.symm.trans there)
  exact ⟨rfl, .refl _⟩

theorem oneProposalPerNumber : OneProposalPerNumber := by
  intro dep c c' k k' on leads is is' realms numbers
  obtain ⟨-, only⟩ := onlyOne on leads (proposal_of is)
  obtain ⟨rfl, so⟩ := only k' _ (proposal_of is') realms.symm numbers.symm
  exact ⟨rfl, so⟩

theorem whatPassedStays : WhatPassedStays := by
  intro dep c c' k on leads is passed notVeto
  have after := OnChain.keeps on leads
    (fun f _ => ∃ q, f k = .proposal q ∧ Continues (Audit.proposalAt c k) q)
    (fun a b _ _ change ⟨p, was, so⟩ => by
      rcases change.proposalAfter was with ⟨q, now, moved⟩ | ⟨failed, -⟩
      · exact ⟨q, now, so.moved moved⟩
      · refine absurd failed (not_or.mpr ⟨fun zero => ?_, fun veto => notVeto (so.content.2.2.1.symm.trans veto)⟩)
        rcases so.passed with same | ⟨_, one⟩ | ⟨_, two, _⟩
        · exact passed (same.symm.trans zero)
        · exact absurd (one.symm.trans zero) (by decide)
        · exact absurd (two.symm.trans zero) (by decide))
    (fun _ _ _ _ held => held) ⟨_, proposal_of is, .refl _⟩
  obtain ⟨q, now, so⟩ := after
  obtain ⟨there, rfl⟩ := of_proposal_at (OnChain.good (OnChain.leads on leads)).1 now
  exact ⟨there, so⟩

theorem aVetoHitsItsTarget : AVetoHitsItsTarget := by
  intro dep c k d on leads step ok is realm number
  have allowed := (Decide.veto_whoCan d).mp ok
  have target : Audit.IsProposal d.c dep.progId d.proposal.key := step.1 ▸ allowed.proposal.2
  obtain ⟨same, so⟩ := oneProposalPerNumber dep c d.c k d.proposal.key on leads is target
    (realm.trans (allowed.realm.2.1.trans allowed.realm.2.2.symm)) (number.trans allowed.names.2)
  exact ⟨same.symm, so⟩

/-! ### The sentences about votes -/

theorem votesAtTheirAddress : VotesAtTheirAddress := fun _ _ k on is =>
  (OnChain.good on).2.address k _ (look_vote (Is.of_record is))

theorem everyCoinCountsOnce : EveryCoinCountsOnce := by
  intro dep c k on is p early
  obtain ⟨live, good⟩ := OnChain.good on
  obtain ⟨escrows, distinct, counted, sum⟩ := good.coins k p (proposal_of is) (UInt64.lt_iff_toNat_lt.mp early)
  refine ⟨escrows, distinct, fun e listed => ?_, Nat.le_trans sum (sum_le escrows fun e listed => ?_)⟩
  · obtain ⟨E, v, escrow, realm, locked, vote⟩ := counted e listed
    obtain ⟨there, rfl⟩ := of_escrow_at live escrow
    obtain ⟨voteThere, same⟩ := of_vote_at live vote
    exact ⟨there, realm, locked, v, voteThere, same.symm⟩
  · obtain ⟨E, _, escrow, -⟩ := counted e listed
    obtain ⟨-, rfl⟩ := of_escrow_at live escrow
    unfold coinsAt
    rw [escrow]
    exact Nat.le_refl _

theorem votedCoinsStay : VotedCoinsStay := by
  intro dep d c on step ok leads lockedUntil
  obtain ⟨-, -, after, only, -⟩ := Vote.vote_effect d ok
  have allowed := Vote.vote_onlyIf d ok
  have until_ : lockedUntil.toNat = d.c.slot.toNat + d.realm.before.votingPeriodSlots.toNat := by
    change (d.c.slot + d.realm.before.votingPeriodSlots).toNat = _
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt allowed.lockFits]
  have ends : d.proposal.before.votingEndSlot ≤ lockedUntil := by
    have there : at_ dep.progId d.c d.proposal.key = .proposal d.proposal.before := by
      rw [← step.1]
      exact look_proposal (Is.of_record allowed.proposal.2)
    have realm : at_ dep.progId d.c d.proposal.before.realm = .realm d.realm.before := by
      rw [← step.1, allowed.realm.2]
      exact look_realm (Is.of_record allowed.realm.1)
    obtain ⟨R, seen, -, less⟩ := (OnChain.good on).2.number _ _ there
    obtain rfl := Rec.realm.inj (realm.symm.trans seen)
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [until_]
    exact less
  refine ⟨ends, ?_⟩
  intro early voted now
  have is := Is.of_record allowed.escrow.2
  have nowIs := written_is ok only (tag := GOV_ESCROW_MAGIC) is.1 is.2.1
    ((congrArg VoteEscrow.magic after).trans is.2.2)
  have start : at_ dep.progId d.committed d.escrow.key = .escrow d.escrow.after := by
    rw [← step.1]
    refine (look_escrow nowIs.1).trans ?_
    rw [nowIs.2]
    rfl
  have held := OnChain.keeps (after_step on step) leads
    (fun f s => s < lockedUntil.toNat → ∃ E, f d.escrow.key = .escrow E ∧
      E.owner = voted.owner ∧ E.realm = voted.realm ∧ voted.amount.toNat ≤ E.amount.toNat ∧
      lockedUntil ≤ E.unlockSlot)
    (fun a b _ _ change held open_ => by
      obtain ⟨E, was, owner, realm, amount, locked⟩ := held open_
      obtain ⟨F, now, owner', realm', amount', locked'⟩ := change.escrowAfter was
        (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le open_ (UInt64.le_iff_toNat_le.mp locked)))
      exact ⟨F, now, owner'.trans owner, realm'.trans realm, Nat.le_trans amount amount',
        UInt64.le_trans locked locked'⟩)
    (fun _ _ _ more held open_ => held (Nat.lt_of_le_of_lt more open_))
    (fun _ => ⟨_, start, by rw [after], by rw [after], by
      rw [after]
      exact Nat.le_refl _, by
      rw [after, ← Vote.later]
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [LeanSVM.Verify.maxU64_toNat]
      exact Nat.le_max_right _ _⟩) (UInt64.lt_iff_toNat_lt.mp early)
  obtain ⟨E, seen, owner, realm, amount, locked⟩ := held
  obtain ⟨there, rfl⟩ := of_escrow_at (OnChain.good (OnChain.leads (after_step on step) leads)).1 seen
  exact ⟨there, owner, realm, UInt64.le_iff_toNat_le.mpr amount, locked⟩

theorem noDoubleVote : NoDoubleVote := by
  intro dep d₁ d₂ notToken ⟨reached, step₁, step₂, leads⟩ ok₁ ok₂ voter proposal realm number
  have on : OnChain dep d₁.c := ⟨reached, notToken⟩
  have on' := after_step on step₁
  have allowed₁ := Vote.vote_onlyIf d₁ ok₁
  have allowed₂ := Vote.vote_onlyIf d₂ ok₂
  let V : VoteRecord :=
    { proposalId := d₁.proposal.before.proposalId, proposal := d₁.proposal.key, voter := d₁.voter.key,
      realm := d₁.proposal.before.realm }
  have start : at_ dep.progId d₁.committed d₁.record.key = .vote V := by
    rw [← step₁.1]
    exact vote_record d₁ ok₁
  have first : at_ dep.progId d₁.c d₁.proposal.key = .proposal d₁.proposal.before := by
    rw [← step₁.1]
    exact look_proposal (Is.of_record allowed₁.proposal.2)
  obtain ⟨R, realmThere, less, -⟩ := (OnChain.good on).2.number _ _ first
  obtain ⟨S, realmNow, onward⟩ := (stepped on step₁).realm realmThere
  have held := OnChain.keeps on' leads
    (fun f s => (∃ R, f V.realm = .realm R ∧ V.proposalId.toNat < R.nextProposalId.toNat) ∧
      ∀ p, f V.proposal = .proposal p → p.realm = V.realm → p.proposalId = V.proposalId →
        s < p.votingEndSlot.toNat → f d₁.record.key = .vote V)
    (fun a b _ _ change ⟨⟨R, realmWas, less⟩, held⟩ => by
      obtain ⟨S, realmNow, onward⟩ := change.realm realmWas
      refine ⟨⟨S, realmNow, Nat.lt_of_lt_of_le less onward.2⟩, fun q seen r n open_ => ?_⟩
      rcases change.proposal seen with ⟨p, was, moved⟩ | ⟨R', _, realm', -, number', -⟩
      · obtain ⟨r', n', -, last⟩ := moved.content
        rw [last] at open_
        exact change.voteAfter (held p was (r'.symm.trans r) (n'.symm.trans n) open_) was (r'.symm.trans r)
          (n'.symm.trans n) (UInt64.lt_iff_toNat_lt.mpr open_)
      · rw [r, realmWas] at realm'
        obtain rfl := Rec.realm.inj realm'
        rw [← n, number'] at less
        exact absurd less (Nat.lt_irrefl _))
    (fun _ _ _ more ⟨there, held⟩ => ⟨there, fun p seen r n open_ => held p seen r n (Nat.lt_of_le_of_lt more open_)⟩)
    ⟨⟨S, realmNow, Nat.lt_of_lt_of_le less onward.2⟩, fun _ _ _ _ _ => start⟩
  have second : at_ dep.progId d₂.c V.proposal = .proposal d₂.proposal.before := by
    change at_ dep.progId d₂.c d₁.proposal.key = _
    rw [← step₂.1, proposal]
    exact look_proposal (Is.of_record allowed₂.proposal.2)
  have there := held.2 _ second realm.symm number.symm (UInt64.lt_iff_toNat_lt.mp allowed₂.isOpen)
  have address₁ := allowed₁.record.1
  have address₂ := allowed₂.record.1
  rw [step₁.1] at address₁
  rw [step₂.1, ← proposal, ← voter] at address₂
  have same : d₁.record.key = d₂.record.key := AtCanonical.unique address₁ address₂
  rw [same] at there
  exact nomatch there.symm.trans (look_empty allowed₂.record.2.2)

end Percolator.Governance.Proofs.History
