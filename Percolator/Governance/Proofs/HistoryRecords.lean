import Percolator.Governance.Proofs.HistoryStep

/-!
# What every instruction keeps of the records

Read off from the cases of `Change`: where the records after an instruction come from, and what becomes of those that
were there.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.History
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Audit

variable {pid : Pubkey} {signers : List Pubkey} {c c' : Chain}

theorem put_eq {f : Pubkey → Rec} {k x : Pubkey} {r s : Rec} (seen : put f k r x = s) :
    (x = k ∧ r = s) ∨ (x ≠ k ∧ f x = s) := by
  by_cases here : x = k
  · subst here
    exact .inl ⟨rfl, (put_same f x r).symm.trans seen⟩
  · exact .inr ⟨here, (put_other f r here).symm.trans seen⟩

/-- What can become of a proposal while it is there. -/
structure Moved (p q : GovProposal) : Prop where
  same : q = { p with passed := q.passed, yesVotes := q.yesVotes }
  votes : p.yesVotes.toNat ≤ q.yesVotes.toNat
  forward : q.passed = p.passed ∨ (p.passed = 0 ∧ q.passed = 1) ∨
    (p.passed = 1 ∧ q.passed = 2 ∧ p.actionKind ≠ VETO)

theorem Moved.refl (p : GovProposal) : Moved p p := ⟨rfl, Nat.le_refl _, .inl rfl⟩

/-- A realm, later: only the next number grows. -/
def Onward (R S : GovRealm) : Prop :=
  S = { R with nextProposalId := S.nextProposalId } ∧ R.nextProposalId.toNat ≤ S.nextProposalId.toNat

theorem Onward.refl (R : GovRealm) : Onward R R := ⟨rfl, Nat.le_refl _⟩

/-- No instruction closes a realm. -/
theorem Change.realm (change : Change pid signers c c') {k : Pubkey} {R : GovRealm}
    (was : at_ pid c k = .realm R) : ∃ S, at_ pid c' k = .realm S ∧ Onward R S := by
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (other : k ≠ x) :
      ∃ S, at_ pid c' k = .realm S ∧ Onward R S :=
    ⟨R, by rw [now, put_other _ _ other, was], .refl R⟩
  have no {x : Pubkey} {s : Rec} (is : at_ pid c x = s) (differs : s ≠ .realm R) : k ≠ x := fun same =>
    differs (is.symm.trans (same ▸ was))
  cases change with
  | openRealm free _ now => exact stays now (no free nofun)
  | lock _ _ old _ _ _ now =>
    rcases old with ⟨old, -⟩ | ⟨_, old, -⟩
    · exact stays now (no old nofun)
    · exact stays now (no old nofun)
  | unlock _ old _ _ _ _ now => exact stays now (no old nofun)
  | @propose r x S p realm free fits _ _ _ _ _ now =>
    by_cases here : k = r
    · subst here
      obtain rfl := Rec.realm.inj (was.symm.trans realm)
      refine ⟨_, by rw [now, put_same], rfl, ?_⟩
      change R.nextProposalId.toNat ≤ (R.nextProposalId + 1).toNat
      rw [MathAuto.toNat_add_eq (by exact fits)]
      exact Nat.le_add_right _ _
    · exact ⟨R, by rw [now, put_other _ _ here, put_other _ _ (no free nofun), was], .refl R⟩
  | vote proposal _ escrow _ _ _ free _ now =>
    exact ⟨R, by rw [now, put_other _ _ (no free nofun), put_other _ _ (no escrow nofun),
      put_other _ _ (no proposal nofun), was], .refl R⟩
  | decide proposal _ now => exact stays now (no proposal nofun)
  | veto byVeto _ _ proposal _ _ now =>
    exact ⟨R, by rw [now, put_other _ _ (no proposal nofun), put_other _ _ (no byVeto nofun), was], .refl R⟩
  | closeEscrow old _ _ _ now => exact stays now (no old nofun)
  | closeVote old _ now => exact stays now (no old nofun)
  | closeProposal old _ _ now => exact stays now (no old nofun)

/-- Where a proposal comes from: it was there, or it is the next one of its realm. -/
theorem Change.proposal (change : Change pid signers c c') {k : Pubkey} {q : GovProposal}
    (seen : at_ pid c' k = .proposal q) :
    (∃ p, at_ pid c k = .proposal p ∧ Moved p q) ∨
      ∃ R S, at_ pid c q.realm = .realm R ∧ at_ pid c' q.realm = .realm S ∧ q.proposalId = R.nextProposalId ∧
        S.nextProposalId.toNat = R.nextProposalId.toNat + 1 ∧ IsKind q.actionKind ∧
        (∀ x p, at_ pid c' x = .proposal p → x ≠ k → at_ pid c x = .proposal p) ∧ q.yesVotes = 0 ∧
        q.votingEndSlot.toNat ≤ c.slot.toNat + R.votingPeriodSlots.toNat := by
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (differs : s ≠ .proposal q) :
      ∃ p, at_ pid c k = .proposal p ∧ Moved p q := by
    rw [now] at seen
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, was⟩
    · exact absurd is differs
    · exact ⟨q, was, .refl q⟩
  cases change with
  | openRealm _ _ now => exact .inl (stays now nofun)
  | lock _ _ _ _ _ _ now => exact .inl (stays now nofun)
  | unlock _ _ _ _ _ _ now => exact .inl (stays now nofun)
  | @propose r x R p realm free fits kind inRealm number undecided noVotes now _ ends =>
    have seen' := seen
    rw [now] at seen
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, was⟩
    · cases is
    rcases put_eq was with ⟨rfl, is⟩ | ⟨-, was⟩
    · obtain rfl := Rec.proposal.inj is
      refine .inr ⟨R, _, inRealm ▸ realm, by rw [now, inRealm, put_same], number,
        MathAuto.toNat_add_eq (a := R.nextProposalId) (b := 1) fits, kind, fun y p' there other => ?_, noVotes, ends⟩
      rw [now] at there
      rcases put_eq there with ⟨-, is⟩ | ⟨-, was⟩
      · cases is
      · exact (put_eq was).resolve_left (fun here => other here.1) |>.2
    · exact .inl ⟨q, was, .refl q⟩
  | @vote x e v p E _ proposal _ _ _ _ sum _ _ now =>
    rw [now] at seen
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    rcases put_eq seen with ⟨rfl, is⟩ | ⟨-, seen⟩
    · obtain rfl := Rec.proposal.inj is
      refine .inl ⟨p, proposal, rfl, ?_, .inl rfl⟩
      change p.yesVotes.toNat ≤ (p.yesVotes + E.amount).toNat
      rw [MathAuto.toNat_add_eq sum]
      exact Nat.le_add_right _ _
    · exact .inl ⟨q, seen, .refl q⟩
  | @decide x p proposal undecided now =>
    rw [now] at seen
    rcases put_eq seen with ⟨rfl, is⟩ | ⟨-, seen⟩
    · obtain rfl := Rec.proposal.inj is
      exact .inl ⟨p, proposal, rfl, Nat.le_refl _, .inr (.inl ⟨undecided, rfl⟩)⟩
    · exact .inl ⟨q, seen, .refl q⟩
  | @veto j x v p byVeto _ open_ proposal passed notVeto now =>
    rw [now] at seen
    rcases put_eq seen with ⟨rfl, is⟩ | ⟨-, seen⟩
    · obtain rfl := Rec.proposal.inj is
      exact .inl ⟨p, proposal, rfl, Nat.le_refl _, .inr (.inr ⟨passed, rfl, notVeto⟩)⟩
    rcases put_eq seen with ⟨rfl, is⟩ | ⟨-, seen⟩
    · obtain rfl := Rec.proposal.inj is
      exact .inl ⟨v, byVeto, rfl, Nat.le_refl _, .inr (.inl ⟨open_, rfl⟩)⟩
    · exact .inl ⟨q, seen, .refl q⟩
  | closeEscrow _ _ _ _ now => exact .inl (stays now nofun)
  | closeVote _ _ now => exact .inl (stays now nofun)
  | closeProposal _ _ _ now => exact .inl (stays now nofun)

/-- What becomes of a proposal: it stays, or it is closed after its vote, if it did not pass or is a veto. -/
theorem Change.proposalAfter (change : Change pid signers c c') {k : Pubkey} {p : GovProposal}
    (was : at_ pid c k = .proposal p) : (∃ q, at_ pid c' k = .proposal q ∧ Moved p q) ∨
      ((p.passed = 0 ∨ p.actionKind = VETO) ∧ p.votingEndSlot ≤ c.slot) := by
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (other : k ≠ x) :
      ∃ q, at_ pid c' k = .proposal q ∧ Moved p q :=
    ⟨p, by rw [now, put_other _ _ other, was], .refl p⟩
  have no {x : Pubkey} {s : Rec} (is : at_ pid c x = s) (differs : s ≠ .proposal p) : k ≠ x := fun same =>
    differs (is.symm.trans (same ▸ was))
  cases change with
  | openRealm free _ now => exact .inl (stays now (no free nofun))
  | lock _ _ old _ _ _ now =>
    rcases old with ⟨old, -⟩ | ⟨_, old, -⟩
    · exact .inl (stays now (no old nofun))
    · exact .inl (stays now (no old nofun))
  | unlock _ old _ _ _ _ now => exact .inl (stays now (no old nofun))
  | propose realm free _ _ _ _ _ _ now =>
    exact .inl ⟨p, by rw [now, put_other _ _ (no realm nofun), put_other _ _ (no free nofun), was], .refl p⟩
  | @vote x e v o E _ proposal _ escrow _ _ sum free _ now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans proposal)
      refine .inl ⟨_, (congrFun now k).trans ((put_other _ _ (no free nofun)).trans
        ((put_other _ _ (no escrow nofun)).trans (put_same _ _ _))), rfl, ?_, .inl rfl⟩
      change p.yesVotes.toNat ≤ (p.yesVotes + E.amount).toNat
      rw [MathAuto.toNat_add_eq sum]
      exact Nat.le_add_right _ _
    · exact .inl ⟨p, by rw [now, put_other _ _ (no free nofun), put_other _ _ (no escrow nofun), put_other _ _ here,
        was], .refl p⟩
  | @decide x o proposal undecided now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans proposal)
      exact .inl ⟨_, (congrFun now k).trans (put_same _ _ _), rfl, Nat.le_refl _, .inr (.inl ⟨undecided, rfl⟩)⟩
    · exact .inl (stays now here)
  | @veto j x v o byVeto isVeto open_ proposal passed notVeto now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans proposal)
      exact .inl ⟨_, (congrFun now k).trans (put_same _ _ _), rfl, Nat.le_refl _, .inr (.inr ⟨passed, rfl, notVeto⟩)⟩
    by_cases veto : k = j
    · subst veto
      obtain rfl := Rec.proposal.inj (was.symm.trans byVeto)
      exact .inl ⟨_, (congrFun now k).trans ((put_other _ _ here).trans (put_same _ _ _)), rfl, Nat.le_refl _,
        .inr (.inl ⟨open_, rfl⟩)⟩
    · exact .inl ⟨p, by rw [now, put_other _ _ here, put_other _ _ veto, was], .refl p⟩
  | closeEscrow old _ _ _ now => exact .inl (stays now (no old nofun))
  | closeVote old _ now => exact .inl (stays now (no old nofun))
  | @closeProposal x o old failed over now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans old)
      exact .inr ⟨failed, over⟩
    · exact .inl (stays now here)

/-- A vote record that is there afterwards was there, or it is new and at the address of its own fields. -/
theorem Change.voteBefore (change : Change pid signers c c') {k : Pubkey} {V : VoteRecord}
    (seen : at_ pid c' k = .vote V) :
    at_ pid c k = .vote V ∨ AtCanonical (voteSeeds V.proposal V.voter) pid k := by
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (differs : s ≠ .vote V) :
      at_ pid c k = .vote V := by
    rw [now] at seen
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, was⟩
    · exact absurd is differs
    · exact was
  cases change with
  | openRealm _ _ now => exact .inl (stays now nofun)
  | lock _ _ _ _ _ _ now => exact .inl (stays now nofun)
  | unlock _ _ _ _ _ _ now => exact .inl (stays now nofun)
  | propose _ _ _ _ _ _ _ _ now =>
    rw [now] at seen
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    · exact .inl seen
  | vote _ _ _ _ _ _ _ address now =>
    rw [now] at seen
    rcases put_eq seen with ⟨rfl, is⟩ | ⟨-, seen⟩
    · obtain rfl := Rec.vote.inj is
      exact .inr address
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    · exact .inl seen
  | decide _ _ now => exact .inl (stays now nofun)
  | veto _ _ _ _ _ _ now =>
    rw [now] at seen
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    rcases put_eq seen with ⟨-, is⟩ | ⟨-, seen⟩
    · cases is
    · exact .inl seen
  | closeEscrow _ _ _ _ now => exact .inl (stays now nofun)
  | closeVote _ _ now => exact .inl (stays now nofun)
  | closeProposal _ _ _ now => exact .inl (stays now nofun)

/-- A vote record stays while one can still vote on its proposal. -/
theorem Change.voteAfter (change : Change pid signers c c') {k : Pubkey} {V : VoteRecord} {p : GovProposal}
    (was : at_ pid c k = .vote V) (proposal : at_ pid c V.proposal = .proposal p) (realm : p.realm = V.realm)
    (number : p.proposalId = V.proposalId) (early : c.slot < p.votingEndSlot) : at_ pid c' k = .vote V := by
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (other : k ≠ x) :
      at_ pid c' k = .vote V := by rw [now, put_other _ _ other, was]
  have no {x : Pubkey} {s : Rec} (is : at_ pid c x = s) (differs : s ≠ .vote V) : k ≠ x := fun same =>
    differs (is.symm.trans (same ▸ was))
  cases change with
  | openRealm free _ now => exact stays now (no free nofun)
  | lock _ _ old _ _ _ now =>
    rcases old with ⟨old, -⟩ | ⟨_, old, -⟩
    · exact stays now (no old nofun)
    · exact stays now (no old nofun)
  | unlock _ old _ _ _ _ now => exact stays now (no old nofun)
  | propose realm free _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (no realm nofun), put_other _ _ (no free nofun), was]
  | vote proposal _ escrow _ _ _ free _ now =>
    rw [now, put_other _ _ (no free nofun), put_other _ _ (no escrow nofun), put_other _ _ (no proposal nofun), was]
  | decide proposal _ now => exact stays now (no proposal nofun)
  | veto byVeto _ _ proposal _ _ now =>
    rw [now, put_other _ _ (no proposal nofun), put_other _ _ (no byVeto nofun), was]
  | closeEscrow old _ _ _ now => exact stays now (no old nofun)
  | @closeVote x W old over now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.vote.inj (was.symm.trans old)
      exact absurd early (UInt64.not_lt.mpr (over p proposal realm number))
    · exact stays now here
  | closeProposal old _ _ now => exact stays now (no old nofun)

/-- An escrow whose lock is not over keeps its owner, its realm and at least its coins, and stays locked. -/
theorem Change.escrowAfter (change : Change pid signers c c') {k : Pubkey} {E : VoteEscrow}
    (was : at_ pid c k = .escrow E) (locked : c.slot < E.unlockSlot) :
    ∃ F, at_ pid c' k = .escrow F ∧ F.owner = E.owner ∧ F.realm = E.realm ∧ E.amount.toNat ≤ F.amount.toNat ∧
      E.unlockSlot ≤ F.unlockSlot := by
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (other : k ≠ x) :
      ∃ F, at_ pid c' k = .escrow F ∧ F.owner = E.owner ∧ F.realm = E.realm ∧ E.amount.toNat ≤ F.amount.toNat ∧
        E.unlockSlot ≤ F.unlockSlot :=
    ⟨E, by rw [now, put_other _ _ other, was], rfl, rfl, Nat.le_refl _, UInt64.le_refl _⟩
  have no {x : Pubkey} {s : Rec} (is : at_ pid c x = s) (differs : s ≠ .escrow E) : k ≠ x := fun same =>
    differs (is.symm.trans (same ▸ was))
  cases change with
  | openRealm free _ now => exact stays now (no free nofun)
  | @lock r x mint from_ voter R F held amount _ _ old _ _ sum now =>
    by_cases here : k = x
    · subst here
      rcases old with ⟨old, -⟩ | ⟨E₀, old, had, owner, realm, slot⟩
      · exact absurd (was.symm.trans old) nofun
      · obtain rfl := Rec.escrow.inj (was.symm.trans old)
        exact ⟨F, by rw [now, put_same], owner, realm, by omega, slot ▸ UInt64.le_refl _⟩
    · exact stays now here
  | @unlock r x mint to authority R F amount _ old _ _ over _ now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.escrow.inj (was.symm.trans old)
      exact absurd locked (UInt64.not_lt.mpr over)
    · exact stays now here
  | propose realm free _ _ _ _ _ _ now =>
    exact ⟨E, by rw [now, put_other _ _ (no realm nofun), put_other _ _ (no free nofun), was], rfl, rfl, Nat.le_refl _,
      UInt64.le_refl _⟩
  | @vote x e v p F _ proposal _ escrow _ _ _ free _ now =>
    by_cases here : k = e
    · subst here
      obtain rfl := Rec.escrow.inj (was.symm.trans escrow)
      refine ⟨_, (congrFun now k).trans ((put_other _ _ (no free nofun)).trans (put_same _ _ _)), rfl, rfl,
        Nat.le_refl _, ?_⟩
      rw [← Vote.later]
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [LeanSVM.Verify.maxU64_toNat]
      exact Nat.le_max_left _ _
    · exact ⟨E, by rw [now, put_other _ _ (no free nofun), put_other _ _ here, put_other _ _ (no proposal nofun),
        was], rfl, rfl, Nat.le_refl _, UInt64.le_refl _⟩
  | decide proposal _ now => exact stays now (no proposal nofun)
  | veto byVeto _ _ proposal _ _ now =>
    exact ⟨E, by rw [now, put_other _ _ (no proposal nofun), put_other _ _ (no byVeto nofun), was], rfl, rfl,
      Nat.le_refl _, UInt64.le_refl _⟩
  | @closeEscrow x F old _ _ over now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.escrow.inj (was.symm.trans old)
      exact absurd locked (UInt64.not_lt.mpr over)
    · exact stays now here
  | closeVote old _ now => exact stays now (no old nofun)
  | closeProposal old _ _ now => exact stays now (no old nofun)

/-- Only a vote changes the number of yes votes: by the coins of an escrow, whose owner had no record there. -/
theorem Change.grew (change : Change pid signers c c') {k : Pubkey} {p q : GovProposal}
    (was : at_ pid c k = .proposal p) (seen : at_ pid c' k = .proposal q) (differs : q.yesVotes ≠ p.yesVotes) :
    ∃ e v E, at_ pid c e = .escrow E ∧ E.realm = p.realm ∧ at_ pid c v = .none ∧
      AtCanonical (voteSeeds k E.owner) pid v ∧ q.yesVotes.toNat = p.yesVotes.toNat + E.amount.toNat ∧
      at_ pid c' v = .vote { proposalId := p.proposalId, proposal := k, voter := E.owner, realm := p.realm } ∧
      ∃ R, at_ pid c p.realm = .realm R ∧ c.slot.toNat + R.votingPeriodSlots.toNat < 2 ^ 64 ∧
        at_ pid c' e = .escrow { E with unlockSlot := max E.unlockSlot (c.slot + R.votingPeriodSlots) } := by
  have same (eq : at_ pid c' k = at_ pid c k) : False := by
    obtain rfl := Rec.proposal.inj (seen.symm.trans (eq.trans was))
    exact differs rfl
  have stays {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) (other : k ≠ x) : False :=
    same (by rw [now, put_other _ _ other])
  have no {x : Pubkey} {s : Rec} (is : at_ pid c x = s) (not : s ≠ .proposal p) : k ≠ x := fun here =>
    not (is.symm.trans (here ▸ was))
  cases change with
  | openRealm free _ now => exact (stays now (no free nofun)).elim
  | lock _ _ old _ _ _ now =>
    rcases old with ⟨old, -⟩ | ⟨_, old, -⟩
    · exact (stays now (no old nofun)).elim
    · exact (stays now (no old nofun)).elim
  | unlock _ old _ _ _ _ now => exact (stays now (no old nofun)).elim
  | propose realm free _ _ _ _ _ _ now =>
    exact (same (by rw [now, put_other _ _ (no realm nofun), put_other _ _ (no free nofun)])).elim
  | @vote x e v o E R proposal _ escrow _ inRealm sum free address now _ realm fits =>
    have notRecord : e ≠ v := fun here => nomatch (here ▸ escrow).symm.trans free
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans proposal)
      have after := (congrFun now k).trans ((put_other _ _ (no free nofun)).trans
        ((put_other _ _ (no escrow nofun)).trans (put_same _ _ _)))
      obtain rfl := Rec.proposal.inj (seen.symm.trans after)
      exact ⟨e, v, E, escrow, inRealm, free, address, MathAuto.toNat_add_eq sum,
        (congrFun now v).trans (put_same _ _ _), R, realm, fits,
        (congrFun now e).trans ((put_other _ _ notRecord).trans (put_same _ _ _))⟩
    · exact (same (by
        rw [now, put_other _ _ (no free nofun), put_other _ _ (no escrow nofun), put_other _ _ here])).elim
  | @decide x o proposal _ now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans proposal)
      obtain rfl := Rec.proposal.inj (seen.symm.trans ((congrFun now k).trans (put_same _ _ _)))
      exact absurd rfl differs
    · exact (stays now here).elim
  | @veto j x v o byVeto _ _ proposal _ _ now =>
    by_cases here : k = x
    · subst here
      obtain rfl := Rec.proposal.inj (was.symm.trans proposal)
      obtain rfl := Rec.proposal.inj (seen.symm.trans ((congrFun now k).trans (put_same _ _ _)))
      exact absurd rfl differs
    by_cases veto : k = j
    · subst veto
      obtain rfl := Rec.proposal.inj (was.symm.trans byVeto)
      obtain rfl := Rec.proposal.inj
        (seen.symm.trans ((congrFun now k).trans ((put_other _ _ here).trans (put_same _ _ _))))
      exact absurd rfl differs
    · exact (same (by rw [now, put_other _ _ here, put_other _ _ veto])).elim
  | closeEscrow old _ _ _ now => exact (stays now (no old nofun)).elim
  | closeVote old _ now => exact (stays now (no old nofun)).elim
  | @closeProposal x o old _ _ now =>
    by_cases here : k = x
    · subst here
      exact nomatch seen.symm.trans ((congrFun now k).trans (put_same _ _ _))
    · exact (stays now here).elim

/-- Whoever changes an escrow signs as its owner. -/
theorem Change.ownerSigned (change : Change pid signers c c') {k : Pubkey} {E : VoteEscrow}
    (was : at_ pid c k = .escrow E) (differs : at_ pid c' k ≠ .escrow E) : E.owner ∈ signers := by
  have other {x : Pubkey} {s : Rec} (now : at_ pid c' = put (at_ pid c) x s) : k = x :=
    Classical.byContradiction fun apart => differs (by rw [now, put_other _ _ apart, was])
  have no {x : Pubkey} {s : Rec} (is : at_ pid c x = s) (not : s ≠ .escrow E) : k ≠ x := fun same =>
    not (is.symm.trans (same ▸ was))
  cases change with
  | openRealm free _ now => exact absurd (other now) (no free nofun)
  | lock _ signed old mine _ _ now =>
    obtain rfl := other now
    rcases old with ⟨free, -⟩ | ⟨E₀, old, -, owner, -⟩
    · exact nomatch was.symm.trans free
    · obtain rfl := Rec.escrow.inj (was.symm.trans old)
      rw [← owner, mine]
      exact signed
  | unlock _ old _ signed _ _ now =>
    obtain rfl := other now
    obtain rfl := Rec.escrow.inj (was.symm.trans old)
    exact signed
  | propose realm free _ _ _ _ _ _ now =>
    exact absurd (by rw [now, put_other _ _ (no realm nofun), put_other _ _ (no free nofun), was]) differs
  | @vote x e v p F _ proposal _ escrow signed _ _ free _ now =>
    by_cases here : k = e
    · subst here
      obtain rfl := Rec.escrow.inj (was.symm.trans escrow)
      exact signed
    · exact absurd (by rw [now, put_other _ _ (no free nofun), put_other _ _ here, put_other _ _ (no proposal nofun),
        was]) differs
  | decide proposal _ now => exact absurd (other now) (no proposal nofun)
  | veto byVeto _ _ proposal _ _ now =>
    exact absurd (by rw [now, put_other _ _ (no proposal nofun), put_other _ _ (no byVeto nofun), was]) differs
  | closeEscrow old signed _ _ now =>
    obtain rfl := other now
    obtain rfl := Rec.escrow.inj (was.symm.trans old)
    exact signed
  | closeVote old _ now => exact absurd (other now) (no old nofun)
  | closeProposal old _ _ now => exact absurd (other now) (no old nofun)

end Percolator.Governance.Proofs.History
