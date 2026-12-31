import LeanSVM.Verify.PromiseHistory
import Percolator.Governance.Audit.History
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote

/-!
# What one instruction does to the records of the program

`at_ pid c k` is the record that account `k` holds for the program, if any. `Change` says what each of the ten
instructions does to these records and to the coins in token accounts. It follows from the promises about the single
instructions alone. The proofs over histories use `Change` and nothing else of the program.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open Percolator.GovernanceModule Percolator.Governance.Audit

/-! ### Records -/

inductive Rec where
  | none
  | realm (r : GovRealm)
  | escrow (e : VoteEscrow)
  | proposal (p : GovProposal)
  | vote (v : VoteRecord)

/-- An account of the program with this size and this marker. Lamports are not looked at. -/
def Is (pid : Pubkey) (size : UInt64) (tag : UInt32) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = tag

instance (pid : Pubkey) (size : UInt64) (tag : UInt32) (a : ChainAcct) : Decidable (Is pid size tag a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def look (pid : Pubkey) (a : ChainAcct) : Rec :=
  if Is pid GovRealm.size GOV_REALM_MAGIC a then .realm (GovRealm.readBytes a.data)
  else if Is pid VoteEscrow.size GOV_ESCROW_MAGIC a then .escrow (VoteEscrow.readBytes a.data)
  else if Is pid GovProposal.size GOV_PROP_MAGIC a then .proposal (GovProposal.readBytes a.data)
  else if Is pid VoteRecord.size VoteRecord.marker a then .vote (VoteRecord.readBytes a.data)
  else .none

def at_ (pid : Pubkey) (c : Chain) (k : Pubkey) : Rec := look pid (c.acctOrEmpty k)

variable {pid : Pubkey} {a b : ChainAcct}

theorem Is.unique {s t : UInt64} {m n : UInt32} (x : Is pid s m a) (y : Is pid t n a) : m = n :=
  x.2.2.symm.trans y.2.2

theorem look_realm (is : Is pid GovRealm.size GOV_REALM_MAGIC a) :
    look pid a = .realm (GovRealm.readBytes a.data) := by
  unfold look
  rw [ite_eq_left is]

theorem look_escrow (is : Is pid VoteEscrow.size GOV_ESCROW_MAGIC a) :
    look pid a = .escrow (VoteEscrow.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun other => absurd (other.unique is) (by decide)), ite_eq_left is]

theorem look_proposal (is : Is pid GovProposal.size GOV_PROP_MAGIC a) :
    look pid a = .proposal (GovProposal.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun other => absurd (other.unique is) (by decide)),
    ite_eq_right (fun other => absurd (other.unique is) (by decide)), ite_eq_left is]

theorem look_vote (is : Is pid VoteRecord.size VoteRecord.marker a) :
    look pid a = .vote (VoteRecord.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun other => absurd (other.unique is) (by decide)),
    ite_eq_right (fun other => absurd (other.unique is) (by decide)),
    ite_eq_right (fun other => absurd (other.unique is) (by decide)), ite_eq_left is]

theorem look_none (no : ∀ s m, Is pid s m a →
    m ≠ GOV_REALM_MAGIC ∧ m ≠ GOV_ESCROW_MAGIC ∧ m ≠ GOV_PROP_MAGIC ∧ m ≠ VoteRecord.marker) :
    look pid a = .none := by
  unfold look
  rw [ite_eq_right (fun is => (no _ _ is).1 rfl), ite_eq_right (fun is => (no _ _ is).2.1 rfl),
    ite_eq_right (fun is => (no _ _ is).2.2.1 rfl), ite_eq_right (fun is => (no _ _ is).2.2.2 rfl)]

theorem look_foreign (other : a.owner ≠ pid) : look pid a = .none :=
  look_none fun _ _ is => absurd is.1 other

theorem look_unused (zero : byteArrayReadU32 a.data 0 = 0) : look pid a = .none :=
  look_none fun _ _ is => by
    rw [← is.2.2, zero]
    decide

theorem look_small (small : a.data.size < 88) : look pid a = .none := by
  have not {size : UInt64} (least : 88 ≤ size.toNat) (is : a.data.size = size.toNat) : False := by omega
  unfold look
  rw [ite_eq_right fun is => not (by decide) is.2.1, ite_eq_right fun is => not (by decide) is.2.1,
    ite_eq_right fun is => not (by decide) is.2.1, ite_eq_right fun is => not (by decide) is.2.1]

theorem look_empty (empty : a.data.size = 0) : look pid a = .none := look_small (by omega)

theorem look_congr (owner : b.owner = a.owner) (data : b.data = a.data) : look pid b = look pid a := by
  cases a
  cases b
  dsimp only at owner data
  subst owner data
  rfl

theorem of_escrow {e : VoteEscrow} (seen : look pid a = .escrow e) :
    Is pid VoteEscrow.size GOV_ESCROW_MAGIC a ∧ e = VoteEscrow.readBytes a.data := by
  unfold look at seen
  split at seen
  · cases seen
  split at seen
  · next is => exact ⟨is, (Rec.escrow.inj seen).symm⟩
  all_goals
    repeat' split at seen
    all_goals cases seen

theorem of_proposal {p : GovProposal} (seen : look pid a = .proposal p) :
    Is pid GovProposal.size GOV_PROP_MAGIC a ∧ p = GovProposal.readBytes a.data := by
  unfold look at seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · next is => exact ⟨is, (Rec.proposal.inj seen).symm⟩
  all_goals
    repeat' split at seen
    all_goals cases seen

theorem of_vote {v : VoteRecord} (seen : look pid a = .vote v) :
    Is pid VoteRecord.size VoteRecord.marker a ∧ v = VoteRecord.readBytes a.data := by
  unfold look at seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · next is => exact ⟨is, (Rec.vote.inj seen).symm⟩
  · cases seen

/-- An account with a record has lamports. -/
def Live (pid : Pubkey) (c : Chain) : Prop := ∀ k, at_ pid c k ≠ .none → (c.acctOrEmpty k).lamports ≠ 0

/-- The records `f`, with `r` at `k`. -/
def put (f : Pubkey → Rec) (k : Pubkey) (r : Rec) : Pubkey → Rec := fun x => if x = k then r else f x

theorem put_same (f : Pubkey → Rec) (k : Pubkey) (r : Rec) : put f k r k = r := ite_eq_left rfl

theorem put_other (f : Pubkey → Rec) {k x : Pubkey} (r : Rec) (other : x ≠ k) : put f k r x = f x := ite_eq_right other

/-- `b` holds the same as `a`, and no fewer lamports, unless `a` has no data: such an account can pay. -/
def Untouched (a b : ChainAcct) : Prop :=
  b = { a with lamports := b.lamports } ∧ (a.data.size ≠ 0 → a.lamports.toNat ≤ b.lamports.toNat)

theorem Untouched.same (eq : b = a) : Untouched a b := by
  subst eq
  exact ⟨rfl, fun _ => Nat.le_refl _⟩

/-- `k` belongs to the token program before or after. -/
abbrev OfTokenProgram (c c' : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = splTokenProgId ∨ (c'.acctOrEmpty k).owner = splTokenProgId

/-- No account of the token program loses coins, or anything else, and none is new. -/
def CoinsStay (c c' : Chain) : Prop :=
  ∀ k, OfTokenProgram c c' k → Untouched (c.acctOrEmpty k) (c'.acctOrEmpty k)

/-! ### One instruction -/

/-- What the vote content of a proposal cannot change. -/
def Same (p q : GovProposal) : Prop := q = { p with passed := q.passed, yesVotes := q.yesVotes }

/-- What an instruction of the program does. `signers` are the signers of the instruction. -/
inductive Change (pid : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop where
  | openRealm {r authority : Pubkey} {R : GovRealm} (free : at_ pid c r = .none) (first : R.nextProposalId = 0)
      (now : at_ pid c' = put (at_ pid c) r (.realm R)) (address : AtCanonical (vaultSeeds r) pid authority)
      (mint : NobodyCanFreeze (c.acctOrEmpty R.mint))
      (vault : OnlyFor (c.acctOrEmpty R.escrowVault) R.mint authority) (coins : CoinsStay c c')
  | lock {r e mint from_ voter : Pubkey} {R : GovRealm} {E : VoteEscrow} {held : Nat} {amount : UInt64}
      (realm : at_ pid c r = .realm R) (signed : voter ∈ signers)
      (old : (at_ pid c e = .none ∧ held = 0) ∨ ∃ E₀, at_ pid c e = .escrow E₀ ∧ held = E₀.amount.toNat ∧
        E.owner = E₀.owner ∧ E.realm = E₀.realm ∧ E.unlockSlot = E₀.unlockSlot)
      (mine : E.owner = voter) (inRealm : E.realm = r) (sum : E.amount.toNat = held + amount.toNat)
      (now : at_ pid c' = put (at_ pid c) e (.escrow E))
      (paid : Transferred c c' mint from_ R.escrowVault voter amount) (apart : from_ ≠ R.escrowVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ from_ → k ≠ R.escrowVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | unlock {r e mint to authority : Pubkey} {R : GovRealm} {E : VoteEscrow} {amount : UInt64}
      (realm : at_ pid c r = .realm R) (old : at_ pid c e = .escrow E) (inRealm : E.realm = r)
      (signed : E.owner ∈ signers) (over : E.unlockSlot ≤ c.slot) (enough : amount.toNat ≤ E.amount.toNat)
      (now : at_ pid c' = put (at_ pid c) e (.escrow { E with amount := E.amount - amount }))
      (paid : Transferred c c' mint R.escrowVault to authority amount) (apart : to ≠ R.escrowVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ to → k ≠ R.escrowVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | propose {r k : Pubkey} {R : GovRealm} {p : GovProposal} (realm : at_ pid c r = .realm R)
      (free : at_ pid c k = .none) (fits : R.nextProposalId.toNat + 1 < 2 ^ 64) (kind : IsKind p.actionKind)
      (inRealm : p.realm = r) (number : p.proposalId = R.nextProposalId) (undecided : p.passed = 0)
      (noVotes : p.yesVotes = 0)
      (now : at_ pid c' = put (put (at_ pid c) k (.proposal p)) r
        (.realm { R with nextProposalId := R.nextProposalId + 1 }))
      (coins : CoinsStay c c') (ends : p.votingEndSlot.toNat ≤ c.slot.toNat + R.votingPeriodSlots.toNat)
  | vote {k e v : Pubkey} {p : GovProposal} {E : VoteEscrow} {R : GovRealm} (proposal : at_ pid c k = .proposal p)
      (isOpen : c.slot < p.votingEndSlot) (escrow : at_ pid c e = .escrow E) (signed : E.owner ∈ signers)
      (inRealm : E.realm = p.realm)
      (sum : p.yesVotes.toNat + E.amount.toNat < 2 ^ 64) (free : at_ pid c v = .none)
      (address : AtCanonical (voteSeeds k E.owner) pid v)
      (now : at_ pid c' = put (put (put (at_ pid c) k (.proposal { p with yesVotes := p.yesVotes + E.amount })) e
        (.escrow { E with unlockSlot := max E.unlockSlot (c.slot + R.votingPeriodSlots) })) v
        (.vote { proposalId := p.proposalId, proposal := k, voter := E.owner, realm := p.realm }))
      (coins : CoinsStay c c') (realm : at_ pid c p.realm = .realm R)
      (fits : c.slot.toNat + R.votingPeriodSlots.toNat < 2 ^ 64)
  | decide {k : Pubkey} {p : GovProposal} (proposal : at_ pid c k = .proposal p) (undecided : p.passed = 0)
      (now : at_ pid c' = put (at_ pid c) k (.proposal { p with passed := 1 })) (coins : CoinsStay c c')
  | veto {j k : Pubkey} {q p : GovProposal} (byVeto : at_ pid c j = .proposal q) (isVeto : q.actionKind = VETO)
      (open_ : q.passed = 0) (proposal : at_ pid c k = .proposal p) (passed : p.passed = 1)
      (notVeto : p.actionKind ≠ VETO)
      (now : at_ pid c' = put (put (at_ pid c) j (.proposal { q with passed := 1 })) k
        (.proposal { p with passed := 2 }))
      (coins : CoinsStay c c')
  | closeEscrow {e : Pubkey} {E : VoteEscrow} (old : at_ pid c e = .escrow E) (signed : E.owner ∈ signers)
      (empty : E.amount = 0) (over : E.unlockSlot ≤ c.slot)
      (now : at_ pid c' = put (at_ pid c) e .none) (coins : CoinsStay c c')
  | closeVote {v : Pubkey} {V : VoteRecord} (old : at_ pid c v = .vote V)
      (over : ∀ p, at_ pid c V.proposal = .proposal p → p.realm = V.realm → p.proposalId = V.proposalId →
        p.votingEndSlot ≤ c.slot)
      (now : at_ pid c' = put (at_ pid c) v .none) (coins : CoinsStay c c')
  | closeProposal {k : Pubkey} {p : GovProposal} (old : at_ pid c k = .proposal p)
      (failed : p.passed = 0 ∨ p.actionKind = VETO) (over : p.votingEndSlot ≤ c.slot)
      (now : at_ pid c' = put (at_ pid c) k .none) (coins : CoinsStay c c')

/-! ### The ten instructions -/

section Attempt
variable {op : UInt8} {n : Nat} {d : Attempt dispatch op n}

/-- An account of which only the data changes, right after the instruction. -/
theorem written (ok : d.ok) {R : Type} {read : ByteArray → R} {i : Fin n}
    (only : (d.account i read).OnlyDataChanges) :
    d.committed.acctOrEmpty (d.key i) =
      { d.c.acctOrEmpty (d.key i) with data := (d.after.acctOrEmpty (d.key i)).data } := by
  have live : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by
    have same := congrArg ChainAcct.lamports only.2.1
    exact fun zero => only.1 (same.symm.trans zero)
  rw [← d.after_survivor ok live]
  exact only.2.1

/-- The record that such an account holds afterwards. -/
theorem written_is (ok : d.ok) {R : Type} {read : ByteArray → R} {i : Fin n}
    (only : (d.account i read).OnlyDataChanges) {size : UInt64} {tag : UInt32}
    (owner : (d.c.acctOrEmpty (d.key i)).owner = d.pid) (sized : (d.c.acctOrEmpty (d.key i)).data.size = size.toNat)
    (tagged : byteArrayReadU32 (d.after.acctOrEmpty (d.key i)).data 0 = tag) :
    Is d.pid size tag (d.committed.acctOrEmpty (d.key i)) ∧
      (d.committed.acctOrEmpty (d.key i)).data = (d.after.acctOrEmpty (d.key i)).data := by
  rw [written ok only]
  exact ⟨⟨owner, only.2.2.trans sized, tagged⟩, rfl⟩

theorem written_live (ok : d.ok) {R : Type} {read : ByteArray → R} {i : Fin n}
    (only : (d.account i read).OnlyDataChanges) : (d.committed.acctOrEmpty (d.key i)).lamports ≠ 0 := by
  rw [written ok only]
  exact only.1

end Attempt

theorem Is.of_record {size : UInt64} {tag : UInt32} (record : IsRecord a pid size tag) : Is pid size tag a :=
  record.2

theorem free_of_unused {size : UInt64} (unused : IsRecord a pid size 0) : look pid a = .none :=
  look_unused unused.2.2.2

/-- Accounts of the program are no token accounts. -/
theorem coins_stay {c c' : Chain} (notToken : pid ≠ splTokenProgId)
    (each : ∀ k, ((c.acctOrEmpty k).owner = pid ∧ (c'.acctOrEmpty k).owner ≠ splTokenProgId) ∨
      Untouched (c.acctOrEmpty k) (c'.acctOrEmpty k)) : CoinsStay c c' :=
  fun k token => (each k).resolve_left fun ⟨mine, other⟩ =>
    token.elim (fun token => notToken (mine.symm.trans token)) other

/-- What `Step` shows of an instruction. -/
def Step (pid : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop :=
  Live pid c → Change pid signers c c' ∧ Live pid c'

theorem openRealm_step (d : Audit.OpenRealm) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (OpenRealm.whoCan d).mp ok
  obtain ⟨⟨bump, -, after⟩, only, others, -⟩ := OpenRealm.effect d ok
  obtain ⟨-, owner, size, -⟩ := allowed.realm.2.2
  have now := written_is ok only (tag := GOV_REALM_MAGIC) owner size (congrArg GovRealm.magic after)
  have seen : at_ d.pid d.committed d.realm.key = .realm d.realm.after := by
    refine (look_realm now.1).trans ?_
    rw [now.2]
    rfl
  have rest (k : Pubkey) (other : k ≠ d.realm.key) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    others k fun listed => other (List.mem_singleton.mp listed)
  refine ⟨.openRealm (r := d.realm.key) (R := d.realm.after) (free_of_unused allowed.realm.2.2) ?_ ?_
    allowed.authority ?_ ?_ (coins_stay notToken fun k => ?_), fun k there => ?_⟩
  · rw [after]
  · funext k
    by_cases here : k = d.realm.key
    · subst here
      rw [put_same, seen]
    · rw [put_other _ _ here]
      exact congrArg (look d.pid) (rest k here)
  · rw [after]
    exact allowed.mint
  · rw [after]
    exact allowed.vault
  · by_cases here : k = d.realm.key
    · subst here
      exact .inl ⟨owner, fun token => notToken (now.1.1.symm.trans token)⟩
    · exact .inr (.same (rest k here))
  · by_cases here : k = d.realm.key
    · subst here
      exact written_live ok only
    · unfold at_ at there
      rw [rest k here] at there ⊢
      exact live k there

theorem propose_step (d : Audit.Propose) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (Propose.whoCan d).mp ok
  obtain ⟨after, realmAfter, only, realmOnly, others, -⟩ := Propose.effect d ok
  have unused := allowed.proposal.2.2
  have isRealm := Is.of_record allowed.realm.2
  have now := written_is ok only (tag := GOV_PROP_MAGIC) unused.2.1 unused.2.2.1 (congrArg GovProposal.magic after)
  have realmNow := written_is ok realmOnly (tag := GOV_REALM_MAGIC) isRealm.1 isRealm.2.1
    ((congrArg GovRealm.magic realmAfter).trans isRealm.2.2)
  have apart : d.proposal.key ≠ d.realm.key := fun same => by
    have both : Is d.pid GovProposal.size 0 d.realm.old := by
      have := Is.of_record unused
      change Is _ _ _ (d.c.acctOrEmpty d.proposal.key) at this
      rw [same] at this
      exact this
    exact absurd (both.unique isRealm) (by decide)
  have rest (k : Pubkey) (notRealm : k ≠ d.realm.key) (notProposal : k ≠ d.proposal.key) :
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notRealm, notProposal⟩)
  refine ⟨.propose (r := d.realm.key) (k := d.proposal.key) (R := d.realm.before) (p := d.proposal.after)
    (look_realm isRealm) (free_of_unused unused) allowed.fits.2 ?_ ?_ ?_ ?_ ?_ ?_ (coins_stay notToken fun k => ?_)
    ?_, fun k there => ?_⟩
  · rw [after]
    exact allowed.data.2
  · rw [after]
  · rw [after]
  · rw [after]
  · rw [after]
  · funext k
    by_cases isR : k = d.realm.key
    · subst isR
      rw [put_same, ← realmAfter]
      refine (look_realm realmNow.1).trans ?_
      rw [realmNow.2]
      rfl
    · rw [put_other _ _ isR]
      by_cases isP : k = d.proposal.key
      · subst isP
        rw [put_same]
        refine (look_proposal now.1).trans ?_
        rw [now.2]
        rfl
      · rw [put_other _ _ isP]
        exact congrArg (look d.pid) (rest k isR isP)
  · by_cases isR : k = d.realm.key
    · subst isR
      exact .inl ⟨isRealm.1, fun token => notToken (realmNow.1.1.symm.trans token)⟩
    by_cases isP : k = d.proposal.key
    · subst isP
      exact .inl ⟨unused.2.1, fun token => notToken (now.1.1.symm.trans token)⟩
    · exact .inr (.same (rest k isR isP))
  · rw [after]
    change (d.c.slot + d.realm.before.votingPeriodSlots).toNat ≤ _
    rw [UInt64.toNat_add]
    exact Nat.mod_le _ _
  · by_cases isR : k = d.realm.key
    · subst isR
      exact written_live ok realmOnly
    by_cases isP : k = d.proposal.key
    · subst isP
      exact written_live ok only
    · unfold at_ at there
      rw [rest k isR isP] at there ⊢
      exact live k there

/-- An instruction that only writes the data of the accounts `keys`, all of the program. -/
theorem Live.of_rest {c c' : Chain} (live : Live pid c) (keys : List Pubkey)
    (rest : ∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k)
    (listed : ∀ k ∈ keys, at_ pid c' k ≠ .none → (c'.acctOrEmpty k).lamports ≠ 0) : Live pid c' := by
  intro k there
  by_cases here : k ∈ keys
  · exact listed k here there
  · unfold at_ at there
    rw [rest k here] at there ⊢
    exact live k there

theorem finalize_step (d : Audit.Finalize) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (Decide.finalize_whoCan d).mp ok
  obtain ⟨after, only, others, -⟩ := Decide.finalize_effect d ok
  have is := Is.of_record allowed.proposal.2
  have now := written_is ok only (tag := GOV_PROP_MAGIC) is.1 is.2.1
    ((congrArg GovProposal.magic after).trans is.2.2)
  have rest (k : Pubkey) (other : k ≠ d.proposal.key) := others k fun listed => other (List.mem_singleton.mp listed)
  refine ⟨.decide (k := d.proposal.key) (p := d.proposal.before) (look_proposal is) allowed.undecided.1 ?_
    (coins_stay notToken fun k => ?_), live.of_rest [d.proposal.key] others fun k here _ => ?_⟩
  · funext k
    by_cases here : k = d.proposal.key
    · subst here
      rw [put_same, ← after]
      refine (look_proposal now.1).trans ?_
      rw [now.2]
      rfl
    · rw [put_other _ _ here]
      exact congrArg (look d.pid) (rest k here)
  · by_cases here : k = d.proposal.key
    · subst here
      exact .inl ⟨is.1, fun token => notToken (now.1.1.symm.trans token)⟩
    · exact .inr (.same (rest k here))
  · obtain rfl := List.mem_singleton.mp here
    exact written_live ok only

theorem veto_step (d : Audit.Veto) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (Decide.veto_whoCan d).mp ok
  obtain ⟨vetoAfter, after, vetoOnly, only, others, -⟩ := Decide.veto_effect d ok
  have vetoIs := Is.of_record allowed.veto.2
  have is := Is.of_record allowed.proposal.2
  have vetoNow := written_is ok vetoOnly (tag := GOV_PROP_MAGIC) vetoIs.1 vetoIs.2.1
    ((congrArg GovProposal.magic vetoAfter).trans vetoIs.2.2)
  have now := written_is ok only (tag := GOV_PROP_MAGIC) is.1 is.2.1
    ((congrArg GovProposal.magic after).trans is.2.2)
  have rest (k : Pubkey) (notVeto : k ≠ d.veto.key) (notProposal : k ≠ d.proposal.key) :
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notVeto, notProposal⟩)
  refine ⟨.veto (j := d.veto.key) (k := d.proposal.key) (q := d.veto.before) (p := d.proposal.before)
    (look_proposal vetoIs) allowed.undecided.2 allowed.undecided.1 (look_proposal is) allowed.passed.1
    allowed.passed.2 ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.veto.key, d.proposal.key] others fun k here _ => ?_⟩
  · funext k
    by_cases isP : k = d.proposal.key
    · subst isP
      rw [put_same, ← after]
      refine (look_proposal now.1).trans ?_
      rw [now.2]
      rfl
    · rw [put_other _ _ isP]
      by_cases isV : k = d.veto.key
      · subst isV
        rw [put_same, ← vetoAfter]
        refine (look_proposal vetoNow.1).trans ?_
        rw [vetoNow.2]
        rfl
      · rw [put_other _ _ isV]
        exact congrArg (look d.pid) (rest k isV isP)
  · by_cases isP : k = d.proposal.key
    · subst isP
      exact .inl ⟨is.1, fun token => notToken (now.1.1.symm.trans token)⟩
    by_cases isV : k = d.veto.key
    · subst isV
      exact .inl ⟨vetoIs.1, fun token => notToken (vetoNow.1.1.symm.trans token)⟩
    · exact .inr (.same (rest k isV isP))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl
    · exact written_live ok vetoOnly
    · exact written_live ok only

/-- The account that receives the lamports of a closed one, right after the instruction. -/
theorem received {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok) {R S : Type} {i j : Fin n}
    {readR : ByteArray → R} {readS : ByteArray → S} (closed : ClosedTo (d.account i readR) (d.account j readS))
    (live : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) :
    Untouched (d.c.acctOrEmpty (d.key j)) (d.committed.acctOrEmpty (d.key j)) ∧
      (d.committed.acctOrEmpty (d.key j)).lamports ≠ 0 := by
  obtain ⟨-, same, sum⟩ := closed
  have some_ : 0 < (d.c.acctOrEmpty (d.key i)).lamports.toNat :=
    Nat.pos_of_ne_zero fun zero => live (UInt64.toNat_inj.mp zero)
  have sum' : (d.after.acctOrEmpty (d.key j)).lamports.toNat =
    (d.c.acctOrEmpty (d.key j)).lamports.toNat + (d.c.acctOrEmpty (d.key i)).lamports.toNat := sum
  have full : (d.after.acctOrEmpty (d.key j)).lamports ≠ 0 := fun zero => by
    rw [zero] at sum'
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  rw [← d.after_survivor ok full]
  exact ⟨⟨same, fun _ => by omega⟩, full⟩

theorem Untouched.look (same : Untouched a b) : look pid b = look pid a := by
  rw [same.1]
  exact look_congr rfl rfl

/-- An instruction that closes a record. -/
theorem closes_step {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    (notToken : d.pid ≠ splTokenProgId) (live : Live d.pid d.c) {R S : Type} {i j : Fin n} {readR : ByteArray → R}
    {readS : ByteArray → S} (closed : ClosedTo (d.account i readR) (d.account j readS))
    (others : d.OnlyChanges [d.key i, d.key j])
    (owned : (d.c.acctOrEmpty (d.key i)).owner = d.pid) (full : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) :
    at_ d.pid d.committed = put (at_ d.pid d.c) (d.key i) .none ∧ CoinsStay d.c d.committed ∧
      Live d.pid d.committed := by
  obtain ⟨same, some_⟩ := received ok closed full
  have rest (k : Pubkey) (notI : k ≠ d.key i) (notJ : k ≠ d.key j) :
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notI, notJ⟩)
  have gone : look d.pid (d.committed.acctOrEmpty (d.key i)) = .none := look_empty closed.1.2.1
  refine ⟨?_, coins_stay notToken fun k => ?_, live.of_rest [d.key i, d.key j] others fun k here there => ?_⟩
  · funext k
    by_cases isI : k = d.key i
    · subst isI
      rw [put_same]
      exact gone
    · rw [put_other _ _ isI]
      by_cases isJ : k = d.key j
      · subst isJ
        exact same.look
      · exact congrArg (look d.pid) (rest k isI isJ)
  · by_cases isI : k = d.key i
    · subst isI
      exact .inl ⟨owned, fun token => absurd (closed.1.2.2.symm.trans token) (by decide)⟩
    by_cases isJ : k = d.key j
    · subst isJ
      exact .inr same
    · exact .inr (.same (rest k isI isJ))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl
    · exact absurd gone there
    · exact some_

/-- Accounts in two positions are different when none is passed twice. -/
theorem distinct_keys {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (distinct : d.Distinct) {i j : Fin n}
    (other : i ≠ j) : d.key i ≠ d.key j := by
  intro same
  refine other (Fin.ext ?_)
  have all : (d.metas.map (·.key)).Nodup := distinct
  refine (all.getElem_inj (hi := ?_) (hj := ?_)).mp ?_
  · simpa using Nat.lt_of_lt_of_le i.isLt d.enough
  · simpa using Nat.lt_of_lt_of_le j.isLt d.enough
  · simp only [List.getElem_map]
    exact same

theorem closeEscrow_step (d : Audit.CloseEscrow) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (Close.escrow_whoCan d).mp ok
  obtain ⟨closed, others, -⟩ := Close.escrow_effect d ok
  have is := Is.of_record allowed.escrow.2
  obtain ⟨now, coins, after⟩ := closes_step ok notToken live closed others is.1 allowed.escrow.2.1
  exact ⟨.closeEscrow (look_escrow is) (allowed.owner.2.2 ▸ allowed.owner.1) allowed.empty allowed.over now
    coins, after⟩

theorem closeRecord_step (d : Audit.CloseRecord) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (Vote.record_whoCan d).mp ok
  obtain ⟨closed, others, -⟩ := Vote.record_effect d ok
  have is := Is.of_record allowed.record.2
  obtain ⟨now, coins, after⟩ := closes_step ok notToken live closed others is.1 allowed.record.2.1
  refine ⟨.closeVote (V := d.record.before) (look_vote is) (fun p seen realm number => ?_) now coins, after⟩
  rw [allowed.proposal] at seen
  obtain ⟨isProposal, rfl⟩ := of_proposal seen
  refine UInt64.not_lt.mp fun early => allowed.over ⟨⟨live _ ?_, isProposal⟩, realm, number, early⟩
  exact fun none => nomatch seen.symm.trans none

theorem closeProposal_step (d : Audit.CloseProposal) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have allowed := (Close.proposal_whoCan d).mp ok
  obtain ⟨closed, others, -⟩ := Close.proposal_effect d ok
  have is := Is.of_record allowed.proposal.2
  obtain ⟨now, coins, after⟩ := closes_step ok notToken live closed others is.1 allowed.proposal.2.1
  exact ⟨.closeProposal (look_proposal is) allowed.failed
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_right _ _) allowed.over)) now coins, after⟩

/-- The record that a vote makes. -/
theorem vote_record (d : Audit.Vote) (ok : d.ok) : at_ d.pid d.committed d.record.key =
    .vote { proposalId := d.proposal.before.proposalId, proposal := d.proposal.key, voter := d.voter.key,
            realm := d.proposal.before.realm } := by
  obtain ⟨-, -, -, -, fresh, survives, marker, recordAfter, -⟩ := Vote.vote_effect d ok
  have recordNew : d.after.acctOrEmpty d.record.key = d.committed.acctOrEmpty d.record.key :=
    d.after_survivor ok survives
  have tagged : byteArrayReadU32 (d.after.acctOrEmpty d.record.key).data 0 = VoteRecord.marker := marker
  rw [recordNew] at tagged
  refine (look_vote ⟨fresh.2.1, fresh.2.2.1, tagged⟩).trans (congrArg Rec.vote ?_)
  have same : VoteRecord.readBytes (d.after.acctOrEmpty d.record.key).data = _ := recordAfter
  rw [recordNew] at same
  exact same

theorem vote_step (d : Audit.Vote) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  obtain ⟨allowed, made⟩ := Vote.vote_made d ok
  obtain ⟨after, only, escrowAfter, escrowOnly, fresh, survives, -, -, paid, others, -⟩ :=
    Vote.vote_effect d ok
  have is := Is.of_record allowed.proposal.2
  have escrowIs := Is.of_record allowed.escrow.2
  have now := written_is ok only (tag := GOV_PROP_MAGIC) is.1 is.2.1
    ((congrArg GovProposal.magic after).trans is.2.2)
  have escrowNow := written_is ok escrowOnly (tag := GOV_ESCROW_MAGIC) escrowIs.1 escrowIs.2.1
    ((congrArg VoteEscrow.magic escrowAfter).trans escrowIs.2.2)
  have recordNew : d.after.acctOrEmpty d.record.key = d.committed.acctOrEmpty d.record.key :=
    d.after_survivor ok survives
  have distinct {i j : Fin 6} (other : i ≠ j) : d.key i ≠ d.key j := distinct_keys allowed.accounts.2.1 other
  have voterSame : Untouched d.voter.old d.voter.committed := by
    refine ⟨paid.2, fun data => ?_⟩
    have free : d.price = 0 := Nat.eq_zero_of_not_pos fun some_ => data (made.created.payerEmpty (by
      have less : 0 < rentExemptMinBalance d.c.rent VoteRecord.size.toNat - d.record.old.lamports.toNat := some_
      exact Nat.lt_of_sub_pos less))
    have sum := paid.1
    rw [free] at sum
    exact Nat.le_of_eq sum.symm
  have free : look d.pid d.record.old = .none := look_empty allowed.record.2.2
  have rest (k : Pubkey) (notP : k ≠ d.proposal.key) (notE : k ≠ d.escrow.key) (notR : k ≠ d.record.key)
      (notV : k ≠ d.voter.key) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notP, notE, notR, notV⟩)
  have address : AtCanonical (voteSeeds d.proposal.key d.escrow.before.owner) d.pid d.record.key := by
    rw [allowed.own.1]
    exact allowed.record.1
  refine ⟨.vote (k := d.proposal.key) (e := d.escrow.key) (v := d.record.key) (look_proposal is) allowed.isOpen
    (look_escrow escrowIs) (allowed.own.1 ▸ allowed.voter) allowed.own.2 allowed.coins.2 free address ?_ ?_
    (allowed.realm.2 ▸ look_realm (Is.of_record allowed.realm.1)) allowed.lockFits,
    live.of_rest [d.proposal.key, d.escrow.key, d.record.key, d.voter.key] others fun k here there => ?_⟩
  · funext k
    by_cases isR : k = d.record.key
    · subst isR
      rw [put_same]
      refine (vote_record d ok).trans ?_
      have own : d.voter.key = d.escrow.before.owner := allowed.own.1.symm
      rw [own]
      rfl
    rw [put_other _ _ isR]
    by_cases isE : k = d.escrow.key
    · subst isE
      rw [put_same]
      refine (look_escrow escrowNow.1).trans (congrArg Rec.escrow ?_)
      rw [escrowNow.2]
      exact escrowAfter
    rw [put_other _ _ isE]
    by_cases isP : k = d.proposal.key
    · subst isP
      rw [put_same]
      refine (look_proposal now.1).trans (congrArg Rec.proposal ?_)
      rw [now.2]
      exact after
    rw [put_other _ _ isP]
    by_cases isV : k = d.voter.key
    · subst isV
      exact voterSame.look
    · exact congrArg (look d.pid) (rest k isP isE isR isV)
  · intro k token
    by_cases isR : k = d.record.key
    · subst isR
      rcases token with token | token
      · exact absurd (allowed.record.2.1.symm.trans token) (by decide)
      · exact absurd (fresh.2.1.symm.trans token) notToken
    by_cases isE : k = d.escrow.key
    · subst isE
      exact token.elim (fun token => absurd (escrowIs.1.symm.trans token) notToken) fun token =>
        absurd (escrowNow.1.1.symm.trans token) notToken
    by_cases isP : k = d.proposal.key
    · subst isP
      exact token.elim (fun token => absurd (is.1.symm.trans token) notToken) fun token =>
        absurd (now.1.1.symm.trans token) notToken
    by_cases isV : k = d.voter.key
    · subst isV
      exact voterSame
    · exact .same (rest k isP isE isR isV)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl | rfl | rfl
    · exact written_live ok only
    · exact written_live ok escrowOnly
    · rw [← recordNew]
      exact survives
    · have was : look d.pid d.voter.old ≠ .none := by
        rw [← voterSame.look]
        exact there
      have data : d.voter.old.data.size ≠ 0 := fun empty => was (look_empty empty)
      have before : d.voter.old.lamports ≠ 0 := live _ was
      have grew := voterSame.2 data
      intro zero
      refine before (UInt64.toNat_inj.mp (Nat.le_zero.mp (Nat.le_trans grew (Nat.le_of_eq ?_))))
      exact congrArg UInt64.toNat zero

/-- Both ends of a transfer are token accounts before and after, so no records. -/
theorem token_none {c c' : Chain} {mint src dst auth : Pubkey} {amount : UInt64} (notToken : pid ≠ splTokenProgId)
    (sent : Transferred c c' mint src dst auth amount) {k : Pubkey} (here : k = src ∨ k = dst) :
    at_ pid c k = .none ∧ at_ pid c' k = .none := by
  rcases here with rfl | rfl
  · exact ⟨look_foreign fun mine => notToken (mine.symm.trans sent.source.1),
      look_foreign fun mine => notToken (mine.symm.trans (sent.sourceBytes.1.trans sent.source.1))⟩
  · exact ⟨look_foreign fun mine => notToken (mine.symm.trans sent.destination.1),
      look_foreign fun mine => notToken (mine.symm.trans (sent.destinationBytes.1.trans sent.destination.1))⟩

theorem lock_step (d : Audit.LockCoins) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  obtain ⟨allowed, sent, after, only, others, -⟩ := Lock.lock_effect d ok
  have isRealm := Is.of_record allowed.realm.1
  have distinct {i j : Fin 7} (other : i ≠ j) : d.key i ≠ d.key j := distinct_keys allowed.accounts.2 other
  have owned : d.escrow.old.owner = d.pid ∧ d.escrow.old.data.size = VoteEscrow.size.toNat := by
    have := allowed.escrow.2
    split at this
    · exact ⟨this.2.2.1, this.2.2.2.1⟩
    · exact ⟨this.1.2.1, this.1.2.2.1⟩
  have now := written_is ok only (tag := GOV_ESCROW_MAGIC) owned.1 owned.2 (congrArg VoteEscrow.magic after)
  have vault : d.realm.before.escrowVault = d.vault.key := allowed.realm.2.2
  have rest (k : Pubkey) (notE : k ≠ d.escrow.key) (notC : k ≠ d.coins.key) (notV : k ≠ d.vault.key) :
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notE, notC, notV⟩)
  refine ⟨.lock (r := d.realm.key) (e := d.escrow.key) (R := d.realm.before) (E := d.escrow.after)
    (held := if d.IsNew then 0 else d.escrow.before.amount.toNat) (mint := d.mint.key) (from_ := d.coins.key)
    (voter := d.voter.key) (amount := d.amount) (look_realm isRealm) allowed.voter ?_ (by rw [after])
    ?_ ?_ ?_ ?_ ?_ ?_,
    live.of_rest [d.escrow.key, d.coins.key, d.vault.key] others fun k here there => ?_⟩
  · have was := allowed.escrow.2
    by_cases fresh : d.IsNew
    · rw [ite_eq_left fresh] at was ⊢
      exact .inl ⟨free_of_unused was.2, rfl⟩
    · rw [ite_eq_right fresh] at was ⊢
      refine .inr ⟨_, look_escrow (Is.of_record was.1), rfl, ?_⟩
      rw [after, ite_eq_right fresh, ite_eq_right fresh]
      exact ⟨was.2.2.1.symm, was.2.1.symm, rfl⟩
  · rw [after]
  · rw [after]
    have was := allowed.escrow.2
    by_cases fresh : d.IsNew
    · simp only [ite_eq_left fresh, Nat.zero_add]
    · rw [ite_eq_right fresh] at was
      simp only [ite_eq_right fresh]
      exact MathAuto.toNat_add_eq was.2.2.2
  · funext k
    by_cases isE : k = d.escrow.key
    · subst isE
      rw [put_same]
      refine (look_escrow now.1).trans ?_
      rw [now.2]
      rfl
    rw [put_other _ _ isE]
    by_cases ends : k = d.coins.key ∨ k = d.vault.key
    · have none := token_none notToken sent ends
      exact none.2.trans none.1.symm
    · exact congrArg (look d.pid) (rest k isE (fun c => ends (.inl c)) fun v => ends (.inr v))
  · rw [vault]
    exact sent
  · rw [vault]
    exact distinct (i := 3) (j := 5) (by decide)
  · intro k token notC notV
    rw [vault] at notV
    refine rest k (fun isE => ?_) notC notV
    subst isE
    exact token.elim (fun token => notToken (owned.1.symm.trans token)) fun token =>
      notToken (now.1.1.symm.trans token)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | ends
    · exact written_live ok only
    · exact absurd (token_none notToken sent ends).2 there

theorem unlock_step (d : Audit.UnlockCoins) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  obtain ⟨allowed, sent, after, only, others, -⟩ := Lock.unlock_effect d ok
  have isRealm := Is.of_record allowed.realm.1
  have is := Is.of_record allowed.escrow.2.1
  have distinct {i j : Fin 8} (other : i ≠ j) : d.key i ≠ d.key j := distinct_keys allowed.accounts.2 other
  have now := written_is ok only (tag := GOV_ESCROW_MAGIC) is.1 is.2.1
    ((congrArg VoteEscrow.magic after).trans is.2.2)
  have vault : d.realm.before.escrowVault = d.vault.key := allowed.realm.2.2
  have rest (k : Pubkey) (notE : k ≠ d.escrow.key) (notC : k ≠ d.coins.key) (notV : k ≠ d.vault.key) :
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notE, notC, notV⟩)
  refine ⟨.unlock (r := d.realm.key) (e := d.escrow.key) (R := d.realm.before) (E := d.escrow.before)
    (mint := d.mint.key) (to := d.coins.key) (authority := d.authority.key) (amount := d.amount)
    (look_realm isRealm) (look_escrow is) allowed.escrow.2.2 (allowed.owner.2 ▸ allowed.owner.1) allowed.over
    (UInt64.le_iff_toNat_le.mp allowed.enough) ?_ ?_ ?_ ?_,
    live.of_rest [d.escrow.key, d.coins.key, d.vault.key] others fun k here there => ?_⟩
  · funext k
    by_cases isE : k = d.escrow.key
    · subst isE
      rw [put_same]
      refine (look_escrow now.1).trans (congrArg Rec.escrow ?_)
      rw [now.2]
      exact after
    rw [put_other _ _ isE]
    by_cases ends : k = d.vault.key ∨ k = d.coins.key
    · have none := token_none notToken sent ends
      exact none.2.trans none.1.symm
    · exact congrArg (look d.pid) (rest k isE (fun c => ends (.inr c)) fun v => ends (.inl v))
  · rw [vault]
    exact sent
  · rw [vault]
    exact distinct (i := 3) (j := 5) (by decide)
  · intro k token notC notV
    rw [vault] at notV
    refine rest k (fun isE => ?_) notC notV
    subst isE
    exact token.elim (fun token => notToken (is.1.symm.trans token)) fun token =>
      notToken (now.1.1.symm.trans token)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | isC | isV
    · exact written_live ok only
    · exact absurd (token_none notToken sent (.inr isC)).2 there
    · exact absurd (token_none notToken sent (.inl isV)).2 there

/-! ### Any entry of a history -/

/-- An instruction of the program in a history is one successful call of one of the ten operations. -/
theorem described : EveryCallIsDescribed := by
  intro dep c c' ms signers data calls program step entry
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run recorded accepted =>
    rw [program] at run
    have ran : RanCalling (dispatchRows rows GErr.badOp) c ms signers data dep.progId (commitIx c ms signers post)
        calls := by
      rw [← Lock.dispatch_eq]
      exact ⟨{ serializeTxWithCpi c ms signers data dep.progId cpi with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, recorded⟩
    obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
    have go (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit) (byte : byteArrayRead data 0 = op)
        (exact_ : RanCalling (CheckedDispatch.exactly n one Err.invalidArgument) c ms signers data dep.progId
          (commitIx c ms signers post) calls) (small : n < 2 ^ 64) :
        ∃ d : Attempt dispatch op n, Ran d dep c entry (commitIx c ms signers post) := by
      obtain ⟨count, -⟩ := RanCalling.exactly bounds exact_ small
      let d : Attempt dispatch op n :=
        { c := c, pid := dep.progId, sg := signers, ix := data, metas := ms, cpi := cpi, linked := linked,
          returns := returns, enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, byte⟩,
          policy := policy, unlinked := unlinked }
      have done : dispatch ACC_MEM_LO d.start = .ok () post := run
      refine ⟨d, ⟨post, run, accepted⟩, rfl, rfl, ?_, ?_⟩
      · unfold Attempt.committed
        rw [d.result_of_run done accepted]
      · unfold Attempt.calls
        rw [d.result_of_run done accepted]
        exact congrArg _ recorded.symm
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [OpenRealm.row_eq] at done
      obtain ⟨d, is⟩ := go 0 _ _ h done (by decide)
      exact .inl ⟨d, is⟩
    · rw [Lock.lock_eq] at done
      obtain ⟨d, is⟩ := go 1 _ _ h done (by decide)
      exact .inr (.inl ⟨d, is⟩)
    · rw [Lock.unlock_eq] at done
      obtain ⟨d, is⟩ := go 2 _ _ h done (by decide)
      exact .inr (.inr (.inl ⟨d, is⟩))
    · rw [Propose.row_eq] at done
      obtain ⟨d, is⟩ := go 3 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inl ⟨d, is⟩)))
    · rw [Vote.vote_eq] at done
      obtain ⟨d, is⟩ := go 4 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))
    · rw [Decide.finalize_eq] at done
      obtain ⟨d, is⟩ := go 5 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))
    · rw [Close.escrow_eq] at done
      obtain ⟨d, is⟩ := go 6 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))
    · rw [Vote.record_eq] at done
      obtain ⟨d, is⟩ := go 7 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))
    · rw [Close.proposal_eq] at done
      obtain ⟨d, is⟩ := go 8 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))
    · rw [Decide.veto_eq] at done
      obtain ⟨d, is⟩ := go 9 _ _ h done (by decide)
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨d, is⟩)))))))))

theorem ours_step {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (program : dep.entrypoint = dispatch) (notToken : dep.progId ≠ splTokenProgId)
    (step : EntryStep dep c (.ours ms signers data calls) c') : Step dep.progId signers c c' := by
  have go {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ran : Ran d dep c (.ours ms signers data calls) c')
      (holds : d.ok → d.pid ≠ splTokenProgId → Step d.pid d.sg d.c d.committed) : Step dep.progId signers c c' := by
    obtain ⟨ok, pid, start, stop, same⟩ := ran
    obtain ⟨-, signed, -, -⟩ := TxEntry.ours.inj same
    rw [← pid] at notToken ⊢
    rw [← start, ← stop, signed]
    exact holds ok notToken
  rcases described dep c c' ms signers data calls program step with ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ |
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩
  · exact go ran (openRealm_step d)
  · exact go ran (lock_step d)
  · exact go ran (unlock_step d)
  · exact go ran (propose_step d)
  · exact go ran (vote_step d)
  · exact go ran (finalize_step d)
  · exact go ran (closeEscrow_step d)
  · exact go ran (closeRecord_step d)
  · exact go ran (closeProposal_step d)
  · exact go ran (veto_step d)

/-- Another program changes no record of this one. -/
theorem other_step {dep : Deployment} {c c' : Chain} {p : Pubkey} (notSystem : dep.progId ≠ systemProgId)
    (step : EntryStep dep c (.other p) c') (live : Live dep.progId c) :
    at_ dep.progId c' = at_ dep.progId c ∧ Live dep.progId c' := by
  cases step with
  | other notOurs rules _ =>
    have each (k : Pubkey) : at_ dep.progId c' k = at_ dep.progId c k ∧
        (at_ dep.progId c k ≠ .none → (c'.acctOrEmpty k).lamports ≠ 0) := by
      by_cases mine : (c.acctOrEmpty k).owner = dep.progId
      · cases had : c.accts k with
        | none =>
          simp only [Chain.acctOrEmpty, had] at mine
          exact absurd mine.symm notSystem
        | some a =>
          have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
          rw [old] at mine
          obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => notOurs (same.symm.trans mine)
          have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
          have same : at_ dep.progId c' k = at_ dep.progId c k := by
            unfold at_
            rw [new, old]
            exact look_congr rfl rfl
          refine ⟨same, fun there zero => live k there ?_⟩
          rw [new] at zero
          rw [old]
          have none_ : lam.toNat = 0 := congrArg UInt64.toNat zero
          exact UInt64.toNat_inj.mp (Nat.le_zero.mp (none_ ▸ more))
      · have was : at_ dep.progId c k = .none := look_foreign mine
        refine ⟨?_, fun there => absurd was there⟩
        rw [was]
        by_cases now : (c'.acctOrEmpty k).owner = dep.progId
        · cases get : c'.accts k with
          | none =>
            simp only [Chain.acctOrEmpty, get] at now
            exact absurd now.symm notSystem
          | some a' =>
            have new : c'.acctOrEmpty k = a' := by simp only [Chain.acctOrEmpty, get]
            rw [new] at now
            have zeros := rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) (by
              cases had : c.accts k with
              | none => exact .inl rfl
              | some a =>
                refine .inr ⟨a, rfl, ?_⟩
                simpa only [Chain.acctOrEmpty, had] using mine) get now
            unfold at_
            rw [new]
            by_cases long : 4 ≤ a'.data.size
            · refine look_unused ?_
              unfold byteArrayReadU32
              simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
              rfl
            · exact look_small (by omega)
        · exact look_foreign now
    refine ⟨funext fun k => (each k).1, fun k there => ?_⟩
    rw [(each k).1] at there
    exact (each k).2 there

/-- Removing the accounts without lamports removes no record. -/
theorem reap_step {c : Chain} (live : Live pid c) :
    at_ pid (reapZeroLamportAccounts c) = at_ pid c ∧ Live pid (reapZeroLamportAccounts c) := by
  have each (k : Pubkey) (there : at_ pid c k ≠ .none) :
      (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
    have full := live k there
    cases had : c.accts k with
    | none => exact absurd (by simp only [Chain.acctOrEmpty, had]) full
    | some a =>
      have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
      have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ full⟩
      rw [old]
      simp only [Chain.acctOrEmpty, kept]
  have all : at_ pid (reapZeroLamportAccounts c) = at_ pid c := by
    funext k
    by_cases there : at_ pid c k = .none
    · rw [there]
      cases get : (reapZeroLamportAccounts c).accts k with
      | none =>
        refine look_empty ?_
        simp only [Chain.acctOrEmpty, get]
        rfl
      | some a =>
        have had := (reapZeroLamportAccounts_accts_some.mp get).1
        have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
          simp only [Chain.acctOrEmpty, get, had]
        unfold at_ at there ⊢
        rw [same]
        exact there
    · exact congrArg (look pid) (each k there)
  refine ⟨all, fun k there => ?_⟩
  rw [all] at there
  rw [each k there]
  exact live k there

/-- **The rule for sentences over histories.** What every instruction of the program keeps, and what depends on the
records and on time alone, holds at the end of a history if it held at its start. -/
theorem carry {dep : Deployment} (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (notToken : dep.progId ≠ splTokenProgId) (Inv : (Pubkey → Rec) → Nat → Prop)
    (ours : ∀ c c' signers, Change dep.progId signers c c' → Inv (at_ dep.progId c) c.slot.toNat →
      Inv (at_ dep.progId c') c.slot.toNat)
    (later : ∀ f s s', s ≤ s' → Inv f s → Inv f s') {c c' : Chain} {entries : List TxEntry}
    (path : HistoryPath (EntryStep dep) c entries c') (live : Live dep.progId c)
    (start : Inv (at_ dep.progId c) c.slot.toNat) :
    Live dep.progId c' ∧ Inv (at_ dep.progId c') c'.slot.toNat := by
  induction path with
  | nil => exact ⟨live, start⟩
  | @entry a b _ e _ step _ ih =>
    have slot := step.slot_eq
    cases e with
    | ours ms signers ix calls =>
      obtain ⟨change, after⟩ := ours_step program notToken step live
      exact ih after (slot ▸ ours _ _ _ change start)
    | other p =>
      obtain ⟨same, after⟩ := other_step notSystem step live
      refine ih after ?_
      rw [same, slot]
      exact start
  | @reap a _ _ _ ih =>
    obtain ⟨same, after⟩ := reap_step live
    refine ih after ?_
    rw [same]
    exact start
  | @time a b _ _ slot accts _ ih =>
    have same (k : Pubkey) : b.acctOrEmpty k = a.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    have all : at_ dep.progId b = at_ dep.progId a := funext fun k => congrArg (look dep.progId) (same k)
    refine ih (fun k there => ?_) ?_
    · rw [all] at there
      rw [same k]
      exact live k there
    · rw [all]
      exact later _ _ _ slot start

end Percolator.Governance.Proofs.History
