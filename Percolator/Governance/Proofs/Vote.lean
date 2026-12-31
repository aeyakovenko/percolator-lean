import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.TypedRecord
import Percolator.Governance.Audit.Vote
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide

/-!
# Proofs of `Governance/Audit/Vote.lean`
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
svm_record_theorems VoteRecord
end Percolator.GovernanceModule

namespace Percolator.Governance.Proofs.Vote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Math Percolator.GovernanceModule Percolator.Governance.Audit Percolator.Governance.Proofs.Lock
open Percolator.Governance.Proofs.Propose (byte4 byte5 byte6)

/-! ### Op 4 -/

section Vote
variable (d : Audit.Vote)

theorem vote_safe (now : UInt64) : (voteHandler now).toUpdateN.Safe := by dsl_safe voteHandler now
theorem vote_bounded (now : UInt64) : (voteHandler now).toUpdateN.Bounded := by dsl_bounded voteHandler now

theorem vote_eq : handleCastVote =
    exactly 6 (Handler.createEntry voteRecord voteHandler GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem vote_member : ((4 : UInt8), exactly 6 (Handler.createEntry voteRecord voteHandler GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← vote_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem vote_apart (now : UInt64) (i : Fin 2) :
    (voteHandler now).targets i ≠ voteRecord.payer ∧ (voteHandler now).targets i ≠ voteRecord.address.account := by
  match i with
  | 0 => exact ⟨show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 2 by decide⟩
  | 1 => exact ⟨show (1 : Fin 6) ≠ 3 by decide, show (1 : Fin 6) ≠ 2 by decide⟩

theorem seeds_eq : voteRecord.address.flatBytes d.inputs = voteSeeds d.proposal.key d.voter.key :=
  List.append_nil _

/-- What the handler reads. -/
abbrev Read : Voting :=
  ⟨d.proposal.before.proposalId, d.proposal.before.votingEndSlot, d.proposal.before.yesVotes, d.escrow.before.amount,
    d.escrow.before.unlockSlot, d.proposal.key, d.voter.key, d.proposal.before.realm,
    d.realm.before.votingPeriodSlots⟩

theorem vote_read (v : Voting) : (voteHandler d.c.slot).read.eval d.inputs = .ok v ↔
    d.escrow.before.realm = d.proposal.before.realm ∧ d.escrow.before.owner = d.voter.key ∧
      d.proposal.before.realm = d.realm.key ∧ d.proposal.before.passed = 0 ∧ Read d = v := by
  dsl_unpack voteHandler
  exact Iff.rfl

theorem vote_compute (v : Voting) (now slot : UInt64) (new : Cast) :
    ((voteHandler now).compute v slot).eval = .ok new ↔
    slot < v.endSlot ∧ 0 < v.amount ∧ v.yes.toNat + v.amount.toNat < 2 ^ 64 ∧
      slot.toNat + v.period.toNat < 2 ^ 64 ∧ (⟨v.yes + v.amount, slot + v.period⟩ : Cast) = new := by
  dsl_unpack voteHandler
  constructor
  · rintro ⟨before, some, yes, sum, until_, lock, rfl⟩
    obtain ⟨rfl, fits⟩ := add_ok sum
    obtain ⟨rfl, fits'⟩ := add_ok lock
    exact ⟨before, some, fits ▸ UInt64.toNat_lt _, fits' ▸ UInt64.toNat_lt _, rfl⟩
  · rintro ⟨before, some, fits, fits', rfl⟩
    exact ⟨before, some, _, ite_eq_left fits, _, ite_eq_left fits', rfl⟩

theorem vote_specs : (∀ p ∈ (voteHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC) ∧
    (d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC) ∧
    IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC := by
  have proposal := d.sat_record 0 (openProposalSpec : AccountSpec (Fin 6)) rfl rfl rfl rfl (by decide)
  have realm := d.sat_record 5 (realmSpec : AccountSpec (Fin 6)) rfl rfl rfl rfl (by decide)
  have escrow := d.sat_record 1 { (escrowSpec : AccountSpec (Fin 6)) with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC), errTag := GErr.badMagic } rfl rfl rfl rfl (by decide)
  constructor
  · intro all
    have first := proposal.mp (all _ (List.Mem.head _))
    have second := escrow.mp (all _ (List.Mem.tail _ (List.Mem.head _)))
    have third := realm.mp (all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact ⟨⟨first.1 rfl, first.2.2⟩, ⟨second.1 rfl, second.2.2⟩, third.2.2⟩
  · rintro ⟨⟨writable, record⟩, ⟨writable', record'⟩, record''⟩
    exact List.forall_mem_cons.mpr ⟨proposal.mpr ⟨fun _ => writable, nofun, record⟩,
      List.forall_mem_cons.mpr ⟨escrow.mpr ⟨fun _ => writable', nofun, record'⟩,
        List.forall_mem_cons.mpr ⟨realm.mpr ⟨nofun, nofun, record''⟩, nofun⟩⟩⟩

/-- What a vote that succeeds did, besides what it asked for. -/
theorem vote_made (ok : d.ok) : d.Allowed ∧ d.AccountMade (voteHandler d.c.slot) voteRecord (Read d)
    ⟨d.proposal.before.yesVotes + d.escrow.before.amount, d.c.slot + d.realm.before.votingPeriodSlots⟩ := by
  obtain ⟨⟨count, distinct, sat, v, new, read, computed⟩, made⟩ := d.met_create voteHandler dispatch_eq vote_member
    (vote_safe _) (vote_bounded _) (vote_apart _) ok
  obtain ⟨realm, owner, ours, notPassed, rfl⟩ := (vote_read d v).mp read
  obtain ⟨before, some, fits, lock, rfl⟩ := (vote_compute _ d.c.slot _ _).mp computed
  obtain ⟨proposal, escrow, realmRecord⟩ := (vote_specs d).mp sat
  have it := made _ _ read computed
  have address := (d.address_iff voteRecord.owned).mp it.address
  rw [seeds_eq] at address
  exact ⟨⟨⟨count, distinct, it.system⟩, it.signed, proposal, before, notPassed, ⟨realmRecord, ours⟩, lock, escrow,
    ⟨owner, realm⟩, ⟨some, fits⟩, address, it.created.unused⟩, it⟩

theorem vote_onlyIf : Vote.OnlyIf := fun d ok => (vote_made d ok).1

theorem vote_works : Vote.Works := by
  intro d allowed writable pays rent plain plainVoter
  refine d.meets_create voteHandler dispatch_eq vote_member (vote_safe _) (vote_bounded _)
    (fun p listed => List.mem_singleton.mp listed ▸ by decide) d.opcode.1
    ⟨allowed.accounts.1, allowed.accounts.2.1,
      (vote_specs d).mpr ⟨allowed.proposal, allowed.escrow, allowed.realm.1⟩, Read d, _,
      (vote_read d _).mpr ⟨allowed.own.2, allowed.own.1, allowed.realm.2, allowed.notPassed, rfl⟩,
      (vote_compute _ d.c.slot _ _).mpr
        ⟨allowed.isOpen, allowed.coins.1, allowed.coins.2, allowed.lockFits, rfl⟩⟩ ?_
  refine d.can_create ?_ ⟨trivial, trivial, trivial, trivial⟩ allowed.accounts.2.2 ?_ allowed.record.2 writable pays
    plain plainVoter rent
  · rw [seeds_eq]
    exact allowed.record.1
  · exact d.apart_of_distinct allowed.accounts.1 allowed.accounts.2.1 (by decide)

theorem later (a b : UInt64) : maxU64 a b = max a b := by
  change (if b ≤ a then a else b) = if a ≤ b then b else a
  split
  · next le =>
    split
    · next ge => exact UInt64.le_antisymm ge le
    · rfl
  · next lt => exact (ite_eq_left (UInt64.le_of_lt (UInt64.not_le.mp lt))).symm

/-- Only the votes change. -/
theorem counted (d : ByteArray) (size : d.size = 144) (yes : UInt64) :
    GovProposal.readBytes (patch d 136 (u64ToLeBytes yes)) = { GovProposal.readBytes d with yesVotes := yes } := by
  simp only [GovProposal.readBytes, u32_low, byte4 _ 0, byte5 _ 0, byte6 _ 0, GovProposal.magicOff,
    GovProposal.passedOff, GovProposal.actionKindOff, GovProposal.targetKindOff, GovProposal.realmOff,
    GovProposal.proposalIdOff, GovProposal.targetKeyOff, GovProposal.receiptProgramOff, GovProposal.newValueOff,
    GovProposal.votingEndSlotOff, GovProposal.snapshotSupplyOff, GovProposal.yesVotesOff, UInt64.reduceToNat]
  dsl_read_back

/-- Only the end of the lock changes. -/
theorem locked (d : ByteArray) (size : d.size = 88) (slot : UInt64) :
    VoteEscrow.readBytes (patch d 80 (u64ToLeBytes slot)) = { VoteEscrow.readBytes d with unlockSlot := slot } := by
  simp only [VoteEscrow.readBytes, u32_low, VoteEscrow.magicOff, VoteEscrow.realmOff, VoteEscrow.ownerOff,
    VoteEscrow.amountOff, VoteEscrow.unlockSlotOff, UInt64.reduceToNat]
  dsl_read_back

theorem vote_effect : Vote.Effect := by
  intro d ok
  obtain ⟨allowed, made⟩ := vote_made d ok
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created ok made.created id VoteRecord.readBytes
  have writes : WroteBut d.c d.committed d.pid
      [(d.proposal.key, [(136, d.proposal.before.yesVotes + d.escrow.before.amount)]),
        (d.escrow.key,
          [(80, maxU64 d.escrow.before.unlockSlot (d.c.slot + d.realm.before.votingPeriodSlots))])]
      [d.voter.key, d.record.key] := made.wrote
  have apart : ∀ i j : Fin 6, i ≠ j → d.key i ≠ d.key j := fun i j ne =>
    d.apart_of_distinct allowed.accounts.1 allowed.accounts.2.1 ne
  have free : ∀ i : Fin 6, i ≠ 3 → i ≠ 2 → d.key i ∉ [d.voter.key, d.record.key] := fun i voter record listed => by
    rcases List.mem_cons.mp listed with same | listed
    · exact apart i 3 voter same
    · exact apart i 2 record (List.mem_singleton.mp listed)
  have proposal := allowed.proposal.2
  have escrow := allowed.escrow.2
  have first := d.newData ok writes (List.Mem.head _) (free 0 (by decide) (by decide)) proposal.1 GovProposal.readBytes
  have second := d.newData ok writes (List.Mem.tail _ (List.Mem.head _)) (free 1 (by decide) (by decide)) escrow.1
    VoteEscrow.readBytes
  refine ⟨?_, d.onlyData ok writes (List.Mem.head _) (free 0 (by decide) (by decide)) proposal.1 _, ?_,
    d.onlyData ok writes (List.Mem.tail _ (List.Mem.head _)) (free 1 (by decide) (by decide)) escrow.1 _, fresh, stays,
    ?_, ?_, paid, d.onlyChanges writes (fun p listed => ?_) (fun k listed => ?_), made.calls⟩
  · refine (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) first).trans ?_
    exact counted d.proposal.old.data proposal.2.2.1 _
  · refine (congrArg (fun a : ChainAcct => VoteEscrow.readBytes a.data) second).trans ?_
    rw [← later]
    exact locked d.escrow.old.data escrow.2.2.1 _
  · refine (congrArg (fun data => byteArrayReadU32 data 0) bytes).trans ?_
    exact VoteRecord.init_marker _ _ (by decide)
  · exact (congrArg VoteRecord.readBytes bytes).trans (VoteRecord.readBytes_init _ _ (by decide))
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact List.Mem.head _
    · cases List.mem_singleton.mp listed
      exact List.Mem.tail _ (List.Mem.head _)
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · cases List.mem_singleton.mp listed
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

end Vote

/-! ### Op 7 -/

section Record
variable (d : Audit.CloseRecord)

theorem record_safe (now : UInt64) : (endedVote now).toUpdateN.Safe := by dsl_safe endedVote now
theorem record_bounded (now : UInt64) : (endedVote now).toUpdateN.Bounded := by dsl_bounded endedVote now

theorem record_eq : handleCloseVoteRecord = exactly 3
    (Handler.entry (fun now => (endedVote now).closes 0 (2 : Fin 3)) getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem record_member : ((7 : UInt8), exactly 3
    (Handler.entry (fun now => (endedVote now).closes 0 (2 : Fin 3)) getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← record_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _)))))))

theorem oldRecord_iff : (VoteRecord.account { writable := true, errTag := GErr.badMagic } : AccountSpec (Fin 3)).Sat
    d.inputs 0 ↔ d.record.writable ∧ IsRecord d.record.old d.pid VoteRecord.size VoteRecord.marker :=
  (d.sat_record 0 (VoteRecord.account { writable := true, errTag := GErr.badMagic }) (size := VoteRecord.size)
    (marker := VoteRecord.marker) rfl rfl rfl rfl (by decide)).trans
    ⟨fun s => ⟨s.1 rfl, s.2.2⟩, fun s => ⟨fun _ => s.1, nofun, s.2⟩⟩

theorem voter_iff : ({ signer := true, writable := true } : AccountSpec (Fin 3)).Sat d.inputs 2 ↔
    d.voter.writable ∧ d.voter.signed := by
  refine ⟨fun sat => ⟨sat.writable rfl, of_decide_eq_true (p := d.key 2 ∈ d.sg) (sat.signer rfl)⟩, fun both => ?_⟩
  exact {
    writable := fun _ => both.1
    signer := fun _ => decide_eq_true (p := d.key 2 ∈ d.sg) both.2
    owner := trivial
    minSize := nofun
    magic := nofun
    tag := nofun
    lamports := nofun
    exactSize := nofun }

/-- The slot until which one can still vote on the proposal of the record, as the handler finds it. -/
def openUntil : UInt64 :=
  if decide (d.proposal.old.owner = d.pid) && d.proposal.old.lamports != 0 &&
      UInt64.ofNat d.proposal.old.data.size == GovProposal.size then
    if d.proposal.before.magic == GOV_PROP_MAGIC && decide (d.record.before.realm = d.proposal.before.realm) &&
        d.record.before.proposalId == d.proposal.before.proposalId then d.proposal.before.votingEndSlot else 0
  else 0

theorem record_read (v : UInt64) : (endedVote d.c.slot).read.eval d.inputs = .ok v ↔
    d.record.before.proposal = d.proposal.key ∧ d.record.before.voter = d.voter.key ∧ openUntil d = v := by
  have found : ∀ b : Bool, ∀ x : UInt64, (if b then Except.ok x else Except.ok 0 : Except UInt64 UInt64) = .ok v ↔
      (if b then x else 0) = v := fun b x => by
    cases b
    · exact ⟨Except.ok.inj, congrArg _⟩
    · exact ⟨Except.ok.inj, congrArg _⟩
  dsl_unpack endedVote
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨_, same, rest⟩
    cases same
    exact (found _ _).mp rest
  · intro same
    exact ⟨_, rfl, (found _ _).mpr same⟩

theorem over_iff : openUntil d ≤ d.c.slot ↔ ¬ d.StillOpen := by
  have small : d.proposal.old.data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[1]'(Nat.lt_of_lt_of_le (by decide) d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : UInt64.ofNat d.proposal.old.data.size = GovProposal.size ↔
      d.proposal.old.data.size = GovProposal.size.toNat := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' small]
  have zero : (0 : UInt64) ≤ d.c.slot := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  unfold openUntil CloseRecord.StillOpen IsRecord
  split
  · next there =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, sized] at there
    split
    · next same =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at same
      refine ⟨fun le both => UInt64.not_lt.mpr le both.2.2.2, fun shut => UInt64.not_lt.mp fun lt => shut ?_⟩
      exact ⟨⟨there.1.2, there.1.1, there.2, same.1.1⟩, same.1.2.symm, same.2.symm, lt⟩
    · next other =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at other
      exact ⟨fun _ both => other ⟨⟨both.1.2.2.2, both.2.1.symm⟩, both.2.2.1.symm⟩, fun _ => zero⟩
  · next gone =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, sized] at gone
    exact ⟨fun _ both => gone ⟨⟨both.1.2.1, both.1.1⟩, both.1.2.2.1⟩, fun _ => zero⟩

theorem record_meets_iff : d.Meets (endedVote d.c.slot) ↔ (d.metas.length = 3 ∧ d.Distinct) ∧
    (d.record.writable ∧ IsRecord d.record.old d.pid VoteRecord.size VoteRecord.marker) ∧
    (d.voter.signed ∧ d.voter.writable ∧ d.record.before.voter = d.voter.key) ∧
    d.record.before.proposal = d.proposal.key ∧ ¬ d.StillOpen := by
  have compute : ∀ now v slot : UInt64, ((endedVote now).compute v slot).eval = .ok () ↔ v ≤ slot := by
    intro now v slot
    dsl_unpack endedVote
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    have first := (oldRecord_iff d).mp (sat _ (List.Mem.head _))
    have second := (voter_iff d).mp (sat _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨proposal, voter, rfl⟩ := (record_read d v).mp read
    exact ⟨⟨count, distinct⟩, first, ⟨second.2, second.1, voter⟩, proposal,
      (over_iff d).mp ((compute d.c.slot _ _).mp computed)⟩
  · rintro ⟨⟨count, distinct⟩, record, ⟨signed, writable, voter⟩, proposal, over⟩
    exact ⟨count, distinct, List.forall_mem_cons.mpr ⟨(oldRecord_iff d).mpr record,
      List.forall_mem_cons.mpr ⟨(voter_iff d).mpr ⟨writable, signed⟩, nofun⟩⟩, _, (),
      (record_read d _).mpr ⟨proposal, voter, rfl⟩, (compute d.c.slot _ _).mpr ((over_iff d).mpr over)⟩

theorem record_owned (now : UInt64) (i : Fin 1) :
    ∃ p ∈ (endedVote now).specs, p.1 = (endedVote now).targets i ∧ p.2.owner = .program :=
  ⟨_, List.Mem.head _, rfl, rfl⟩

theorem record_apart (now : UInt64) : (endedVote now).targets 0 ≠ 2 := by
  change (0 : Fin 3) ≠ 2
  decide

theorem record_whoCan : CloseRecord.WhoCan := by
  intro d
  constructor
  · intro ok
    obtain ⟨meets, fits⟩ := d.met_closes endedVote 0 2 dispatch_eq record_member (record_safe _) (record_bounded _)
      ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (record_apart _)
      (fun _ _ _ => rfl) (record_owned _) ok
    obtain ⟨accounts, record, voter, proposal, over⟩ := (record_meets_iff d).mp meets
    exact ⟨accounts, record, voter, proposal, over, fits⟩
  · intro allowed
    exact d.meets_closes endedVote 0 2 dispatch_eq record_member (record_safe _) (record_bounded _)
      ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (record_apart _)
      (fun _ _ _ => rfl) (record_owned _) nofun d.opcode.1
      ((record_meets_iff d).mpr ⟨allowed.accounts, allowed.record, allowed.voter, allowed.proposal, allowed.over⟩)
      allowed.fits

theorem record_effect : CloseRecord.Effect := by
  intro d ok
  have allowed := (record_whoCan d).mp ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (.of_rows dispatch_eq record_member) ok)
  have all := Handler.closes_effect endedVote 0 2 d (record_safe _) (record_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (record_apart _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => allowed.record.2.1) ok ran
  obtain ⟨closed, only⟩ := Close.closedTo d (i := 0) (j := 2) VoteRecord.readBytes id all
  exact ⟨closed, only, Close.silent endedVote 0 2 (record_safe _) (record_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (record_apart _) (fun _ _ _ => rfl) d.fits ran⟩

end Record

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Vote."

end Percolator.Governance.Proofs.Vote
