import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import Percolator.Governance.Audit.Close
import Percolator.Governance.Proofs.LockPromises

/-!
# Proofs of `Governance/Audit/Close.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Close
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit Percolator.Governance.Proofs.Lock

/-- `closes_effect` in the words of the promises. -/
theorem closedTo {op : UInt8} {n : Nat} (d : Attempt dispatch op n) {i j : Fin n} {R S : Type}
    (read : ByteArray → R) (read' : ByteArray → S)
    (all : (∀ {R : Type} (read : ByteArray → R), (d.account i read).Closed) ∧
      d.after.acctOrEmpty (d.key j) =
        { d.c.acctOrEmpty (d.key j) with lamports := (d.after.acctOrEmpty (d.key j)).lamports } ∧
      (d.after.acctOrEmpty (d.key j)).lamports.toNat =
        (d.c.acctOrEmpty (d.key j)).lamports.toNat + (d.c.acctOrEmpty (d.key i)).lamports.toNat ∧
      d.OnlyChanges [d.key i, d.key j] ∧
      (d.c.acctOrEmpty (d.key j)).lamports.toNat + (d.c.acctOrEmpty (d.key i)).lamports.toNat < 2 ^ 64) :
    ClosedTo (d.account i read) (d.account j read') ∧ d.OnlyChanges [(d.account i read).key, (d.account j read').key] :=
  ⟨⟨all.1 read, all.2.1, all.2.2.1⟩, all.2.2.2.1⟩

/-- A handler that only closes makes no call. -/
theorem silent {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β) (target : Fin k)
    (dest : Fin n) {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : (h c.slot).Writable ((h c.slot).targets target)) (writableDest : (h c.slot).Writable dest)
    (separate : (h c.slot).targets target ≠ dest) (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (Handler.entry (fun now => (h now).closes target dest) getClockSlot dupErr) c ms sg ix pid c'
      calls)
    (fits : n < 2 ^ 64 := by decide) : calls = [] := by
  obtain ⟨_, _, first, _⟩ := Handler.ran_closes h target dest safe bound writableTarget writableDest separate bounds ran
    fits
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, _, made⟩ := first
  obtain ⟨_, _, _, _, _, _, _, _, silent, _⟩ := Handler.ran_no_call h safe bound quiet bounds same stack now none
    run fits
  exact made.symm.trans silent

/-! ### Op 7 -/

section Escrow
variable (d : Audit.CloseEscrow)

theorem escrow_safe (now : UInt64) : (emptyEscrow now).toUpdateN.Safe := by dsl_safe emptyEscrow now
theorem escrow_bounded (now : UInt64) : (emptyEscrow now).toUpdateN.Bounded := by dsl_bounded emptyEscrow now

theorem escrow_eq : handleCloseVoteEscrow = exactly 2
    (Handler.entry (fun now => (emptyEscrow now).closes 0 (1 : Fin 2)) getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem escrow_member : ((7 : UInt8), exactly 2
    (Handler.entry (fun now => (emptyEscrow now).closes 0 (1 : Fin 2)) getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← escrow_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _)))))))

theorem signer_iff : ({ signer := true, writable := true } : AccountSpec (Fin 2)).Sat d.inputs 1 ↔
    d.owner.writable ∧ d.owner.signed := by
  refine ⟨fun sat => ⟨sat.writable rfl, of_decide_eq_true (p := d.key 1 ∈ d.sg) (sat.signer rfl)⟩, fun both => ?_⟩
  exact {
    writable := fun _ => both.1
    signer := fun _ => decide_eq_true (p := d.key 1 ∈ d.sg) both.2
    owner := trivial
    minSize := nofun
    magic := nofun
    tag := nofun
    lamports := nofun
    exactSize := nofun }

theorem escrow_meets_iff : d.Meets (emptyEscrow d.c.slot) ↔
    (d.metas.length = 2 ∧ d.Distinct) ∧ (d.owner.signed ∧ d.owner.writable ∧ d.escrow.before.owner = d.owner.key) ∧
    (d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC) ∧
    d.escrow.before.amount = 0 ∧ d.escrow.before.unlockSlot ≤ d.c.slot := by
  have record := d.sat_record 0 { (escrowSpec : AccountSpec (Fin 2)) with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC), errTag := GErr.badMagic } rfl rfl rfl rfl (by decide)
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    have first := record.mp (sat _ (List.Mem.head _))
    have second := (signer_iff d).mp (sat _ (List.Mem.tail _ (List.Mem.head _)))
    dsl_unpack emptyEscrow at read
    dsl_unpack emptyEscrow at computed
    obtain ⟨owner, empty, rfl⟩ := read
    exact ⟨⟨count, distinct⟩, ⟨second.2, second.1, owner⟩, ⟨first.1 rfl, first.2.2⟩, empty, computed⟩
  · rintro ⟨⟨count, distinct⟩, ⟨signed, writable, owner⟩, ⟨writable', isRecord⟩, empty, over⟩
    refine ⟨count, distinct, List.forall_mem_cons.mpr ⟨record.mpr ⟨fun _ => writable', nofun, isRecord⟩,
      List.forall_mem_cons.mpr ⟨(signer_iff d).mpr ⟨writable, signed⟩, nofun⟩⟩, d.escrow.before.unlockSlot, (), ?_, ?_⟩
    · dsl_unpack emptyEscrow
      exact ⟨owner, empty, rfl⟩
    · dsl_unpack emptyEscrow
      exact over

theorem escrow_owned (now : UInt64) (i : Fin 1) :
    ∃ p ∈ (emptyEscrow now).specs, p.1 = (emptyEscrow now).targets i ∧ p.2.owner = .program :=
  ⟨_, List.Mem.head _, rfl, rfl⟩

theorem escrow_apart (now : UInt64) : (emptyEscrow now).targets 0 ≠ 1 := by
  change (0 : Fin 2) ≠ 1
  decide

theorem escrow_whoCan : CloseEscrow.WhoCan := by
  intro d
  constructor
  · intro ok
    obtain ⟨meets, fits⟩ := d.met_closes emptyEscrow 0 1 dispatch_eq escrow_member (escrow_safe _) (escrow_bounded _)
      ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (escrow_apart _)
      (fun _ _ _ => rfl) (escrow_owned _) ok
    obtain ⟨accounts, owner, escrow, empty, over⟩ := (escrow_meets_iff d).mp meets
    exact ⟨accounts, owner, escrow, empty, over, fits⟩
  · intro allowed
    exact d.meets_closes emptyEscrow 0 1 dispatch_eq escrow_member (escrow_safe _) (escrow_bounded _)
      ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (escrow_apart _)
      (fun _ _ _ => rfl) (escrow_owned _) nofun d.opcode.1
      ((escrow_meets_iff d).mpr ⟨allowed.accounts, allowed.owner, allowed.escrow, allowed.empty, allowed.over⟩)
      allowed.fits

theorem escrow_effect : CloseEscrow.Effect := by
  intro d ok
  have allowed := (escrow_whoCan d).mp ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (.of_rows dispatch_eq escrow_member) ok)
  have all := Handler.closes_effect emptyEscrow 0 1 d (escrow_safe _) (escrow_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (escrow_apart _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => allowed.escrow.2.1) ok ran
  obtain ⟨closed, only⟩ := closedTo d (i := 0) (j := 1) VoteEscrow.readBytes id all
  exact ⟨closed, only, silent emptyEscrow 0 1 (escrow_safe _) (escrow_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (escrow_apart _) (fun _ _ _ => rfl) d.fits ran⟩

end Escrow

/-! ### Op 9 -/

section Proposal
variable (d : Audit.CloseProposal)

theorem proposal_safe (now : UInt64) : (failedProposal now).toUpdateN.Safe := by dsl_safe failedProposal now
theorem proposal_bounded (now : UInt64) : (failedProposal now).toUpdateN.Bounded := by
  dsl_bounded failedProposal now

theorem proposal_eq : handleCloseProposal = exactly 3
    (Handler.entry (fun now => (failedProposal now).closes 0 (2 : Fin 3)) getClockSlot GErr.aliased)
    Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem proposal_member : ((9 : UInt8), exactly 3
    (Handler.entry (fun now => (failedProposal now).closes 0 (2 : Fin 3)) getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← proposal_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

theorem receiver_iff : ({ writable := true } : AccountSpec (Fin 3)).Sat d.inputs 2 ↔ d.receiver.writable := by
  refine ⟨fun sat => sat.writable rfl, fun is => ?_⟩
  exact {
    writable := fun _ => is
    signer := nofun
    owner := trivial
    minSize := nofun
    magic := nofun
    tag := nofun
    lamports := nofun
    exactSize := nofun }

theorem proposal_meets_iff : d.Meets (failedProposal d.c.slot) ↔
    (d.metas.length = 3 ∧ d.Distinct) ∧
    (d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC) ∧
    (IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧ d.proposal.before.realm = d.realm.key) ∧
    (d.proposal.before.passed = 0 ∨ d.proposal.before.actionKind = VETO) ∧
    d.proposal.before.votingEndSlot.toNat + d.realm.before.votingPeriodSlots.toNat ≤ d.c.slot.toNat ∧
    d.receiver.writable := by
  have record := d.sat_record 0 { writable := true, owner := .program, minSize := GovProposal.size
                                  exactSize := some GovProposal.size, tag := some (GovProposal.magicOff, GOV_PROP_MAGIC)
                                  errTag := GErr.badMagic } rfl rfl rfl rfl (by decide)
  have either : (d.proposal.before.passed == 0 || d.proposal.before.actionKind == VETO) = true ↔
      (d.proposal.before.passed = 0 ∨ d.proposal.before.actionKind = VETO) := by simp only [Bool.or_eq_true, beq_iff_eq]
  have realmRecord := d.sat_record 1 (realmSpec : AccountSpec (Fin 3)) rfl rfl rfl rfl (by decide)
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    have first := record.mp (sat _ (List.Mem.head _))
    have second := realmRecord.mp (sat _ (List.Mem.tail _ (List.Mem.head _)))
    have third := (receiver_iff d).mp (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    dsl_unpack failedProposal at read
    dsl_unpack failedProposal at computed
    obtain ⟨realm, rfl⟩ := read
    obtain ⟨failed, last, sum, over⟩ := computed
    obtain ⟨rfl, fits⟩ := add_ok sum
    exact ⟨⟨count, distinct⟩, ⟨first.1 rfl, first.2.2⟩, ⟨second.2.2, realm⟩, either.mp failed,
      fits ▸ UInt64.le_iff_toNat_le.mp over, third⟩
  · rintro ⟨⟨count, distinct⟩, ⟨writable, isRecord⟩, ⟨isRealm, realm⟩, failed, over, receiver⟩
    refine ⟨count, distinct, List.forall_mem_cons.mpr ⟨record.mpr ⟨fun _ => writable, nofun, isRecord⟩,
      List.forall_mem_cons.mpr ⟨realmRecord.mpr ⟨nofun, nofun, isRealm⟩,
        List.forall_mem_cons.mpr ⟨(receiver_iff d).mpr receiver, nofun⟩⟩⟩,
      ⟨d.proposal.before.passed == 0 || d.proposal.before.actionKind == VETO, d.proposal.before.votingEndSlot,
        d.realm.before.votingPeriodSlots⟩, (), ?_, ?_⟩
    · dsl_unpack failedProposal
      exact ⟨realm, rfl⟩
    · dsl_unpack failedProposal
      have fits : d.proposal.before.votingEndSlot.toNat + d.realm.before.votingPeriodSlots.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt over (UInt64.toNat_lt _)
      refine ⟨either.mpr failed, _, ite_eq_left fits, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [MathAuto.toNat_add_eq fits]
      exact over

theorem proposal_owned (now : UInt64) (i : Fin 1) :
    ∃ p ∈ (failedProposal now).specs, p.1 = (failedProposal now).targets i ∧ p.2.owner = .program :=
  ⟨_, List.Mem.head _, rfl, rfl⟩

theorem proposal_apart (now : UInt64) : (failedProposal now).targets 0 ≠ 2 := by
  change (0 : Fin 3) ≠ 2
  decide

theorem proposal_whoCan : CloseProposal.WhoCan := by
  intro d
  constructor
  · intro ok
    obtain ⟨meets, fits⟩ := d.met_closes failedProposal 0 2 dispatch_eq proposal_member (proposal_safe _)
      (proposal_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
      ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩ (proposal_apart _) (fun _ _ _ => rfl)
      (proposal_owned _) ok
    obtain ⟨accounts, proposal, realm, failed, over, receiver⟩ := (proposal_meets_iff d).mp meets
    exact ⟨accounts, proposal, realm, failed, over, receiver, fits⟩
  · intro allowed
    exact d.meets_closes failedProposal 0 2 dispatch_eq proposal_member (proposal_safe _) (proposal_bounded _)
      ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
      (proposal_apart _) (fun _ _ _ => rfl) (proposal_owned _) nofun d.opcode.1
      ((proposal_meets_iff d).mpr ⟨allowed.accounts, allowed.proposal, allowed.realm, allowed.failed, allowed.over,
        allowed.receiver⟩) allowed.fits

theorem proposal_effect : CloseProposal.Effect := by
  intro d ok
  have allowed := (proposal_whoCan d).mp ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (.of_rows dispatch_eq proposal_member) ok)
  have all := Handler.closes_effect failedProposal 0 2 d (proposal_safe _) (proposal_bounded _)
    ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩ (proposal_apart _)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => allowed.proposal.2.1) ok ran
  obtain ⟨closed, only⟩ := closedTo d (i := 0) (j := 2) GovProposal.readBytes id all
  exact ⟨closed, only, silent failedProposal 0 2 (proposal_safe _) (proposal_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩ (proposal_apart _) (fun _ _ _ => rfl) d.fits ran⟩

end Proposal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Close."

end Percolator.Governance.Proofs.Close
