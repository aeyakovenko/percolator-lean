import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import Percolator.Governance.Audit.Propose
import Percolator.Governance.Proofs.LockWorks

/-!
# Proofs of `Governance/Audit/Propose.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Propose
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit Percolator.Governance.Proofs.Lock

/-! ### The bytes of a proposal -/

/-- Two bytes are equal if their eight bits are. -/
theorem byte_ext {a b : UInt8} (bits : ∀ i ∈ List.range 8, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt8.toBitVec_inj.mp
  exact BitVec.eq_of_getLsbD_eq fun i small => bits i (List.mem_range.mpr small)

theorem bit_mod (x : BitVec 64) (i : Nat) (h : i < 64) : (x % 4294967296#64)[i] = (decide (i < 32) && x[i]) := by
  rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h]
  simp only [BitVec.getLsbD, BitVec.toNat_umod]
  exact Nat.testBit_mod_two_pow x.toNat 32 i

/-- One bit at a time. -/
scoped macro "bits" : tactic => `(tactic| (
  refine byte_ext ?_
  change ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7], _
  dsl_each simp [BitVec.getLsbD_of_ge, bit_mod]))

theorem byte4 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 4) = (byteArrayReadU64 b off >>> 32).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem byte5 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 5) = (byteArrayReadU64 b off >>> 40).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem byte6 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 6) = (byteArrayReadU64 b off >>> 48).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem open_magic (a t : UInt8) : (openWord a t).toUInt32 = GOV_PROP_MAGIC := by
  apply UInt32.toBitVec_inj.mp
  unfold openWord
  ext i hi
  simp

theorem open_passed (a t : UInt8) : (openWord a t >>> 32).toUInt8 = 0 := by
  unfold openWord
  bits

theorem open_action (a t : UInt8) : (openWord a t >>> 40).toUInt8 = a := by
  unfold openWord
  bits

theorem open_target (a t : UInt8) : (openWord a t >>> 48).toUInt8 = t := by
  unfold openWord
  bits

/-- The words of a new proposal. -/
abbrev proposalWords (a t : UInt8) (realm : Pubkey) (number : UInt64) (target program : Pubkey)
    (value votingEnd supply : UInt64) : Contract.Words :=
  (Writes.put GovProposal.magicOff (openWord a t) <| DslPubkeyQuery.putPubkey GovProposal.realmOff realm <|
    Writes.put GovProposal.proposalIdOff number <| DslPubkeyQuery.putPubkey GovProposal.targetKeyOff target <|
    DslPubkeyQuery.putPubkey GovProposal.receiptProgramOff program <| Writes.put GovProposal.newValueOff value <|
    Writes.put GovProposal.votingEndSlotOff votingEnd <| Writes.put GovProposal.snapshotSupplyOff supply <|
    Writes.put GovProposal.yesVotesOff 0 Writes.nil).words

/-- They are all the fields of a proposal. -/
theorem proposal_all (a : ChainAcct) (size : a.data.size = 144) (kind target : UInt8) (realm : Pubkey)
    (number : UInt64) (key program : Pubkey) (value votingEnd supply : UInt64) :
    GovProposal.readBytes (afterWrites a (proposalWords kind target realm number key program value votingEnd
      supply)) = ⟨GOV_PROP_MAGIC, 0, kind, target, realm, number, key, program, value, votingEnd, supply, 0⟩ := by
  change GovProposal.readBytes (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch
    (patch (patch (patch (patch (patch (patch a.data 0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _)
    88 _) 96 _) 104 _) 112 _) 120 _) 128 _) 136 _) = _
  simp only [GovProposal.readBytes, u32_low, byte4 _ 0, byte5 _ 0, byte6 _ 0, GovProposal.magicOff,
    GovProposal.passedOff, GovProposal.actionKindOff, GovProposal.targetKindOff, GovProposal.realmOff,
    GovProposal.proposalIdOff, GovProposal.targetKeyOff, GovProposal.receiptProgramOff, GovProposal.newValueOff,
    GovProposal.votingEndSlotOff, GovProposal.snapshotSupplyOff, GovProposal.yesVotesOff, UInt64.reduceToNat]
  dsl_read_back
  simp only [open_magic, open_passed, open_action, open_target]

theorem proposal_size (a : ChainAcct) (kind target : UInt8) (realm : Pubkey) (number : UInt64) (key program : Pubkey)
    (value votingEnd supply : UInt64) :
    (afterWrites a (proposalWords kind target realm number key program value votingEnd supply)).size =
      a.data.size := by
  change (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch
    (patch (patch (patch (patch (patch (patch a.data 0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _)
    88 _) 96 _) 104 _) 112 _) 120 _) 128 _) 136 _).size = _
  simp only [patch_size]

/-- A new number for the next proposal of a realm. -/
theorem realm_next (d : ByteArray) (size : d.size = 88) (v : UInt64) :
    GovRealm.readBytes (patch d 48 (u64ToLeBytes v)) = { GovRealm.readBytes d with nextProposalId := v } := by
  simp only [GovRealm.readBytes, u32_low, byte4 _ 0, byte5 _ 0, GovRealm.magicOff, GovRealm.versionOff,
    GovRealm.escAuthBumpOff, GovRealm.mintOff, GovRealm.votingPeriodSlotsOff, GovRealm.nextProposalIdOff,
    GovRealm.escrowVaultOff, UInt64.reduceToNat]
  dsl_read_back

/-! ### The handler -/

theorem propose_safe (now : UInt64) : (proposeHandler now).toUpdateN.Safe := by dsl_safe proposeHandler now
theorem propose_bounded (now : UInt64) : (proposeHandler now).toUpdateN.Bounded := by dsl_bounded proposeHandler now

theorem isKind_iff (kind : UInt8) : kind ≤ VETO ↔ IsKind kind := by
  unfold IsKind
  revert kind
  decide +kernel

theorem row_eq : handleCreateProposal =
    exactly 3 (Handler.entry proposeHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem member : ((3 : UInt8), exactly 3 (Handler.entry proposeHandler getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← row_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-! ### Who can propose -/

theorem small (d : Audit.Propose) (i : Fin 3) : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

theorem mint_iff (d : Audit.Propose) :
    ({ minSize := 82 } : AccountSpec (Fin 3)).Sat d.inputs 2 ↔ 82 ≤ d.mint.old.data.size := by
  have small : d.mint.old.data.size < 2 ^ 64 := small d 2
  have same : (82 : UInt64) ≤ UInt64.ofNat d.mint.old.data.size ↔ 82 ≤ d.mint.old.data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small]
    rfl
  refine ⟨fun sat => same.mp (sat.minSize (by decide)), fun size => ?_⟩
  exact {
    writable := nofun
    signer := nofun
    owner := trivial
    minSize := fun _ => same.mpr size
    magic := nofun
    tag := nofun
    lamports := nofun
    exactSize := nofun }

theorem specs_iff (d : Audit.Propose) :
    (∀ p ∈ (proposeHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC) ∧
      (d.proposal.writable ∧ d.proposal.signed ∧ IsRecord d.proposal.old d.pid GovProposal.size 0) ∧
      82 ≤ d.mint.old.data.size := by
  have realm := d.sat_record 0 { (realmSpec : AccountSpec (Fin 3)) with writable := true } rfl rfl rfl rfl (by decide)
  constructor
  · intro all
    have first := realm.mp (all _ (List.Mem.head _))
    have second := (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mp (all _ (List.Mem.tail _ (List.Mem.head _)))
    exact ⟨⟨first.1 rfl, first.2.2⟩, ⟨second.1 rfl, second.2.1 rfl, second.2.2⟩,
      (mint_iff d).mp (all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨⟨writable, record⟩, ⟨writable', signed, record'⟩, size⟩
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩
    · exact realm.mpr ⟨fun _ => writable, nofun, record⟩
    · exact (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => writable', fun _ => signed, record'⟩
    · exact (mint_iff d).mpr size

/-- What the handler reads. -/
abbrev Read (d : Audit.Propose) : Proposed :=
  ⟨byteArrayRead d.ix 1, byteArrayRead d.ix 2, byteArrayReadU64 d.ix 3, byteArrayReadPubkey d.ix 11,
    byteArrayReadPubkey d.ix 43, d.realm.key, d.realm.before.nextProposalId, d.realm.before.votingPeriodSlots,
    d.mint.old.splSupply⟩

theorem read_iff (d : Audit.Propose) (v : Proposed) : (proposeHandler d.c.slot).read.eval d.inputs = .ok v ↔
    d.realm.before.mint = d.mint.key ∧ 0 < d.mint.old.splSupply ∧ IsKind (byteArrayRead d.ix 1) ∧ Read d = v := by
  rw [← isKind_iff]
  dsl_unpack proposeHandler
  constructor
  · rintro ⟨mint, positive, _, ⟨⟩, known, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, same⟩
    exact ⟨mint, positive, known, same⟩
  · rintro ⟨mint, positive, known, same⟩
    exact ⟨mint, positive, _, rfl, known, _, rfl, _, rfl, _, rfl, same⟩

theorem compute_iff (d : Audit.Propose) (new : Opened) :
    ((proposeHandler d.c.slot).compute (Read d) d.c.slot).eval = .ok new ↔
      (d.c.slot.toNat + d.realm.before.votingPeriodSlots.toNat < 2 ^ 64 ∧
        d.realm.before.nextProposalId.toNat + 1 < 2 ^ 64) ∧
      ⟨d.c.slot + d.realm.before.votingPeriodSlots, d.realm.before.nextProposalId + 1⟩ = new := by
  dsl_unpack proposeHandler
  constructor
  · rintro ⟨_, ends, _, next, rfl⟩
    obtain ⟨rfl, endFits⟩ := add_ok ends
    obtain ⟨rfl, nextFits⟩ := add_ok next
    exact ⟨⟨endFits ▸ UInt64.toNat_lt _, nextFits ▸ UInt64.toNat_lt _⟩, rfl⟩
  · rintro ⟨⟨endFits, nextFits⟩, rfl⟩
    exact ⟨_, ite_eq_left endFits, _, ite_eq_left nextFits, rfl⟩

/-- The conditions, for a call that has the data. -/
theorem meets_iff (d : Audit.Propose) (long : 75 ≤ d.ix.size) : d.Meets (proposeHandler d.c.slot) ↔ d.Allowed := by
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    obtain ⟨mint, positive, kind, rfl⟩ := (read_iff d v).mp read
    obtain ⟨fits, -⟩ := (compute_iff d new).mp computed
    obtain ⟨realm, ⟨writable, signed, record⟩, size⟩ := (specs_iff d).mp sat
    exact ⟨⟨count, distinct⟩, ⟨long, kind⟩, realm, ⟨signed, writable, record⟩, ⟨mint, size, positive⟩, fits⟩
  · rintro ⟨⟨count, distinct⟩, ⟨_, kind⟩, realm, ⟨signed, writable, record⟩, ⟨mint, size, positive⟩, fits⟩
    exact ⟨count, distinct, (specs_iff d).mpr ⟨realm, ⟨writable, signed, record⟩, size⟩, _, _,
      (read_iff d _).mpr ⟨mint, positive, kind, rfl⟩, (compute_iff d _).mpr ⟨fits, rfl⟩⟩

/-- What a successful call wrote. -/
theorem wrote (d : Audit.Propose) (ok : d.ok) : 75 ≤ d.ix.size ∧
    WroteBut d.c d.committed d.pid
      [(d.realm.key, [(48, d.realm.before.nextProposalId + 1)]),
        (d.proposal.key, proposalWords (byteArrayRead d.ix 1) (byteArrayRead d.ix 2) d.realm.key
          d.realm.before.nextProposalId (byteArrayReadPubkey d.ix 11) (byteArrayReadPubkey d.ix 43)
          (byteArrayReadU64 d.ix 3) (d.c.slot + d.realm.before.votingPeriodSlots) d.mint.old.splSupply)] [] ∧
    d.calls = [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq member) ok)
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, after, calls⟩ := ran
  obtain ⟨_, v, new, long, _, _, read, computed, silent, wrote⟩ := Handler.ran_no_call proposeHandler
    (propose_safe _) (propose_bounded _) (fun _ _ _ => rfl) d.fits same stack now none run
  obtain ⟨-, -, -, rfl⟩ := (read_iff d v).mp read
  obtain ⟨-, rfl⟩ := (compute_iff d new).mp computed
  rw [← after] at wrote
  exact ⟨long, .of_agree wrote (fun _ _ => rfl) wrote.slot, calls.symm.trans silent⟩

theorem whoCan : Propose.WhoCan := by
  intro d
  constructor
  · intro ok
    exact (meets_iff d (wrote d ok).1).mp
      (d.met proposeHandler dispatch_eq member (propose_safe _) (propose_bounded _) ok)
  · intro allowed
    exact d.meets proposeHandler dispatch_eq member (propose_safe _) (propose_bounded _) (fun _ _ _ => rfl)
      (fun p listed => List.mem_singleton.mp listed ▸ by decide) allowed.data.1
      ((meets_iff d allowed.data.1).mpr allowed)

theorem effect : Propose.Effect := by
  intro d ok
  obtain ⟨-, writes, silent⟩ := wrote d ok
  have allowed := (whoCan d).mp ok
  have realmLive := allowed.realm.2.1
  have live := allowed.proposal.2.2.1
  have proposal := d.newData ok writes (List.Mem.tail _ (List.Mem.head _)) nofun live GovProposal.readBytes
  have realm := d.newData ok writes (List.Mem.head _) nofun realmLive GovRealm.readBytes
  refine ⟨?_, ?_, d.onlyData ok writes (List.Mem.tail _ (List.Mem.head _)) nofun live _,
    d.onlyData ok writes (List.Mem.head _) nofun realmLive _, d.onlyChanges writes (fun p listed => ?_) nofun, silent⟩
  · exact (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) proposal).trans
      (proposal_all d.proposal.old allowed.proposal.2.2.2.2.1 (byteArrayRead d.ix 1) (byteArrayRead d.ix 2) d.realm.key
        d.realm.before.nextProposalId (byteArrayReadPubkey d.ix 11) (byteArrayReadPubkey d.ix 43)
        (byteArrayReadU64 d.ix 3) (d.c.slot + d.realm.before.votingPeriodSlots) d.mint.old.splSupply)
  · exact (congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) realm).trans
      (realm_next d.realm.old.data allowed.realm.2.2.2.1 (d.realm.before.nextProposalId + 1))
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact List.Mem.head _
    · cases List.mem_singleton.mp listed
      exact List.Mem.tail _ (List.Mem.head _)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Propose."

end Percolator.Governance.Proofs.Propose
