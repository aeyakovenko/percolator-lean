import Percolator.Incentives.Proofs.Shared
import Percolator.Incentives.Audit.CloseCheckpoint

/-!
# Percolator.Incentives.Proofs.CloseCheckpoint

Not yet part of the deployed program: the Incentives module still runs the old handlers.

What a successful op 6 had and did.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

/-! ### Op 6 -/

def CheckpointAllowed (d : CloseCheckpoint) : Prop :=
  let c := d.cfg.before
  let k := d.chk.before
  d.Distinct ∧ d.metas.length = 3 ∧ d.ix.size = 2 ∧ d.owner.signed ∧ d.owner.writable ∧ d.chk.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size ReceiptCheckpoint.marker ∧ k.cfg = d.cfg.key ∧ k.owner = d.owner.key ∧
  claimOpen c k.lastEpoch.toNat < 2 ^ 64 ∧
  claimOpen c k.lastEpoch.toNat ≤ d.c.slot.toNat ∧
  (k.hasClaimed = 1 ∨ k.epochScore = 0 ∨ byteArrayRead d.ix 1 = 1) ∧
  d.owner.old.lamports.toNat + d.chk.old.lamports.toNat < 2 ^ 64

/-- The arithmetic of the handler succeeds exactly when claims for the epoch are open. -/
theorem open_iff (v : ChkView) (slot : UInt64) :
    (do
      let span ← Scalar.mulDiv v.epoch v.len 1
      let start ← Scalar.add v.genesis span
      let end_ ← Scalar.add start v.len
      let open_ ← Scalar.add end_ (v.len >>> 1)
      Scalar.require (open_ <= slot) tooEarly : Scalar Unit).eval = .ok () ↔
      v.genesis.toNat + (v.epoch.toNat + 1) * v.len.toNat + v.len.toNat / 2 < 2 ^ 64 ∧
      v.genesis.toNat + (v.epoch.toNat + 1) * v.len.toNat + v.len.toNat / 2 ≤ slot.toNat := by
  have half : (v.len >>> 1).toNat = v.len.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have sum : v.genesis.toNat + (v.epoch.toNat + 1) * v.len.toNat + v.len.toNat / 2 =
      v.genesis.toNat + v.epoch.toNat * v.len.toNat + v.len.toNat + v.len.toNat / 2 := by
    rw [Nat.add_one_mul]
    omega
  have slotBound := UInt64.toNat_lt slot
  rw [sum]
  simp only [Scalar.eval_ok_bind, mulOne_ok, add_ok, Scalar.eval_ok_require, decide_eq_true_eq,
    UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, _, ⟨h4, rfl⟩, le⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1] at h2
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3, half] at h4
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, half, Nat.mod_eq_of_lt h4] at le
    exact ⟨h4, le⟩
  · rintro ⟨fits, le⟩
    have h1 : v.epoch.toNat * v.len.toNat < 2 ^ 64 := by omega
    have h2 : v.genesis.toNat + v.epoch.toNat * v.len.toNat < 2 ^ 64 := by omega
    have h3 : v.genesis.toNat + v.epoch.toNat * v.len.toNat + v.len.toNat < 2 ^ 64 := by omega
    have a1 : (UInt64.ofNat (v.epoch.toNat * v.len.toNat)).toNat = v.epoch.toNat * v.len.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1]
    have a2 : (v.genesis + UInt64.ofNat (v.epoch.toNat * v.len.toNat)).toNat =
        v.genesis.toNat + v.epoch.toNat * v.len.toNat := by
      rw [UInt64.toNat_add, a1, Nat.mod_eq_of_lt h2]
    have a3 : (v.genesis + UInt64.ofNat (v.epoch.toNat * v.len.toNat) + v.len).toNat =
        v.genesis.toNat + v.epoch.toNat * v.len.toNat + v.len.toNat := by
      rw [UInt64.toNat_add, a2, Nat.mod_eq_of_lt h3]
    refine ⟨_, ⟨h1, rfl⟩, _, ⟨by rw [a1]; exact h2, rfl⟩, _, ⟨by rw [a2]; exact h3, rfl⟩, _,
      ⟨by rw [a3, half]; exact fits, rfl⟩, ?_⟩
    rw [UInt64.toNat_add, a3, half, Nat.mod_eq_of_lt fits]
    exact le

theorem checkpointEntry_eq : closeCheckpointEntry =
    CheckedDispatch.exactly 3 (Handler.entry closeCheckpoint getClockSlot 1) Err.invalidArgument := rfl

theorem checkpoint_safe (now : UInt64) : (closeCheckpointBase now).toUpdateN.Safe := by
  refine (closeCheckpointBase now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => ReceiptCheckpoint.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.tail _ (List.Mem.head _))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem checkpoint_bounded (now : UInt64) : (closeCheckpointBase now).toUpdateN.Bounded := by
  refine (closeCheckpointBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [closeCheckpointBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 160 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
  · have chkSize : UInt64.ofNat (x.acct CloseChk.chk).data.size = 160 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 160 rfl
    have cfgSize : UInt64.ofNat (x.acct CloseChk.cfg).data.size = 208 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).exactSize 208 rfl
    change 2 ≤ x.ix.size at long
    simp only [closeCheckpointBase]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseChk.chk).data.size).toNat
         rw [chkSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseChk.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 2 by decide) long

theorem chk_record_size (d : CloseCheckpoint) (i : Fin CloseChk.count) (n : UInt64)
    (held : UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = n) :
    (d.c.acctOrEmpty (d.key i)).data.size = n.toNat := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have := congrArg UInt64.toNat held
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this

theorem distinct_three (d : CloseCheckpoint) (three : d.metas.length = 3)
    (a : d.key CloseChk.cfg ≠ d.key CloseChk.chk) (b : d.key CloseChk.cfg ≠ d.key CloseChk.owner)
    (c : d.key CloseChk.chk ≠ d.key CloseChk.owner) : d.Distinct := by
  unfold Attempt.Distinct
  match m : d.metas, three with
  | [x, y, z], _ =>
    simp only [Attempt.key, CloseChk.cfg, CloseChk.chk, CloseChk.owner, m] at a b c
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨a, b⟩, c⟩

theorem keys_of_distinct (d : CloseCheckpoint) (three : d.metas.length = 3) (distinct : d.Distinct) :
    d.key CloseChk.cfg ≠ d.key CloseChk.chk ∧ d.key CloseChk.cfg ≠ d.key CloseChk.owner ∧
      d.key CloseChk.chk ≠ d.key CloseChk.owner := by
  unfold Attempt.Distinct at distinct
  match m : d.metas, three with
  | [x, y, z], _ =>
    rw [m] at distinct
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true] at distinct
    simp only [Attempt.key, CloseChk.cfg, CloseChk.chk, CloseChk.owner, m]
    exact ⟨distinct.1.1, distinct.1.2, distinct.2⟩

def CheckpointEffect (d : CloseCheckpoint) : Prop :=
  d.chk.Closed ∧ d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.chk.old.lamports.toNat ∧
  d.owner.new = { d.owner.old with lamports := d.owner.new.lamports } ∧
  d.OnlyChanges [d.chk.key, d.owner.key]

theorem checkpoint_both (d : CloseCheckpoint) (h : d.ok) : CheckpointAllowed d ∧ CheckpointEffect d := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((6 : UInt8), closeCheckpointEntry) ∈ rows) h
  rw [checkpointEntry_eq] at ran
  obtain ⟨three, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨c₁, count, first, shut⟩ := Handler.ran_closes closeCheckpointBase 0 CloseChk.owner
    (checkpoint_safe d.c.slot) (checkpoint_bounded d.c.slot) ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    ⟨_, List.Mem.head _, rfl, rfl⟩ (by
      change (1 : Fin 3) ≠ 2
      decide) d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨_, v, _, b, _, _, saw, sat, read, computed, _, slots, _⟩ := Handler.ran closeCheckpointBase
    (checkpoint_safe d.c.slot) (checkpoint_bounded d.c.slot) d.fits first (show 3 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have ownerSat := sat _ (List.Mem.head _)
  have chkSat := sat _ (List.Mem.tail _ (List.Mem.head _))
  have cfgSat := sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have data (i : Fin CloseChk.count) := show (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex CloseChk.count count) CloseChk.count).acct i = d.c.acctOrEmpty (d.key i) by
    rw [saw.acct, ← key]
  have chkSize : (d.c.acctOrEmpty (d.key CloseChk.chk)).data.size = 160 := by
    refine chk_record_size d _ 160 ?_
    have h' := chkSat.exactSize 160 rfl
    rwa [saw.acct, ← key] at h'
  have cfgSize : (d.c.acctOrEmpty (d.key CloseChk.cfg)).data.size = 208 := by
    refine chk_record_size d _ 208 ?_
    have h' := cfgSat.exactSize 208 rfl
    rwa [saw.acct, ← key] at h'
  have record (i : Fin CloseChk.count) {spec : AccountSpec (Fin CloseChk.count)}
      (s : spec.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex CloseChk.count count)
        CloseChk.count) i) (program : spec.owner = .program) :
      (d.c.acctOrEmpty (d.key i)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key i)).owner = d.pid := by
    obtain ⟨a, get, _, owner, lamports⟩ := saw.account s program
    have is : d.c.acctOrEmpty (d.key i) = a := by
      rw [key]
      simp only [Chain.acctOrEmpty, get]
    rw [is]
    exact ⟨lamports, owner⟩
  have chkRecord : IsRecord d.chk.old d.pid ReceiptCheckpoint.size ReceiptCheckpoint.marker := by
    refine ⟨(record _ chkSat rfl).1, (record _ chkSat rfl).2, chkSize, ?_⟩
    have t := chkSat.tag 0 ReceiptCheckpoint.marker rfl
    rwa [data] at t
  have cfgRecord : IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker := by
    refine ⟨(record _ cfgSat rfl).1, (record _ cfgSat rfl).2, cfgSize, ?_⟩
    have t := cfgSat.tag 0 IncentiveConfig.marker rfl
    rwa [data] at t
  simp only [closeCheckpointBase, query_bind, query_pure] at read
  obtain ⟨len, hlen, _, long, s1, hs1, _, c1, s2, hs2, _, c2, claimed, hclaimed, score, hscore, forfeit, hforfeit,
    _, c3, g, hg, l, hl, e, he, hv⟩ := read
  have two : d.ix.size = 2 := by
    have l' : UInt64.ofNat d.ix.size = len := by
      injection hlen with q
    have small : d.ix.size < 2 ^ 64 := by
      have := d.fits.2.2
      omega
    have := congrArg UInt64.toNat (l'.trans (eq_of_beq (check_true long)))
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  have cfgIs : d.chk.before.cfg = d.cfg.key := by
    have b1 := check_true c1
    injection hs1 with q
    rw [b1] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey _ 8 = (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex CloseChk.count count) CloseChk.count).key CloseChk.cfg at q'
    rw [data, ← key] at q'
    exact q'
  have ownerIs : d.chk.before.owner = d.owner.key := by
    have b2 := check_true c2
    injection hs2 with q
    rw [b2] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey _ 104 = (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex CloseChk.count count) CloseChk.count).key CloseChk.owner at q'
    rw [data, ← key] at q'
    exact q'
  have cl : claimed = d.chk.before.hasClaimed := by
    injection hclaimed with q
    rw [← q]
    change byteArrayRead _ 4 = byteArrayRead _ 4
    rw [data]
    rfl
  have sc : score = d.chk.before.epochScore := by
    injection hscore with q
    rw [← q]
    change byteArrayReadU64 _ 152 = byteArrayReadU64 _ 152
    rw [data]
    rfl
  have ff : forfeit = byteArrayRead d.ix 1 := by
    injection hforfeit with q
    rw [← q, saw.data]
    rfl
  have allowed : d.chk.before.hasClaimed = 1 ∨ d.chk.before.epochScore = 0 ∨ byteArrayRead d.ix 1 = 1 := by
    have b3 := check_true c3
    simp only [Bool.or_eq_true, beq_iff_eq] at b3
    rw [cl, sc, ff] at b3
    exact or_assoc.mp b3
  have vIs : v = ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.chk.before.lastEpoch⟩ := by
    rw [← hv]
    have a1 : g = d.cfg.before.genesisSlot := by
      injection hg with q
      rw [← q]
      change byteArrayReadU64 _ 136 = byteArrayReadU64 _ 136
      rw [data]
      rfl
    have a2 : l = d.cfg.before.epochLenSlots := by
      injection hl with q
      rw [← q]
      change byteArrayReadU64 _ 128 = byteArrayReadU64 _ 128
      rw [data]
      rfl
    have a3 : e = d.chk.before.lastEpoch := by
      injection he with q
      rw [← q]
      change byteArrayReadU64 _ 136 = byteArrayReadU64 _ 136
      rw [data]
      rfl
    rw [a1, a2, a3]
  have opened := (open_iff v d.c.slot).mp computed
  rw [vIs] at opened
  have slotsKey (i j : Fin CloseChk.count) (ne : i.val ≠ j.val) : d.key i ≠ d.key j := by
    intro same
    refine ne ?_
    have hi : d.key i = b.key (prefixIndex CloseChk.count count i) := rfl
    have hj : d.key j = b.key (prefixIndex CloseChk.count count j) := rfl
    have ni := (slots i).1
    have nj := (slots j).1
    exact txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex CloseChk.count count i).isLt
      (prefixIndex CloseChk.count count j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) (hi.symm.trans (same.trans hj))
  have distinct := distinct_three d three (slotsKey _ _ (show 0 ≠ 1 by decide))
    (slotsKey _ _ (show 0 ≠ 2 by decide)) (slotsKey _ _ (show 1 ≠ 2 by decide))
  obtain ⟨closed, paid, sum, only, room⟩ := Handler.closes_effect closeCheckpointBase 0 CloseChk.owner
    d (checkpoint_safe d.c.slot) (checkpoint_bounded d.c.slot) ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    ⟨_, List.Mem.head _, rfl, rfl⟩ (by
      change (1 : Fin 3) ≠ 2
      decide) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => chkRecord.1) h ran (show 3 < 2 ^ 64 by decide)
  refine ⟨⟨distinct, three, two, ?_, ?_, ?_, cfgRecord, chkRecord, cfgIs, ownerIs, opened.1, opened.2, allowed, room⟩,
    closed _, sum, paid, only⟩
  · change d.key CloseChk.owner ∈ d.sg
    rw [key]
    have s := ownerSat.signer rfl
    rw [saw.signer] at s
    exact of_decide_eq_true s
  · change metaIsWritable d.metas (d.key CloseChk.owner) = true
    rw [key, ← saw.writable]
    exact ownerSat.writable rfl
  · change metaIsWritable d.metas (d.key CloseChk.chk) = true
    rw [key, ← saw.writable]
    exact chkSat.writable rfl

end Percolator.Incentives
