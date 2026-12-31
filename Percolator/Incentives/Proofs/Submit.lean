import LeanSVM.Verify.HandlerMeets
import Percolator.Incentives.Audit.Submit
import Percolator.Incentives.Proofs.Records
import Percolator.Incentives.Proofs.Shared
import Percolator.Incentives.Proofs.OpenCheckpoint

/-!
# Percolator.Incentives.Proofs.Submit

The handler of op 2 in the words of its audit: what it checks, reads and calculates.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite

theorem submitEntry_eq : submitEntry =
    CheckedDispatch.exactly 6 (Handler.entry submit getClockSlot 1) Err.invalidArgument := rfl

theorem submit_safe (now : UInt64) : (submit now).toUpdateN.Safe := by
  refine (submit now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then EpochPool.account { writable := true }
      else ReceiptCheckpoint.account { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (List.Mem.head _)
    | 1, 0 => exact .inr (List.Mem.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => EpochPool.set_inside _ f hf
    | 1 => exact fun f hf => ReceiptCheckpoint.set_inside _ f hf

theorem submit_bounded (now : UInt64) : (submit now).toUpdateN.Bounded := by
  refine (submit now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [submit, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 168 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 104 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 160 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct SubmitAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have targetSize : UInt64.ofNat (x.acct SubmitAcc.target).data.size = 168 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 168 rfl
    have poolSize : UInt64.ofNat (x.acct SubmitAcc.pool).data.size = 104 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).exactSize 104 rfl
    have chkSize : UInt64.ofNat (x.acct SubmitAcc.chk).data.size = 160 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))).exactSize 160 rfl
    have receiptSize : 128 ≤ (UInt64.ofNat (x.acct SubmitAcc.receipt).data.size).toNat :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))).minSize
        (show (128 : UInt64) > 0 by decide)
    change 2 ≤ x.ix.size at long
    simp only [submit, receiptFits]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct SubmitAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct SubmitAcc.target).data.size).toNat
         rw [targetSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct SubmitAcc.pool).data.size).toNat
         rw [poolSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct SubmitAcc.chk).data.size).toNat
         rw [chkSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct SubmitAcc.receipt).data.size).toNat
         exact Nat.le_trans (by decide) receiptSize)
      | exact Nat.le_trans (show _ ≤ 2 by decide) long

theorem submit_receipt_small (d : Submit) : d.receipt.old.data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[SubmitAcc.receipt.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
    (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

theorem submit_specs_iff (d : Submit) : (∀ p ∈ (submit d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧
    IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker ∧
    (d.pool.writable ∧ IsRecord d.pool.old d.pid EpochPool.size EpochPool.marker) ∧
    (d.chk.writable ∧ IsRecord d.chk.old d.pid ReceiptCheckpoint.size ReceiptCheckpoint.marker) ∧
    128 ≤ d.receipt.old.data.size ∧ d.owner.signed := by
  have long := receipt_sat_iff d.inputs SubmitAcc.receipt (submit_receipt_small d)
  spec_facts [submit, IncentiveConfig.account, IncentiveConfig.accountOf, IncentiveTarget.account,
    IncentiveTarget.accountOf, EpochPool.account, EpochPool.accountOf, ReceiptCheckpoint.account,
    ReceiptCheckpoint.accountOf]
  rw [long]
  exact Iff.rfl

def submitView (d : Submit) : SubmitView :=
  let c := d.cfg.before
  let p := d.pool.before
  let k := d.chk.before
  ⟨c.genesisSlot, c.epochLenSlots, p.epoch, p.epochMintCap, p.totalScore, k.hasClaimed,
    decide (k.owner = d.owner.key), k.lastEpoch, k.lastCountedSlot, k.epochScore, d.target.before.targetKind,
    byteArrayReadU64 d.receipt.old.data 72, byteArrayReadU64 d.receipt.old.data 8,
    byteArrayReadU64 d.receipt.old.data 88, byteArrayReadU64 d.receipt.old.data 112,
    byteArrayReadU64 d.receipt.old.data 96, byteArrayReadU64 d.receipt.old.data 104, byteArrayRead d.ix 1,
    d.owner.key⟩

theorem submit_reads_iff (d : Submit) (v : SubmitView) : (submit d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 2 ∧ d.target.before.cfg = d.cfg.key ∧ d.target.before.targetKind.toNat ≤ 2 ∧
    d.receipt.old.owner = d.target.before.receiptProgram ∧ d.receipt.old.lamports ≠ 0 ∧
    d.receipt.old.data.size = (if d.target.before.targetKind = 0 then 152 else 128) ∧
    byteArrayReadU32 d.receipt.old.data 0 =
      (if d.target.before.targetKind = 0 then 0x524C5650 else 0x52534E49) ∧
    d.paper.target = d.target.before.targetKey ∧ d.owner.key = d.paper.owner ∧
    d.pool.before.cfg = d.cfg.key ∧ d.pool.before.target = d.target.key ∧ d.chk.before.cfg = d.cfg.key ∧
    d.chk.before.target = d.target.key ∧ d.chk.before.receiptKey = d.receipt.key ∧ submitView d = v := by
  have small := submit_receipt_small d
  have kindLe : d.target.before.targetKind ≤ 2 ↔ d.target.before.targetKind.toNat ≤ 2 := UInt8.le_iff_toNat_le
  have length (n : UInt64) : UInt64.ofNat d.receipt.old.data.size = n ↔ d.receipt.old.data.size = n.toNat := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have sized : (size (l := 2) SubmitAcc.receipt).eval d.inputs = .ok (UInt64.ofNat d.receipt.old.data.size) := rfl
  have forfeit : (argByteAt (ι := Fin SubmitAcc.count) (l := 2) 1).eval d.inputs = .ok (byteArrayRead d.ix 1) := rfl
  simp only [submit, receiptFits]
  query_ok [IncentiveTarget.q.cfg, IncentiveTarget.q.receiptProgram, IncentiveTarget.q.targetKey,
    IncentiveTarget.eval_q.targetKind, EpochPool.q.cfg, EpochPool.q.target, ReceiptCheckpoint.q.cfg,
    ReceiptCheckpoint.q.target, ReceiptCheckpoint.q.receiptKey, ReceiptCheckpoint.q.owner,
    IncentiveConfig.eval_q.genesisSlot, IncentiveConfig.eval_q.epochLenSlots, EpochPool.eval_q.epoch,
    EpochPool.eval_q.epochMintCap, EpochPool.eval_q.totalScore, ReceiptCheckpoint.eval_q.hasClaimed,
    ReceiptCheckpoint.eval_q.lastEpoch, ReceiptCheckpoint.eval_q.lastCountedSlot,
    ReceiptCheckpoint.eval_q.epochScore, readKey, sized, forfeit]
  by_cases vault : d.target.before.targetKind = 0
  all_goals
    have vault' : ((IncentiveTarget.readBytes (d.inputs.acct SubmitAcc.target).data).targetKind = 0) ↔
        d.target.before.targetKind = 0 := Iff.rfl
    simp only [vault', vault, ↓reduceIte, Submit.paper, receiptOf, decide_eq_true_eq]
  · constructor
    · rintro ⟨len, ⟨cfg, _, owner, live, long, magic, target, signer⟩, pc, pt, kc, kt, kr, out⟩
      exact ⟨len, cfg, by decide, owner, live, (length 152).mp long, magic, target, signer.symm, pc, pt, kc, kt, kr,
        out⟩
    · rintro ⟨len, cfg, _, owner, live, long, magic, target, signer, pc, pt, kc, kt, kr, out⟩
      refine ⟨len, ⟨cfg, ?_, owner, live, (length 152).mpr long, magic, target, signer.symm⟩, pc, pt, kc, kt, kr,
        out⟩
      change d.target.before.targetKind ≤ 2
      rw [vault]
      decide
  · constructor
    · rintro ⟨len, ⟨cfg, kind, owner, live, long, magic, target, signer⟩, pc, pt, kc, kt, kr, out⟩
      exact ⟨len, cfg, kindLe.mp kind, owner, live, (length 128).mp long, magic, target, signer.symm, pc, pt, kc, kt,
        kr, out⟩
    · rintro ⟨len, cfg, kind, owner, live, long, magic, target, signer, pc, pt, kc, kt, kr, out⟩
      exact ⟨len, ⟨cfg, kindLe.mpr kind, owner, live, (length 128).mpr long, magic, target, signer.symm⟩, pc, pt, kc,
        kt, kr, out⟩

/-! ### The calculation -/

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

private theorem mulDiv_eq_ok {a b k c : UInt64} : (Scalar.mulDiv a b k).eval = .ok c ↔
    k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat / k.toNat) := by
  change (if k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / k.toNat)) else Except.error _) = .ok c ↔ _
  split
  · rename_i h
    simp [h.1, h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨p.1, p.2.1⟩)

theorem later_toNat (a b : UInt64) : (later a b).toNat = max a.toNat b.toNat := by
  unfold later
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact (Nat.max_eq_right (UInt64.le_iff_toNat_le.mp h)).symm
  · rw [ite_eq_right h]
    exact (Nat.max_eq_left (Nat.le_of_not_le fun g => h (UInt64.le_iff_toNat_le.mpr g))).symm

theorem earlier_toNat (a b : UInt64) : (earlier a b).toNat = min a.toNat b.toNat := by
  unfold earlier
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
  · rw [ite_eq_right h]
    exact (Nat.min_eq_right (Nat.le_of_not_le fun g => h (UInt64.le_iff_toNat_le.mpr g))).symm

theorem since_toNat (a b : UInt64) : (since a b).toNat = b.toNat - a.toNat := by
  unfold since
  by_cases h : a ≤ b
  · rw [ite_eq_left h, UInt64.toNat_sub_of_le _ _ h]
  · rw [ite_eq_right h]
    have : b.toNat ≤ a.toNat := Nat.le_of_not_le fun g => h (UInt64.le_iff_toNat_le.mpr g)
    change 0 = _
    omega

/-- The shares that the handler takes from the receipt, by its kind. -/
def shares (d : Submit) : UInt64 :=
  if d.target.before.targetKind == 0 then byteArrayReadU64 d.receipt.old.data 72
  else byteArrayReadU64 d.receipt.old.data 8

theorem shares_toNat (d : Submit) : (shares d).toNat = d.paper.shares := by
  unfold shares Submit.paper receiptOf
  by_cases h : d.target.before.targetKind = 0
  · simp [h]
  · simp [h]

/-- The slot of asking that the handler takes from the receipt, by its kind. -/
def asked (d : Submit) : UInt64 :=
  if d.target.before.targetKind == 0 then byteArrayReadU64 d.receipt.old.data 112
  else byteArrayReadU64 d.receipt.old.data 96

theorem asked_toNat (d : Submit) : (asked d).toNat = d.paper.asked := by
  unfold asked Submit.paper receiptOf
  by_cases h : d.target.before.targetKind = 0
  · simp [h]
  · simp [h]

theorem submit_keepsEarned : Submit.KeepsEarned := fun _ _ => Nat.le_add_right _ _

theorem added_le (d : Submit) : d.added ≤ d.points d.paper.shares (d.«to» - d.«from») := by
  unfold Submit.added Submit.points
  have split : (d.cut - d.«from») + (d.«to» - d.cut) ≤ d.«to» - d.«from» := by
    unfold Submit.cut
    omega
  by_cases len : d.cfg.before.epochLenSlots.toNat = 0
  · simp [len]
  refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero len)).mpr ?_
  rw [Nat.add_mul]
  refine Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) ?_
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ split

theorem submit_nothingAfterAsking : Submit.NothingAfterAsking := fun d _ all => by
  unfold Submit.added Submit.points
  rw [Nat.sub_eq_zero_of_le all, Nat.zero_mul, Nat.zero_div, Nat.add_zero]

theorem added_small (d : Submit) (len : 0 < d.cfg.before.epochLenSlots.toNat)
    (_ : epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) < 2 ^ 64) : d.added < 2 ^ 64 := by
  have span : d.«to» - d.«from» ≤ d.cfg.before.epochLenSlots.toNat := by
    have next : epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) =
        epochStart d.cfg.before d.pool.before.epoch.toNat + d.cfg.before.epochLenSlots.toNat := by
      unfold epochStart
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have low : epochStart d.cfg.before d.pool.before.epoch.toNat ≤ d.«from» :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have high : d.«to» ≤ epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) := Nat.min_le_right _ _
    omega
  have le : d.added ≤ d.paper.shares := by
    refine Nat.le_trans (added_le d) ?_
    have := Nat.div_le_div_right (c := d.cfg.before.epochLenSlots.toNat)
      (Nat.mul_le_mul_left d.paper.shares span)
    rwa [Nat.mul_div_cancel _ len] at this
  have : d.paper.shares < 2 ^ 64 := by
    rw [← shares_toNat]
    exact (shares d).toNat_lt
  omega

/-- What the score of the checkpoint was, for this epoch. -/
def scoreBefore (d : Submit) : Nat := if d.fresh then 0 else d.chk.before.epochScore.toNat

/-- What the calculation of op 2 gives. -/
def submitOut (d : Submit) : SubmitOut :=
  ⟨UInt64.ofNat (d.pool.before.totalScore.toNat + d.added), UInt64.ofNat (scoreBefore d + d.added),
    if 0 < d.added then UInt64.ofNat d.to else d.chk.before.lastCountedSlot⟩

/-- What the handler's calculation asks. -/
theorem submit_computed_iff (d : Submit) (out : SubmitOut) :
    ((submit d.c.slot).compute (submitView d) d.c.slot).eval = .ok out ↔
    0 < d.cfg.before.epochLenSlots.toNat ∧ 0 < d.pool.before.epochMintCap.toNat ∧
    claimOpen d.cfg.before d.pool.before.epoch.toNat < 2 ^ 64 ∧
    d.c.slot.toNat < claimOpen d.cfg.before d.pool.before.epoch.toNat ∧
    d.chk.before.lastEpoch ≤ d.pool.before.epoch ∧
    d.pool.before.totalScore.toNat + d.added < 2 ^ 64 ∧
    (d.fresh ∨ (d.chk.before.hasClaimed = 0 ∧ d.chk.before.owner = d.owner.key)) ∧
    (¬ d.fresh ∨ d.chk.before.hasClaimed ≠ 0 ∨ d.chk.before.epochScore = 0 ∨
      (d.chk.before.owner = d.owner.key ∧ byteArrayRead d.ix 1 = 1)) ∧
    scoreBefore d + d.added < 2 ^ 64 ∧ out = submitOut d := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have zero : (0 : UInt64).toNat = 0 := rfl
  have one : (1 : UInt64).toNat = 1 := rfl
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have half : (d.cfg.before.epochLenSlots >>> 1).toNat = d.cfg.before.epochLenSlots.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have opens : claimOpen d.cfg.before d.pool.before.epoch.toNat =
      d.cfg.before.genesisSlot.toNat + d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat +
      d.cfg.before.epochLenSlots.toNat + d.cfg.before.epochLenSlots.toNat / 2 := by
    unfold claimOpen epochStart
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have nextStart : epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) =
      d.cfg.before.genesisSlot.toNat + d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat +
      d.cfg.before.epochLenSlots.toNat := by
    unfold epochStart
    rw [Nat.add_mul, Nat.one_mul]
    omega
  -- what the handler computes, when the schedule fits
  have values (fits : claimOpen d.cfg.before d.pool.before.epoch.toNat < 2 ^ 64)
      (len : 0 < d.cfg.before.epochLenSlots.toNat) (span start end_ : UInt64)
      (s : span = UInt64.ofNat (d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat))
      (a : start = d.cfg.before.genesisSlot + span) (b : end_ = start + d.cfg.before.epochLenSlots) :
      start.toNat = epochStart d.cfg.before d.pool.before.epoch.toNat ∧
      end_.toNat = epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) ∧
      (later (later (byteArrayReadU64 d.receipt.old.data 104) start) d.chk.before.lastCountedSlot).toNat = d.from ∧
      (earlier d.c.slot end_).toNat = d.to ∧
      (shares d).toNat * (since (later (later (byteArrayReadU64 d.receipt.old.data 104) start)
          d.chk.before.lastCountedSlot)
        (earlier (later (later (later (byteArrayReadU64 d.receipt.old.data 104) start) d.chk.before.lastCountedSlot)
          (asked d)) (earlier d.c.slot end_))).toNat / d.cfg.before.epochLenSlots.toNat =
        d.points d.paper.shares (d.cut - d.«from») ∧
      (since (byteArrayReadU64 d.receipt.old.data 88) (shares d)).toNat *
        (since (earlier (later (later (later (byteArrayReadU64 d.receipt.old.data 104) start)
            d.chk.before.lastCountedSlot) (asked d)) (earlier d.c.slot end_))
          (earlier d.c.slot end_)).toNat / d.cfg.before.epochLenSlots.toNat =
        d.points (d.paper.shares - d.paper.queued) (d.«to» - d.cut) := by
    have spanNat : span.toNat = d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat := by
      rw [s]
      exact nat _ (by omega)
    have startNat : start.toNat = d.cfg.before.genesisSlot.toNat +
        d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat := by
      rw [a, UInt64.toNat_add, spanNat, Nat.mod_eq_of_lt (by omega)]
    have endNat : end_.toNat = epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) := by
      rw [b, UInt64.toNat_add, startNat, Nat.mod_eq_of_lt (by omega), nextStart]
    have fromNat : (later (later (byteArrayReadU64 d.receipt.old.data 104) start)
        d.chk.before.lastCountedSlot).toNat = d.from := by
      rw [later_toNat, later_toNat, startNat]
      rfl
    have toNat' : (earlier d.c.slot end_).toNat = d.to := by
      rw [earlier_toNat, endNat]
      rfl
    have cutNat : (earlier (later (later (later (byteArrayReadU64 d.receipt.old.data 104) start)
        d.chk.before.lastCountedSlot) (asked d)) (earlier d.c.slot end_)).toNat = d.cut := by
      rw [earlier_toNat, later_toNat, fromNat, toNat', asked_toNat]
      rfl
    refine ⟨startNat, endNat, fromNat, toNat', ?_, ?_⟩
    · rw [since_toNat, fromNat, cutNat, shares_toNat]
      rfl
    · rw [since_toNat, since_toNat, cutNat, toNat', shares_toNat]
      rfl
  simp only [submit, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, (decide (0 < d.cfg.before.epochLenSlots) && decide (0 < d.pool.before.epochMintCap)) = true ∧
    ∃ span, (Scalar.mulDiv d.pool.before.epoch d.cfg.before.epochLenSlots 1).eval = .ok span ∧
    ∃ start, (Scalar.add d.cfg.before.genesisSlot span).eval = .ok start ∧
    ∃ end_, (Scalar.add start d.cfg.before.epochLenSlots).eval = .ok end_ ∧
    ∃ open_, (Scalar.add end_ (d.cfg.before.epochLenSlots >>> 1)).eval = .ok open_ ∧
    ∃ _, decide (d.c.slot < open_) = true ∧
    ∃ _, decide (d.chk.before.lastEpoch ≤ d.pool.before.epoch) = true ∧
    ∃ before, (Scalar.mulDiv (shares d)
      (since (later (later (byteArrayReadU64 d.receipt.old.data 104) start) d.chk.before.lastCountedSlot)
        (earlier (later (later (later (byteArrayReadU64 d.receipt.old.data 104) start) d.chk.before.lastCountedSlot)
          (asked d)) (earlier d.c.slot end_))) d.cfg.before.epochLenSlots).eval = .ok before ∧
    ∃ after, (Scalar.mulDiv (since (byteArrayReadU64 d.receipt.old.data 88) (shares d))
      (since (earlier (later (later (later (byteArrayReadU64 d.receipt.old.data 104) start)
          d.chk.before.lastCountedSlot) (asked d)) (earlier d.c.slot end_))
        (earlier d.c.slot end_)) d.cfg.before.epochLenSlots).eval = .ok after ∧
    ∃ added, (Scalar.add before after).eval = .ok added ∧
    ∃ total, (Scalar.add d.pool.before.totalScore added).eval = .ok total ∧
    ∃ _, (decide (d.chk.before.lastEpoch < d.pool.before.epoch) ||
      (d.chk.before.hasClaimed == 0 && decide (d.chk.before.owner = d.owner.key))) = true ∧
    ∃ _, (!decide (d.chk.before.lastEpoch < d.pool.before.epoch) || d.chk.before.hasClaimed != 0 ||
      d.chk.before.epochScore == 0 ||
      (decide (d.chk.before.owner = d.owner.key) && byteArrayRead d.ix 1 == 1)) = true ∧
    ∃ score, (Scalar.add (if d.chk.before.lastEpoch < d.pool.before.epoch then 0 else d.chk.before.epochScore)
      added).eval = .ok score ∧
    Except.ok (SubmitOut.mk total score
      (if 0 < added then earlier d.c.slot end_ else d.chk.before.lastCountedSlot)) = .ok out) ↔ _
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    beq_iff_eq, bne_iff_ne, mulDiv_eq_ok, add_ok]
  have base : (if d.chk.before.lastEpoch < d.pool.before.epoch then 0 else d.chk.before.epochScore).toNat =
      scoreBefore d := by
    unfold scoreBefore
    by_cases h : d.chk.before.lastEpoch < d.pool.before.epoch
    · have f : d.fresh := h
      simp only [h, f, ↓reduceIte, zero]
    · have f : ¬ d.fresh := h
      simp only [h, f, ↓reduceIte]
  have finish (added total score counted : UInt64) (a : added.toNat = d.added)
      (t : total = d.pool.before.totalScore + added)
      (tFits : d.pool.before.totalScore.toNat + d.added < 2 ^ 64)
      (sc : score = (if d.chk.before.lastEpoch < d.pool.before.epoch then 0 else d.chk.before.epochScore) + added)
      (sFits : scoreBefore d + d.added < 2 ^ 64)
      (ct : counted.toNat = d.to) :
      SubmitOut.mk total score (if 0 < added then counted else d.chk.before.lastCountedSlot) = submitOut d := by
    have e1 : total = UInt64.ofNat (d.pool.before.totalScore.toNat + d.added) := by
      refine UInt64.toNat_inj.mp ?_
      rw [t, UInt64.toNat_add, a, nat _ tFits, Nat.mod_eq_of_lt tFits]
    have e2 : score = UInt64.ofNat (scoreBefore d + d.added) := by
      refine UInt64.toNat_inj.mp ?_
      rw [sc, UInt64.toNat_add, base, a, nat _ sFits, Nat.mod_eq_of_lt sFits]
    have e3 : counted = UInt64.ofNat d.to := by
      refine UInt64.toNat_inj.mp ?_
      rw [ct, nat _ (ct ▸ counted.toNat_lt)]
    have pos : 0 < added ↔ 0 < d.added := by rw [lt, zero, a]
    unfold submitOut
    rw [e1, e2, e3]
    simp only [pos]
  constructor
  · rintro ⟨_, ⟨len, cap⟩, span, ⟨-, spanFits, s⟩, start, ⟨startFits, a⟩, end_, ⟨endFits, b⟩, open_,
      ⟨openFits, o⟩, _, soon, _, last, before, ⟨-, -, bf⟩, after, ⟨-, -, af⟩, added, ⟨addFits, ad⟩, total,
      ⟨totalFits, t⟩, _, c1, _, c2, score,
      ⟨scoreFits, sc⟩, result⟩
    have len' : 0 < d.cfg.before.epochLenSlots.toNat := (lt _ _).mp len
    rw [one, Nat.div_one] at spanFits s
    have spanNat : span.toNat = d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat := by
      rw [s]
      exact nat _ spanFits
    have startNat : start.toNat = d.cfg.before.genesisSlot.toNat + span.toNat := by
      rw [a, UInt64.toNat_add, Nat.mod_eq_of_lt startFits]
    have endNat : end_.toNat = start.toNat + d.cfg.before.epochLenSlots.toNat := by
      rw [b, UInt64.toNat_add, Nat.mod_eq_of_lt endFits]
    have openNat : open_.toNat = claimOpen d.cfg.before d.pool.before.epoch.toNat := by
      rw [o, UInt64.toNat_add, Nat.mod_eq_of_lt openFits, endNat, startNat, spanNat, half, opens]
    have fits : claimOpen d.cfg.before d.pool.before.epoch.toNat < 2 ^ 64 := openNat ▸ open_.toNat_lt
    obtain ⟨-, -, -, toIs, beforeIs, afterIs⟩ := values fits len' span start end_ s a b
    have small := added_small d len' (by omega)
    have addedNat : added.toNat = d.added := by
      rw [ad, UInt64.toNat_add, Nat.mod_eq_of_lt addFits, bf, af, beforeIs, afterIs,
        nat _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small), nat _ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small)]
      rfl
    have total' : d.pool.before.totalScore.toNat + d.added < 2 ^ 64 := addedNat ▸ totalFits
    have score' : scoreBefore d + d.added < 2 ^ 64 := by
      rw [base, addedNat] at scoreFits
      exact scoreFits
    refine ⟨len', (lt _ _).mp cap, fits, ?_, last, total', c1, ?_, score', ?_⟩
    · rw [← openNat]
      exact (lt _ _).mp soon
    · rcases c2 with ((c | c) | c) | c
      · exact .inl c
      · exact .inr (.inl c)
      · exact .inr (.inr (.inl c))
      · exact .inr (.inr (.inr c))
    · injection result with result
      rw [← result]
      exact finish added total score _ addedNat t total' sc score' toIs
  · rintro ⟨len, cap, fits, soon, last, total', c1, c2, score', rfl⟩
    have spanFits : d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat < 2 ^ 64 := by omega
    obtain ⟨startNat, endNat, -, toIs, beforeIs, afterIs⟩ := values fits len _ _ _ rfl rfl rfl
    have small := added_small d len (by omega)
    have beforeSmall : d.points d.paper.shares (d.cut - d.«from») < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small
    have afterSmall : d.points (d.paper.shares - d.paper.queued) (d.«to» - d.cut) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small
    have spanNat := nat _ spanFits
    have len0 : d.cfg.before.epochLenSlots ≠ 0 := fun h => by
      rw [h] at len
      exact Nat.lt_irrefl 0 len
    have startFits : d.cfg.before.genesisSlot.toNat +
        (UInt64.ofNat (d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat)).toNat < 2 ^ 64 := by
      rw [spanNat]
      omega
    have endFits : (d.cfg.before.genesisSlot +
        UInt64.ofNat (d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat)).toNat +
        d.cfg.before.epochLenSlots.toNat < 2 ^ 64 := by
      rw [startNat]
      unfold epochStart
      omega
    have openFits : (d.cfg.before.genesisSlot +
        UInt64.ofNat (d.pool.before.epoch.toNat * d.cfg.before.epochLenSlots.toNat) +
        d.cfg.before.epochLenSlots).toNat + (d.cfg.before.epochLenSlots >>> 1).toNat < 2 ^ 64 := by
      rw [endNat, half, nextStart]
      omega
    have addedNat := nat _ small
    refine ⟨(), ⟨(lt _ _).mpr len, (lt _ _).mpr cap⟩, _, ⟨by decide, by rw [one, Nat.div_one]; exact spanFits,
      by rw [one, Nat.div_one]⟩, _, ⟨startFits, rfl⟩, _, ⟨endFits, rfl⟩, _, ⟨openFits, rfl⟩, (), ?_, (), last,
      UInt64.ofNat (d.points d.paper.shares (d.cut - d.«from»)),
      ⟨len0, by rw [beforeIs]; exact beforeSmall, by rw [beforeIs]⟩,
      UInt64.ofNat (d.points (d.paper.shares - d.paper.queued) (d.«to» - d.cut)),
      ⟨len0, by rw [afterIs]; exact afterSmall, by rw [afterIs]⟩, UInt64.ofNat d.added,
      ⟨by rw [nat _ beforeSmall, nat _ afterSmall]; exact small, by
        refine UInt64.toNat_inj.mp ?_
        rw [addedNat, UInt64.toNat_add, nat _ beforeSmall, nat _ afterSmall]
        exact (Nat.mod_eq_of_lt small).symm⟩, _,
      ⟨by rw [addedNat]; exact total', rfl⟩, (), c1, (), ?_, _, ⟨by rw [base, addedNat]; exact score', rfl⟩, ?_⟩
    · rw [lt, UInt64.toNat_add, Nat.mod_eq_of_lt openFits, endNat, half, nextStart]
      omega
    · rcases c2 with c | c | c | c
      · exact .inl (.inl (.inl c))
      · exact .inl (.inl (.inr c))
      · exact .inl (.inr c)
      · exact .inr c
    · exact congrArg Except.ok (finish _ _ _ _ addedNat rfl total' rfl score' toIs)

end Percolator.Incentives
