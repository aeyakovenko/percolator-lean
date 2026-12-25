import Percolator.Core.Proofs.LateKeeper

/-! # The numbers of a keeper that is quick enough (percolator-lean#450)

`wants` is what one position lacks for the price updates that are still free: what it owes already, and what these
updates can take from it, beyond its lock. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.QuickKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (open_)
open Percolator.Core.Proofs.LateKeeper (scale owes)

/-- `G j / N` is the part of a value that `j` full moves of the price, each on top of the one before, can take. -/
structure Cover (move margin N free : Nat) (G : Nat → Nat) : Prop where
  start : G 0 = 0
  next : ∀ j < free, 10000 * G (j + 1) = move * N + (10000 + move) * G j
  full : ∀ j ≤ free, 10000 * G j ≤ margin * N
  pos : 0 < N

theorem cover_exists {move margin free : Nat}
    (pays : 10000 * (10000 + move) ^ free ≤ (10000 + margin) * 10000 ^ free) :
    ∃ G, Cover move margin (10000 ^ free) free G := by
  have next : ∀ j < free, 10000 * (((10000 + move) ^ (j + 1) - 10000 ^ (j + 1)) * 10000 ^ (free - (j + 1))) =
      move * 10000 ^ free + (10000 + move) * (((10000 + move) ^ j - 10000 ^ j) * 10000 ^ (free - j)) := by
    intro j below
    have split : free - j = (free - (j + 1)) + 1 := by omega
    have whole : 10000 ^ free = 10000 ^ j * 10000 ^ (free - j) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have le : 10000 ^ j ≤ (10000 + move) ^ j := Nat.pow_le_pow_left (Nat.le_add_right _ _) j
    rw [whole, split, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    generalize (10000 + move) ^ j = A at le ⊢
    generalize 10000 ^ j = B at le ⊢
    generalize 10000 ^ (free - (j + 1)) = T
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le le
    have one : (B + D) * (10000 + move) - B * 10000 = D * (10000 + move) + B * move := by
      rw [Nat.add_mul, Nat.mul_add B]
      omega
    rw [one, Nat.add_sub_cancel_left]
    grind
  refine ⟨fun j => ((10000 + move) ^ j - 10000 ^ j) * 10000 ^ (free - j), by simp, next, ?_, Nat.pow_pos (by decide)⟩
  have last : ∀ d ≤ free, 10000 * (((10000 + move) ^ (free - d) - 10000 ^ (free - d)) * 10000 ^ (free - (free - d))) ≤
      margin * 10000 ^ free := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_sub]
      rw [Nat.add_mul] at pays
      omega
    | succ d ih =>
      intro le
      have up := next (free - (d + 1)) (by omega)
      rw [show free - (d + 1) + 1 = free - d by omega] at up
      have before := ih (by omega)
      rw [Nat.add_mul] at up
      omega
  intro j le
  have := last (free - j) (Nat.sub_le _ _)
  rwa [show free - (free - j) = j by omega] at this

/-- What the position lacks, `N` times scaled, if `G / N` of its value can still be lost. -/
def wants (N G : Nat) (m : Rec.Market) (l : Rec.Leg) : Int :=
  max 0 (max 0 (min (-(open_ m l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat : Int) * scale) * N +
    (l.rawBasis.toNat * m.markPrice.toNat * 10000 * G : Nat) - (l.lockedMm.toNat : Int) * scale * N)

theorem wants_nonneg (N G : Nat) (m : Rec.Market) (l : Rec.Leg) : 0 ≤ wants N G m l := by
  unfold wants
  omega

/-- It lacks at least what it owes already. -/
theorem owes_le (N G : Nat) (m : Rec.Market) (l : Rec.Leg) : owes m l * N ≤ wants N G m l := by
  unfold owes wants
  rw [Int.natCast_add, Int.add_mul]
  generalize min (-(open_ m l)) ((Positions.most : Int) * scale) = X
  generalize (l.posPnl.toNat : Int) * scale = P
  generalize (l.lockedMm.toNat : Int) * scale = L
  rcases Int.le_total (X - (P + L)) 0 with none_ | some
  · rw [Int.max_eq_left none_, Int.zero_mul]
    exact Int.le_max_left _ _
  · rw [Int.max_eq_right some]
    have more : X - P ≤ max 0 (X - P) := Int.le_max_right _ _
    have := Int.mul_le_mul_of_nonneg_right more (Int.natCast_nonneg N)
    have eq : (X - (P + L)) * (N : Int) = (X - P) * N - L * N := by
      rw [← Int.sub_mul]
      congr 1
      omega
    rw [eq]
    omega

/-- Only the index of its side, the price and the position count. -/
theorem wants_same {N G : Nat} {m m' : Rec.Market} {l : Rec.Leg} (at_ : index m' l.side = index m l.side)
    (mark : m'.markPrice = m.markPrice) : wants N G m' l = wants N G m l := by
  unfold wants open_
  rw [at_, mark]

/-- One price update uses up one of the updates that are still free. -/
theorem step_cover {raw p p' q move N G G' : Nat} (small : q * 10000 ≤ p * move) (up : p' ≤ p + q)
    (next : 10000 * G' = move * N + (10000 + move) * G) :
    raw * (q * 10000) * N + raw * p' * 10000 * G ≤ raw * p * 10000 * G' := by
  have a : q * 10000 * N + 10000 * p' * G ≤ p * (10000 * G') := by
    have one := Nat.mul_le_mul_right N small
    have two := Nat.mul_le_mul_right G (Nat.mul_le_mul_left 10000 up)
    have three := Nat.mul_le_mul_right G small
    rw [next]
    have e1 : 10000 * (p + q) * G = 10000 * p * G + q * 10000 * G := by grind
    have e2 : p * (move * N + (10000 + move) * G) = p * move * N + (10000 * p * G + p * move * G) := by grind
    omega
  have b := Nat.mul_le_mul_left raw a
  have e1 : raw * (q * 10000 * N + 10000 * p' * G) = raw * (q * 10000) * N + raw * p' * 10000 * G := by grind
  have e2 : raw * (p * (10000 * G')) = raw * p * 10000 * G' := by grind
  omega

theorem wants_price {N G G' q move : Nat} {m m' : Rec.Market} {l : Rec.Leg}
    (lost : open_ m l - open_ m' l ≤ (l.rawBasis.toNat : Int) * (q * 10000 : Nat))
    (small : q * 10000 ≤ m.markPrice.toNat * move) (up : m'.markPrice.toNat ≤ m.markPrice.toNat + q)
    (next : 10000 * G' = move * N + (10000 + move) * G) : wants N G m' l ≤ wants N G' m l := by
  have cover := Int.ofNat_le.mpr (step_cover (raw := l.rawBasis.toNat) (N := N) small up next)
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at cover
  unfold wants
  have loss : max 0 (min (-(open_ m' l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat : Int) * scale) ≤
      max 0 (min (-(open_ m l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat : Int) * scale) +
        (l.rawBasis.toNat : Int) * (q * 10000 : Nat) := by
    have : (0 : Int) ≤ (l.rawBasis.toNat : Int) * (q * 10000 : Nat) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have loss := Int.mul_le_mul_of_nonneg_right loss (Int.natCast_nonneg N)
  rw [Int.add_mul] at loss
  omega

/-- A lock that holds the margin of an uncut position pays for every update that is still free. -/
theorem margin_covers {move margin N free : Nat} {G : Nat → Nat} (c : Cover move margin N free G) {j : Nat}
    (le : j ≤ free) {raw p lock : Nat} (full : divUp (divUp (raw * p) 1000000 * margin) 10000 ≤ lock) :
    raw * p * 10000 * G j ≤ lock * 10000000000 * N := by
  have up : ∀ a d : Nat, 0 < d → a ≤ divUp a d * d := by
    intro a d pos
    unfold divUp
    split
    · omega
    · have := Nat.lt_div_mul_add (a := a + d - 1) pos
      omega
  have v := up (raw * p) 1000000 (by decide)
  have w := up (divUp (raw * p) 1000000 * margin) 10000 (by decide)
  generalize divUp (raw * p) 1000000 = V at v w full
  have w : V * margin ≤ lock * 10000 := Nat.le_trans w (Nat.mul_le_mul_right _ full)
  calc raw * p * 10000 * G j = raw * p * (10000 * G j) := by grind
    _ ≤ V * 1000000 * (margin * N) := Nat.mul_le_mul v (c.full j le)
    _ = V * margin * (1000000 * N) := by grind
    _ ≤ lock * 10000 * (1000000 * N) := Nat.mul_le_mul_right _ w
    _ = lock * 10000000000 * N := by grind

/-- In an uncut market the margin is `mmBps` of the value, or more. -/
theorem mm_uncut {m : Rec.Market} {l : Rec.Leg} (uncut : m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort)
    (some : l.rawBasis ≠ 0) (part : l.rawBasis ≤ sideUnits l m) :
    divUp (divUp (l.rawBasis.toNat * m.markPrice.toNat) 1000000 * m.mmBps.toNat) 10000 ≤ mm l m := by
  have same : sideContracts l m = sideUnits l m := by
    unfold sideContracts sideUnits
    rw [uncut.1, uncut.2]
  have units : (sideUnits l m).toNat ≠ 0 := by
    have := UInt64.le_iff_toNat_le.mp part
    have : l.rawBasis.toNat ≠ 0 := fun z => some (UInt64.toNat_inj.mp z)
    omega
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  unfold mm marginNeeded contractsUp
  rw [same, ite_eq_right some, ite_eq_right units, ite_eq_left (Nat.le_refl _), pos, bps]
  omega

/-- A settled position with a full lock lacks nothing. -/
theorem wants_full {N G : Nat} {m : Rec.Market} {l : Rec.Leg} (settled : l.entryK = index m l.side)
    (covers : l.rawBasis.toNat * m.markPrice.toNat * 10000 * G ≤ l.lockedMm.toNat * 10000000000 * N) :
    wants N G m l = 0 := by
  have none_ : open_ m l = 0 := by
    unfold open_
    rw [settled, Int.sub_self, Int.mul_zero]
  have scaleIs : scale = 10000000000 := by decide
  have covers := Int.ofNat_le.mpr covers
  rw [Int.natCast_mul (l.lockedMm.toNat * 10000000000), Int.natCast_mul l.lockedMm.toNat,
    show ((10000000000 : Nat) : Int) = 10000000000 from rfl] at covers
  unfold wants
  rw [none_, scaleIs]
  have zero : max 0 (min (-(0 : Int)) ((Positions.most : Int) * 10000000000) -
      (l.posPnl.toNat : Int) * 10000000000) = 0 := by omega
  rw [zero, Int.zero_mul]
  omega

/-- What one booking takes, against what the position owes. -/
theorem loss_le (c : Chain) (l : Rec.Leg) (side : l.side ≠ SIDE_FLAT) :
    ((-(booked c l)).toNat : Int) * scale ≤
      max 0 (min (-(open_ (marketAt c l.market) l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat : Int) * scale) +
        scale := by
  have scaleIs : scale = 10000000000 := by decide
  have product : ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) = 10000000000 := by decide
  unfold booked result PortfolioText.resultOf open_
  rw [ite_eq_right side, scaleIs]
  simp only [product]
  generalize (l.rawBasis.toNat : Int) * ((index (marketAt c l.market) l.side).toNat - l.entryK.toNat) = y
  generalize max (marketAt c l.market).totalPosPnl.toNat l.posPnl.toNat = w
  generalize l.posPnl.toNat = g
  generalize Positions.most = M
  omega

/-- The division in the promise about locks (4c). -/
theorem part_covers {r r' lock' K : Nat} {W U M : Int} (pos : 0 < r) (le : r' ≤ r) (nonneg : 0 ≤ W) (one : 0 ≤ M)
    (kept : K * r' / r ≤ lock') (whole : (r : Int) * U - K * M ≤ W + M) :
    (r' : Int) * U - lock' * M ≤ W + 2 * M := by
  have above : K * r' ≤ (lock' + 1) * r := by
    have := Nat.lt_div_mul_add (a := K * r') pos
    have := Nat.mul_le_mul_right r kept
    rw [Nat.add_mul]
    omega
  have a := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr above) one
  have b := Int.mul_le_mul_of_nonneg_left whole (Int.natCast_nonneg r')
  have c := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) (Int.add_nonneg nonneg one)
  refine Int.le_of_mul_le_mul_left (a := (r : Int)) ?_ (by omega)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at a b c ⊢
  grind

/-- A position that is a part of the one before, with the part of the lock that 4c promises, lacks at most two units
more. -/
theorem wants_part {N G : Nat} (c : Chain) (m' : Rec.Market) (l l' : Rec.Leg) (side : l.side ≠ SIDE_FLAT)
    (pos : l.rawBasis ≠ 0) (le : l'.rawBasis.toNat ≤ l.rawBasis.toNat) (settled : l'.entryK = index m' l'.side)
    (mark : m'.markPrice = (marketAt c l.market).markPrice)
    (kept : (l.lockedMm.toNat - (-(booked c l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat ≤ l'.lockedMm.toNat) :
    wants N G m' l' ≤ wants N G (marketAt c l.market) l + 2 * (scale * N) := by
  have unitsPos : 0 < l.rawBasis.toNat := Nat.pos_of_ne_zero fun z => pos (UInt64.toNat_inj.mp z)
  have scalePos : (0 : Int) ≤ scale := by decide
  have M : 0 ≤ scale * (N : Int) := Int.mul_nonneg scalePos (Int.natCast_nonneg _)
  have loss := Int.mul_le_mul_of_nonneg_right (loss_le c l side) (Int.natCast_nonneg N)
  have none_ : open_ m' l' = 0 := by
    unfold open_
    rw [settled, Int.sub_self, Int.mul_zero]
  have own : 0 ≤ (l'.posPnl.toNat : Int) * scale := Int.mul_nonneg (Int.natCast_nonneg _) scalePos
  have most : 0 ≤ (Positions.most : Int) * scale := Int.mul_nonneg (Int.natCast_nonneg _) scalePos
  have split (x : Nat) : ((x * (marketAt c l.market).markPrice.toNat * 10000 * G : Nat) : Int) =
      (x : Int) * ((marketAt c l.market).markPrice.toNat * 10000 * G : Nat) := by
    rw [← Int.natCast_mul]
    congr 1
    grind
  have whole : (l.rawBasis.toNat : Int) * ((marketAt c l.market).markPrice.toNat * 10000 * G : Nat) -
      ((l.lockedMm.toNat - (-(booked c l)).toNat : Nat) : Int) * (scale * N) ≤
        wants N G (marketAt c l.market) l + scale * N := by
    have k : ((l.lockedMm.toNat : Int) - ((-(booked c l)).toNat : Int)) * (scale * N) ≤
        ((l.lockedMm.toNat - (-(booked c l)).toNat : Nat) : Int) * (scale * N) :=
      Int.mul_le_mul_of_nonneg_right (by omega) M
    rw [Int.sub_mul, ← Int.mul_assoc, ← Int.mul_assoc] at k
    rw [Int.add_mul] at loss
    unfold wants
    rw [split]
    omega
  have part := part_covers unitsPos le (wants_nonneg N G _ l) M kept whole
  have goal : wants N G m' l' = max 0 ((l'.rawBasis.toNat : Int) *
      ((marketAt c l.market).markPrice.toNat * 10000 * G : Nat) - (l'.lockedMm.toNat : Int) * (scale * N)) := by
    unfold wants
    have zero : max 0 (min (-(open_ m' l')) ((Positions.most : Int) * scale) - (l'.posPnl.toNat : Int) * scale) =
        0 := by omega
    rw [zero, Int.zero_mul, mark, split, Int.zero_add, Int.mul_assoc]
  rw [goal]
  have := wants_nonneg N G (marketAt c l.market) l
  omega

end Percolator.Core.Proofs.QuickKeeper
