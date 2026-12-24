import Percolator.Core.Impl.TradeStep
import Percolator.Core.Proofs.Settle

/-! # What `movePremium` does, proved for every input that it accepts, and the price difference of a trade -/
namespace Percolator.Core.Proofs.TradeStep

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeStep
open Percolator.Core.Impl.Settle (least excess)
open Percolator.Core.Proofs.Settle

/-! ### Words -/

/-- Price difference to the mark for `qty` contracts, rounded up. -/
def gap (t : Terms) (qty price : UInt64) : Nat :=
  ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) POS_SCALE.toNat
def feeOf (t : Terms) (qty : UInt64) : Nat :=
  ceilDiv (ceilDiv (qty.toNat * t.mark.toNat) POS_SCALE.toNat * t.feeBps.toNat) BPS_DEN.toNat
/-- What the buyer pays the seller for the price: positive above the mark, negative below. -/
def priceDiff (t : Terms) (qty price : UInt64) : Int :=
  if t.mark ≤ price then gap t qty price else -gap t qty price
/-- One side pays the difference `d` and the other nothing. -/
theorem direction (d : UInt64) (c : Prop) [Decidable c] :
    (if c then d else 0).toNat + (d - if c then d else 0).toNat = d.toNat ∧
    ((if c then d else 0).toNat : Int) - (d - if c then d else 0).toNat = if c then (d.toNat : Int) else -d.toNat := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  by_cases h : c
  · have := sub_toNat (Nat.le_refl d.toNat)
    simp only [ite_eq_left h]
    omega
  · have := sub_toNat (a := d) (b := 0) (by omega)
    simp only [ite_eq_right h]
    omega

theorem gap_eq (t : Terms) (price : UInt64) : (excess price t.mark + excess t.mark price).toNat =
    (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) := by
  have x1 := excess_toNat price t.mark
  have x2 := excess_toNat t.mark price
  have := price.toNat_lt
  have := t.mark.toNat_lt
  rw [add_toNat (by omega), x1, x2]

/-! ### The premium -/

/-- The trade's distance from the mark in millionths, cut at the market's largest move per step. -/
def distance (t : Terms) (price : UInt64) : Nat :=
  Nat.min (((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat)) * 1000000 / t.mark.toNat)
    (t.maxMoveBps.toNat * 100)
/-- The stored premium of a trade at `price`. -/
def target (t : Terms) (price : UInt64) : Nat :=
  if t.mark ≤ price then PREM_ZERO.toNat + distance t price else PREM_ZERO.toNat - distance t price

theorem scaled_toNat {a c : UInt64} (h : a.toNat ≤ 10 ^ 13) :
    (a * POS_SCALE / c).toNat = a.toNat * 1000000 / c.toNat := by
  have ps : POS_SCALE.toNat = 1000000 := by decide
  rw [UInt64.toNat_div, UInt64.toNat_mul, ps, Nat.mod_eq_of_lt (by omega)]

/-- A share of at most a quarter, and at most `qty` of `contracts`. -/
theorem part_ok {n w qty contracts : Nat} (hw : w ≤ 250000) (hs : w * contracts ≤ qty * 1000000) :
    4 * (n * w / 1000000) ≤ n ∧ n * w / 1000000 * contracts ≤ n * qty := by
  have a1 : n * w ≤ n * 250000 := Nat.mul_le_mul_left _ hw
  refine ⟨by omega, Nat.le_of_mul_le_mul_right (c := 1000000) ?_ (by decide)⟩
  calc n * w / 1000000 * contracts * 1000000
      = n * w / 1000000 * 1000000 * contracts := Nat.mul_right_comm _ _ _
    _ ≤ n * w * contracts := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = n * (w * contracts) := Nat.mul_assoc _ _ _
    _ ≤ n * (qty * 1000000) := Nat.mul_le_mul_left _ hs
    _ = n * qty * 1000000 := (Nat.mul_assoc _ _ _).symm

theorem weighted_toNat {n w : UInt64} (hn : n.toNat ≤ 2 * 10 ^ 12) (hw : w.toNat ≤ 250000) :
    (n * w / POS_SCALE).toNat = n.toNat * w.toNat / 1000000 := by
  have ps : POS_SCALE.toNat = 1000000 := by decide
  have : n.toNat * w.toNat ≤ 2 * 10 ^ 12 * 250000 := Nat.mul_le_mul hn hw
  rw [UInt64.toNat_div, UInt64.toNat_mul, ps, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))]

/-- What a trade does to the premium average `old`, in a market with prices and quantities in range. -/
structure Pulled (t : Terms) (qty contracts price old new : UInt64) : Prop where
  /-- Without a fee, or in a market that does not keep it, nothing. -/
  free : t.feeBps = 0 ∨ t.premium = false → new = old
  /-- It moves towards the trade's own premium and never past it. -/
  between : min old.toNat (target t price) ≤ new.toNat ∧ new.toNat ≤ max old.toNat (target t price)
  /-- At most a quarter of the way. -/
  quarter : 4 * ((new.toNat : Int) - old.toNat).natAbs ≤ ((target t price : Int) - old.toNat).natAbs
  /-- At most the trade's share of the open contracts of the way. -/
  share : ((new.toNat : Int) - old.toNat).natAbs * contracts.toNat ≤
    ((target t price : Int) - old.toNat).natAbs * qty.toNat

theorem movePremium_ok {t : Terms} {qty contracts price old : UInt64}
    (hMove : t.maxMoveBps.toNat ≤ 10000) (hPrice : price.toNat ≤ 10 ^ 12) (hMark : t.mark.toNat ≤ 10 ^ 12)
    (hQty : qty.toNat ≤ 10 ^ 13)
    (hOld : PREM_ZERO.toNat ≤ old.toNat + 10 ^ 6 ∧ old.toNat ≤ PREM_ZERO.toNat + 10 ^ 6) :
    Pulled t qty contracts price old (movePremium t qty contracts price old) := by
  have z : PREM_ZERO.toNat = 4611686018427387904 := by decide
  have mw : MAX_PREM_WEIGHT_E6.toNat = 250000 := by decide
  have g := gap_eq t price
  have hd : (least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark) (t.maxMoveBps * 100)).toNat =
      distance t price := by
    have h2 : (t.maxMoveBps * 100).toNat = t.maxMoveBps.toNat * 100 := by
      rw [UInt64.toNat_mul, show (100 : UInt64).toNat = 100 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    rw [least_toNat, scaled_toNat (by omega), h2, g]
    rfl
  have hD : distance t price ≤ 10 ^ 6 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have hw : (least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6).toNat =
      Nat.min (qty.toNat * 1000000 / contracts.toNat) 250000 := by
    rw [least_toNat, scaled_toNat hQty, mw]
  unfold movePremium
  dsimp only
  generalize least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark) (t.maxMoveBps * 100) = d at *
  generalize least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6 = w at *
  have hShare : w.toNat * contracts.toNat ≤ qty.toNat * 1000000 := by
    rw [hw]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  have hQuarter : w.toNat ≤ 250000 := by
    rw [hw]
    exact Nat.min_le_right _ _
  have hT : (if t.mark ≤ price then PREM_ZERO + d else PREM_ZERO - d).toNat = target t price := by
    unfold target
    split
    · rw [add_toNat (by omega), hd]
    · rw [sub_toNat (by omega), hd]
  have hNear : PREM_ZERO.toNat ≤ target t price + 10 ^ 6 ∧ target t price ≤ PREM_ZERO.toNat + 10 ^ 6 := by
    unfold target
    split <;> omega
  generalize (if t.mark ≤ price then PREM_ZERO + d else PREM_ZERO - d) = goal at *
  clear hw g hd hD hMove hPrice hMark hQty
  by_cases hf : (t.feeBps = 0 || !t.premium) = true
  · rw [ite_eq_left hf]
    exact ⟨fun _ => rfl, by omega, by omega, by simp⟩
  · rw [ite_eq_right hf]
    by_cases hc : old ≤ goal
    · rw [ite_eq_left hc]
      rw [UInt64.le_iff_toNat_le] at hc
      have s1 := sub_toNat hc
      have e := weighted_toNat (n := goal - old) (w := w) (by omega) hQuarter
      obtain ⟨p1, p2⟩ := part_ok (n := (goal - old).toNat) hQuarter hShare
      rw [← e] at p1 p2
      generalize (goal - old) * w / POS_SCALE = q at *
      have a := add_toNat (a := old) (b := q) (by omega)
      have n1 : (((old + q).toNat : Int) - old.toNat).natAbs = q.toNat := by omega
      have n2 : ((target t price : Int) - old.toNat).natAbs = (goal - old).toNat := by omega
      exact ⟨fun h => absurd (by rcases h with h | h <;> simp [h]) hf, by omega, by omega, by rw [n1, n2]; exact p2⟩
    · rw [ite_eq_right hc]
      rw [UInt64.le_iff_toNat_le] at hc
      have s1 := sub_toNat (a := old) (b := goal) (by omega)
      have e := weighted_toNat (n := old - goal) (w := w) (by omega) hQuarter
      obtain ⟨p1, p2⟩ := part_ok (n := (old - goal).toNat) hQuarter hShare
      rw [← e] at p1 p2
      generalize (old - goal) * w / POS_SCALE = q at *
      have a := sub_toNat (a := old) (b := q) (by omega)
      have n1 : (((old - q).toNat : Int) - old.toNat).natAbs = q.toNat := by omega
      have n2 : ((target t price : Int) - old.toNat).natAbs = (old - goal).toNat := by omega
      exact ⟨fun h => absurd (by rcases h with h | h <;> simp [h]) hf, by omega, by omega, by rw [n1, n2]; exact p2⟩

end Percolator.Core.Proofs.TradeStep
