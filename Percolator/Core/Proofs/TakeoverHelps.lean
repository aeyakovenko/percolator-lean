import Percolator.Core.Proofs.Takeover
import Percolator.Core.Proofs.TradeWorks

/-! # Every piece of a takeover leaves the lock closer to full

The margin falls by more than the fee, on a side that was cut and on one that was not. -/
namespace Percolator.Core.Proofs.TakeoverHelps

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Takeover
open Percolator.Core.Proofs.TradeSides (Moved)

/-- The value of `n` contracts, rounded up. -/
def valueUp (mark n : Nat) : Nat := ceilDiv (n * mark) (10 ^ 6)
/-- The part of a margin that comes from the value. -/
def share (mark bps n : Nat) : Nat := ceilDiv (valueUp mark n * bps) (10 ^ 4)

theorem ceil_bounds (a : Nat) {d : Nat} (pos : 0 < d) : a ≤ ceilDiv a d * d ∧ ceilDiv a d * d < a + d := by
  simp only [Proofs.Settle.ceilDiv_eq]
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) pos
  rw [Nat.mul_comm] at h1
  omega

/-- What `rounding` is, on a side that was cut and on one that was not. -/
def roundingNat (mark : Nat) (cut : Bool) : Nat := 6 + if cut then 2 * (mark / 10 ^ 6) else 0

/-- The sum behind it: `q` contracts go, and by rounding up to two of them can come back on a cut side. -/
theorem share_falls {mark mm fee short n n' q : Nat} {cut : Bool} (few : n' + q ≤ n + if cut then 2 else 0)
    (bps : mm ≤ 10 ^ 4) (more : fee ≤ mm)
    (big : (short + roundingNat mark cut) * 10 ^ 4 ≤ valueUp mark q * (mm - fee)) :
    share mark mm n' + valueFee mark fee q + short + 2 ≤ share mark mm n := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le more
  rw [Nat.add_sub_cancel_left] at big
  have six : 0 < 10 ^ 6 := by decide
  have four : 0 < 10 ^ 4 := by decide
  have a := ceil_bounds (n' * mark) six
  have b := ceil_bounds (q * mark) six
  have c := ceil_bounds (n * mark) six
  have unit := Nat.div_add_mod mark (10 ^ 6)
  have unit' := Nat.mod_lt mark six
  -- the values
  have values : valueUp mark n' + valueUp mark q + 5 ≤
      valueUp mark n + roundingNat mark cut + if cut then 2 else 0 := by
    have scaled := Nat.mul_le_mul_right mark few
    rw [Nat.add_mul, Nat.add_mul] at scaled
    unfold valueUp roundingNat
    generalize ceilDiv (n' * mark) (10 ^ 6) = A at *
    generalize ceilDiv (q * mark) (10 ^ 6) = B at *
    generalize ceilDiv (n * mark) (10 ^ 6) = C at *
    cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul] at * <;> omega
  -- the margins and the fee
  have x := ceil_bounds (valueUp mark n' * (fee + gap)) four
  have y := ceil_bounds (valueUp mark n * (fee + gap)) four
  have low : q * mark / 10 ^ 6 ≤ valueUp mark q := by
    have := Nat.div_mul_le_self (q * mark) (10 ^ 6)
    unfold valueUp
    omega
  have f : valueFee mark fee q * 10 ^ 4 ≤ valueUp mark q * fee :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ low)
  obtain ⟨z, z_, values⟩ : ∃ z, z + 3 ≤ roundingNat mark cut ∧
      valueUp mark n' + valueUp mark q ≤ valueUp mark n + z := by
    refine ⟨roundingNat mark cut + (if cut then 2 else 0) - 5, ?_, ?_⟩ <;> unfold roundingNat at * <;>
      cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
  have scaled := Nat.mul_le_mul_right (fee + gap) values
  have small := Nat.mul_le_mul_left z bps
  have most_ := Nat.mul_le_mul_right (10 ^ 4) z_
  unfold share
  generalize ceilDiv (valueUp mark n' * (fee + gap)) (10 ^ 4) = X' at *
  generalize ceilDiv (valueUp mark n * (fee + gap)) (10 ^ 4) = X at *
  generalize valueFee mark fee q = f' at *
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add (valueUp mark q)] at scaled
  rw [Nat.add_mul] at most_ big
  omega

/-- The margin counts contracts rounded up, everything else rounds them down. -/
theorem contractsNat_worth (q : Side) (x : UInt64) :
    contractsNat q x ≤ TradeSides.worth q.units.toNat q.contracts.toNat x.toNat + 1 ∧
      TradeSides.worth q.units.toNat q.contracts.toNat x.toNat ≤ contractsNat q x := by
  have up (U C u : Nat) (h : ¬ U ≤ C) : ceilDiv (u * C) U ≤ u * C / U + 1 ∧ u * C / U ≤ ceilDiv (u * C) U := by
    simp only [Proofs.Settle.ceilDiv_eq]
    have pos : 0 < U := by omega
    constructor
    · refine Nat.le_trans (Nat.div_le_div_right (show u * C + U - 1 ≤ u * C + U by omega)) ?_
      rw [Nat.add_div_right _ pos]
      exact Nat.le_refl _
    · exact Nat.div_le_div_right (by omega)
  unfold contractsNat TradeSides.worth
  by_cases c : q.units ≤ q.contracts
  · rw [ite_eq_left c, ite_eq_left (UInt64.le_iff_toNat_le.mp c)]
    omega
  · have c' : ¬ q.units.toNat ≤ q.contracts.toNat := fun h => c (UInt64.le_iff_toNat_le.mpr h)
    rw [ite_eq_right c, ite_eq_right c']
    exact up _ _ _ c'

/-- After a piece, fewer contracts are left: on a side that was cut up to rounding. -/
theorem contracts_left {s s' : Side} {had removes adds taken added : UInt64} (hC : s.contracts ≤ s.units)
    (m : Moved s s' had removes adds taken added) :
    contractsNat s' (had - taken) + removes.toNat ≤
      contractsNat s had + if s.contracts < s.units then 2 else 0 := by
  have rest := sub_toNat m.enough
  by_cases cut : s.contracts < s.units
  · rw [ite_eq_left cut]
    have a := (contractsNat_worth s' (had - taken)).1
    have b := (contractsNat_worth s had).2
    have c := m.remover.2.1
    rw [rest] at a
    omega
  · rw [ite_eq_right cut]
    have same : s.contracts = s.units := UInt64.le_antisymm hC (UInt64.not_lt.mp cut)
    obtain ⟨same', e, -⟩ := m.uncut same
    unfold contractsNat
    rw [ite_eq_left (by rw [same']; exact UInt64.le_refl _), ite_eq_left (by rw [same]; exact UInt64.le_refl _), rest,
      ← e]
    have := m.enough
    omega

/-- The maintenance margin falls by the fee, by `short`, and by at least one more. It is enough that the piece is worth
    that and the rounding, and that the margin of the rest comes from its value. -/
theorem piece_helps {t : Terms} {feeBps : UInt64} {short : Nat} {s s' : Side} {had qty adds taken added fee : UInt64}
    (hC : s.contracts ≤ s.units) (m : Moved s s' had qty adds taken added)
    (bps : t.mmBps.toNat ≤ 10 ^ 4) (more : feeBps.toNat ≤ t.mmBps.toNat) (rest : had - taken ≠ 0)
    (big : (short + roundingNat t.mark.toNat (decide (s.contracts < s.units))) * 10 ^ 4 ≤
      valueUp t.mark.toNat qty.toNat * (t.mmBps.toNat - feeBps.toNat))
    (byValue : t.minMargin.toNat ≤ share t.mark.toNat t.mmBps.toNat (contractsNat s' (had - taken)))
    (hFee : fee.toNat ≤ valueFee t.mark.toNat feeBps.toNat qty.toNat) :
    marginNat t s' (had - taken) t.mmBps + fee.toNat + short < marginNat t s had t.mmBps := by
  have few := contracts_left hC m
  have falls := share_falls (cut := decide (s.contracts < s.units)) (by simpa only [decide_eq_true_eq] using few)
    bps more big
  have some : had ≠ 0 := fun e => rest (UInt64.toNat_inj.mp (by
    have := m.enough
    have := sub_toNat m.enough
    rw [e] at *
    have z : (0 : UInt64).toNat = 0 := rfl
    omega))
  -- the part for rounding losses does not grow by more than one
  have extra : (if s'.units ≤ s'.contracts then 0 else ceilDiv (contractsNat s' (had - taken)) 2000000) ≤
      (if s.units ≤ s.contracts then 0 else ceilDiv (contractsNat s had) 2000000) + 1 := by
    by_cases c : s.units ≤ s.contracts
    · have e := (m.uncut (UInt64.le_antisymm hC c)).1
      rw [ite_eq_left (by rw [e]; exact UInt64.le_refl _)]
      exact Nat.zero_le _
    · rw [ite_eq_right c]
      have : (if s.contracts < s.units then 2 else 0) ≤ 2 := by split <;> decide
      split
      · exact Nat.zero_le _
      · simp only [Proofs.Settle.ceilDiv_eq]
        omega
  have scale : POS_SCALE.toNat = 10 ^ 6 ∧ BPS_DEN.toNat = 10 ^ 4 := ⟨rfl, rfl⟩
  unfold marginNat
  rw [ite_eq_right rest, ite_eq_right some, scale.1, scale.2]
  unfold share valueUp at *
  omega

theorem mark_bound {n mark : Nat} (hn : n ≤ 11 * 10 ^ 12) (hm : mark ≤ 10 ^ 12) : n * mark ≤ 11 * 10 ^ 24 :=
  Nat.le_trans (Nat.mul_le_mul hn hm) (by decide)

/-- `contractsFor` counts enough contracts: `q` of them, or more, are worth the money, divided by a rate `d`. -/
theorem worth_enough {mark money d value n : UInt64} {q : Nat} (hm : 0 < mark.toNat) (hm' : mark.toNat ≤ 10 ^ 12)
    (hd : 0 < d.toNat) (h1 : (shareUp money BPS_DEN d).eval = .ok value)
    (h2 : (contractsFor mark value).eval = .ok n) (le : n.toNat ≤ q) (hq : q ≤ 11 * 10 ^ 12) :
    money.toNat * 10 ^ 4 ≤ valueUp mark.toNat q * d.toNat := by
  have e1 := shareUp_ok hd h1
  have e2 := shareUp_ok hm h2
  rw [show BPS_DEN.toNat = 10 ^ 4 from rfl] at e1
  rw [show POS_SCALE.toNat = 10 ^ 6 from rfl] at e2
  have b1 := (ceil_bounds (money.toNat * 10 ^ 4) hd).1
  have b2 := (ceil_bounds (value.toNat * 10 ^ 6) hm).1
  have b3 := (ceil_bounds (q * mark.toNat) (d := 10 ^ 6) (by decide)).1
  have most_ := mark_bound hq hm'
  have scaled := Nat.mul_le_mul_right mark.toNat le
  rw [show n.toNat = ceilDiv (value.toNat * 10 ^ 6) mark.toNat by omega] at scaled
  have fits : value.toNat ≤ valueUp mark.toNat q := by
    unfold valueUp
    omega
  have : value.toNat < 2 ^ 64 - 1 := by omega
  rw [show ceilDiv (money.toNat * 10 ^ 4) d.toNat = value.toNat by omega] at b1
  exact Nat.le_trans b1 (Nat.mul_le_mul_right _ fits)

theorem rounding_eq (mark : UInt64) (s : Side) :
    (rounding mark s).toNat = roundingNat mark.toNat (decide (s.contracts < s.units)) := by
  have d : (mark / POS_SCALE).toNat = mark.toNat / 10 ^ 6 := UInt64.toNat_div _ _
  have := mark.toNat_lt
  unfold rounding roundingNat
  by_cases c : s.units ≤ s.contracts
  · rw [ite_eq_left c, decide_eq_false (UInt64.not_lt.mpr c)]
    rfl
  · rw [ite_eq_right c, decide_eq_true (UInt64.not_le.mp c)]
    rw [UInt64.toNat_add, UInt64.toNat_mul, d, show (6 : UInt64).toNat = 6 from rfl,
      show (2 : UInt64).toNat = 2 from rfl]
    simp only [↓reduceIte]
    omega

/-- What `enoughFor` promises about every piece that is not smaller. -/
theorem enoughFor_ok {t : Impl.TradeStep.Terms} {feeBps short n : UInt64} {s : Side} {q : Nat}
    (hm : 0 < t.mark.toNat) (hm' : t.mark.toNat ≤ 10 ^ 12) (more : feeBps.toNat < t.mmBps.toNat)
    (h : (enoughFor t feeBps s short).eval = .ok n) (le : n.toNat ≤ q) (hq : q ≤ 11 * 10 ^ 12) :
    (short.toNat + roundingNat t.mark.toNat (decide (s.contracts < s.units))) * 10 ^ 4 ≤
      valueUp t.mark.toNat q * (t.mmBps.toNat - feeBps.toNat) := by
  simp only [enoughFor, Scalar.eval_ok_bind] at h
  obtain ⟨money, h1, value, h2, h3⟩ := h
  have e := (checkedAdd_exact h1).2.2
  rw [rounding_eq] at e
  have gap := excess_toNat t.mmBps feeBps
  have := worth_enough hm hm' (by omega) h2 h3 le hq
  rwa [e, gap] at this

/-- What `smallestPiece` promises. There is one only if the margin is larger than the fee. -/
structure Smallest (t : Impl.TradeStep.Terms) (feeBps : UInt64) (s : Side) (smallest : UInt64) : Prop where
  some : 1 ≤ smallest.toNat
  more : feeBps.toNat < t.mmBps.toNat
  helps : ∀ q, smallest.toNat ≤ q → q ≤ 11 * 10 ^ 12 →
    roundingNat t.mark.toNat (decide (s.contracts < s.units)) * 10 ^ 4 ≤
      valueUp t.mark.toNat q * (t.mmBps.toNat - feeBps.toNat)
  byValue : ∀ q, smallest.toNat ≤ q → q ≤ 11 * 10 ^ 12 → t.minMargin.toNat ≤ share t.mark.toNat t.mmBps.toNat q

theorem smallestPiece_ok {t : Impl.TradeStep.Terms} {feeBps smallest : UInt64} {s : Side}
    (hm : 0 < t.mark.toNat) (hm' : t.mark.toNat ≤ 10 ^ 12) (h : (smallestPiece t feeBps s).eval = .ok smallest)
    (real : smallest.toNat ≤ 11 * 10 ^ 12) : Smallest t feeBps s smallest := by
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨value, h1, priced, h2, helps, h3, h⟩ := h
  split at h
  · rw [← h, most_toNat] at real
    omega
  rename_i more
  rw [UInt64.le_iff_toNat_le] at more
  have e : smallest.toNat = max 1 (max priced.toNat helps.toNat) := by
    rw [← h, greatest_toNat, greatest_toNat]
    rfl
  refine ⟨by omega, by omega, fun q le hq => ?_, fun q le hq => ?_⟩
  · have := enoughFor_ok hm hm' (by omega) h3 (q := q) (by omega) hq
    rwa [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at this
  · have a := worth_enough hm hm' (by omega) h1 h2 (q := q) (by omega) hq
    have b := (ceil_bounds (valueUp t.mark.toNat q * t.mmBps.toNat) (d := 10 ^ 4) (by decide)).1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans a b) (Nat.pow_pos (by decide))

end Percolator.Core.Proofs.TakeoverHelps
