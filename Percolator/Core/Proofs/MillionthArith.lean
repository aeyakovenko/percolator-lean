import Percolator.Core.Audit.Headline

/-!
# A rewritten position keeps its fraction of a contract, up to a millionth

A write records the exact size rounded down to a millionth, at the side's factor, and adds or takes whole contracts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Millionth
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

theorem fraction_rewritten {c c' : Chain} {l l' : Rec.Leg}
    (written : 0 < l.factor.toNat)
    (same : sideFactor l' (marketAt c' l'.market) = sideFactor l (marketAt c l.market))
    (how : (l'.qty = l.qty ∧ l'.factor = l.factor) ∨ (l'.factor = sideFactor l (marketAt c l.market) ∧
      ∃ n : Int, (l'.qty.toNat : Int) = (l.qty.toNat * (sideFactor l (marketAt c l.market)).toNat / l.factor.toNat : Nat)
        + n * (Audit.PARTS : Int))) :
    fraction c l - 1 / (Audit.PARTS : Rat) ≤ fraction c' l' := by
  have parts : 0 < Audit.PARTS := by decide
  unfold fraction exactOn contracts
  rw [ite_eq_left (rfl : l.side = l.side), ite_eq_left (rfl : l'.side = l'.side), same]
  generalize sideFactor l (marketAt c l.market) = s at how ⊢
  rcases how with ⟨qty, factor⟩ | ⟨factor, n, qty⟩
  · rw [qty, factor]
    have : (0 : Rat) ≤ 1 / (Audit.PARTS : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr parts))
    grind
  rw [factor]
  by_cases out : s.toNat = 0
  · have : (0 : Rat) ≤ 1 / (Audit.PARTS : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr parts))
    simp only [out, Nat.mul_zero, Nat.zero_div]
    rw [show ((0 : Nat) : Rat) = 0 from rfl]
    simp only [Rat.div_def]
    grind
  have live : 0 < s.toNat := Nat.pos_of_ne_zero out
  have D : 0 < l.factor.toNat * Audit.PARTS := Nat.mul_pos written parts
  have D' : 0 < s.toNat * Audit.PARTS := Nat.mul_pos live parts
  -- the new position is worth `q'` millionths
  have whole : l'.qty.toNat * s.toNat / (s.toNat * Audit.PARTS) = l'.qty.toNat / Audit.PARTS := by
    rw [Nat.mul_comm l'.qty.toNat, Nat.mul_div_mul_left _ _ live]
  rw [whole]
  have rest : l'.qty.toNat % Audit.PARTS =
      l.qty.toNat * s.toNat / l.factor.toNat % Audit.PARTS := by
    have := congrArg (· % (Audit.PARTS : Int)) qty
    simp only [Int.add_mul_emod_self_right] at this
    exact_mod_cast this
  -- the old fraction is the new one and what the rounding dropped
  have split := Nat.mod_mul (a := l.factor.toNat) (b := Audit.PARTS) (x := l.qty.toNat * s.toNat)
  have old := Nat.div_add_mod (l.qty.toNat * s.toNat) (l.factor.toNat * Audit.PARTS)
  have new := Nat.div_add_mod l'.qty.toNat Audit.PARTS
  have low := Nat.mod_lt (l.qty.toNat * s.toNat) written
  rw [split, ← rest] at old
  rw [← Rat.natCast_mul l.qty.toNat s.toNat]
  generalize l.qty.toNat * s.toNat = e at old low ⊢
  generalize e / (l.factor.toNat * Audit.PARTS) = k at old ⊢
  generalize e % l.factor.toNat = r at old low
  generalize l'.qty.toNat / Audit.PARTS = k' at new ⊢
  generalize l'.qty.toNat % Audit.PARTS = m at old new
  rw [← new]
  have e_ : (e : Rat) = (l.factor.toNat : Rat) * Audit.PARTS * k + (r + l.factor.toNat * m) := by
    rw [← old]
    simp only [Rat.natCast_add, Rat.natCast_mul]
  have F : (0 : Rat) < l.factor.toNat := Rat.natCast_pos.mpr written
  have P : (0 : Rat) < Audit.PARTS := Rat.natCast_pos.mpr parts
  have S : (0 : Rat) < s.toNat := Rat.natCast_pos.mpr live
  have r_ : (r : Rat) ≤ l.factor.toNat := Rat.natCast_le_natCast.mpr (Nat.le_of_lt low)
  have left : ((e : Rat)) / ((l.factor.toNat * Audit.PARTS : Nat) : Rat) - k =
      (r : Rat) / (l.factor.toNat * Audit.PARTS) + m / Audit.PARTS := by
    rw [Rat.natCast_mul, e_]
    grind
  have right : (((Audit.PARTS * k' + m : Nat) : Rat) * s.toNat) / ((s.toNat * Audit.PARTS : Nat) : Rat) - k' =
      (m : Rat) / Audit.PARTS := by
    rw [Rat.natCast_mul s.toNat, Rat.natCast_add, Rat.natCast_mul]
    grind
  have small : (r : Rat) / (l.factor.toNat * Audit.PARTS) ≤ 1 / (Audit.PARTS : Rat) := by
    have : (r : Rat) / l.factor.toNat ≤ 1 := by
      refine Rat.le_of_mul_le_mul_right ?_ F
      rw [Rat.div_mul_cancel (Rat.ne_of_gt F), Rat.one_mul]
      exact r_
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.mpr P))
    grind
  have shaped : ((e : Rat)) / ((l.factor.toNat * Audit.PARTS : Nat) : Rat) - k - 1 / (Audit.PARTS : Rat) ≤
      (((Audit.PARTS * k' + m : Nat) : Rat) * s.toNat) / ((s.toNat * Audit.PARTS : Nat) : Rat) - k' := by
    rw [left, right]
    grind
  exact shaped

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Millionth."

end Percolator.Core.Proofs.Millionth
