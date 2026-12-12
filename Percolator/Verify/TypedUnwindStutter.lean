import LeanSVM.Verify.Hygiene

/-!
# Astra W102 — Bounded-Window Stuttering Unwind Progress

Replaces the strict-every-step unwind premise with a bounded-window stuttering relation:
irrelevant user transactions may stutter (leaving inventory unchanged or non-increasing),
provided that whenever inventory is nonzero, at least `stepQty` of inventory is reduced
(or inventory reaches `0`) within every window of `W` steps.
-/

namespace Percolator.Verify.TypedUnwindStutter

/-- A single step is a stutter (`inv' = inv`), a strict reduction by at least `stepQty`,
    or completion (`inv' = 0`). -/
def StutterStep (stepQty inv inv' : Nat) : Prop :=
  inv' ≤ inv ∧ (inv' = inv ∨ inv' + stepQty ≤ inv ∨ inv' = 0)

/-- Bounded-window stuttering unwind on an inventory trajectory `inv : Nat → Nat`:
    every step is non-increasing, and across every window of `W` steps from a nonzero
    inventory, inventory either reaches `0` or decreases by at least `stepQty`. -/
structure BoundedWindowUnwind (W stepQty : Nat) (inv : Nat → Nat) : Prop where
  mono : ∀ t, inv (t + 1) ≤ inv t
  window : ∀ t, 0 < inv t → inv (t + W) = 0 ∨ inv (t + W) + stepQty ≤ inv t

/-- Inventory is monotone non-increasing between any two timestamps `a ≤ b`. -/
theorem stutter_unwind_monotone {W stepQty : Nat} {inv : Nat → Nat}
    (h : BoundedWindowUnwind W stepQty inv) {a b : Nat} (hab : a ≤ b) :
    inv b ≤ inv a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hlt : a ≤ b
    · exact Nat.le_trans (h.mono b) (ih hlt)
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

/-- Once the trajectory reaches flat (`0`), it remains `0` forever. -/
theorem stutter_unwind_preserves_zero {W stepQty : Nat} {inv : Nat → Nat}
    (h : BoundedWindowUnwind W stepQty inv) {t t' : Nat} (ht : t ≤ t') (hz : inv t = 0) :
    inv t' = 0 := by
  have hle := stutter_unwind_monotone h ht
  omega

/-- After `k` windows of length `W`, either inventory is already `0` or it has dropped by
    at least `k * stepQty` from `inv 0`. -/
theorem stutter_unwind_window_drop {W stepQty : Nat} {inv : Nat → Nat}
    (h : BoundedWindowUnwind W stepQty inv) (k : Nat) :
    inv (k * W) = 0 ∨ inv (k * W) + k * stepQty ≤ inv 0 := by
  induction k with
  | zero =>
    right
    simp
  | succ k ih =>
    have hmul : (k + 1) * W = k * W + W := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    rcases ih with hz | hdrop
    · left
      exact stutter_unwind_preserves_zero h (Nat.le_add_right _ _) hz
    · by_cases hpos : 0 < inv (k * W)
      · rcases h.window (k * W) hpos with hz' | hstep
        · exact Or.inl hz'
        · right
          have hstepMul : (k + 1) * stepQty = k * stepQty + stepQty := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      · left
        exact stutter_unwind_preserves_zero h (Nat.le_add_right _ _) (by omega)

/-- **Astra W102:** Any bounded-window stuttering unwind starting from `inv 0` with
    `0 < stepQty` reaches `0` within at most `((inv 0 + stepQty - 1) / stepQty) * W` steps,
    and stays `0` for every subsequent step `t ≥ budget`. -/
theorem stutter_unwind_terminates_within_budget {W stepQty : Nat} {inv : Nat → Nat}
    (h : BoundedWindowUnwind W stepQty inv) (hsq : 0 < stepQty) {t : Nat}
    (ht : ((inv 0 + stepQty - 1) / stepQty) * W ≤ t) :
    inv t = 0 := by
  let k := (inv 0 + stepQty - 1) / stepQty
  have hdrop := stutter_unwind_window_drop h k
  have hk : inv 0 ≤ k * stepQty := by
    have hdiv : stepQty * k + (inv 0 + stepQty - 1) % stepQty = inv 0 + stepQty - 1 :=
      Nat.div_add_mod (inv 0 + stepQty - 1) stepQty
    have hmod := Nat.mod_lt (inv 0 + stepQty - 1) hsq
    rw [Nat.mul_comm stepQty k] at hdiv
    omega
  have hz : inv (k * W) = 0 := by
    rcases hdrop with h0 | hle
    · exact h0
    · omega
  exact stutter_unwind_preserves_zero h ht hz

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedUnwindStutter."

end Percolator.Verify.TypedUnwindStutter
