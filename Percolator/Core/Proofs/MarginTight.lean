import Percolator.Core.Audit.Headline

/-! # 4d: the longest windows cannot be longer

The price rises by the whole limit in every update, and the loss is that rise. One slot more than the window holds
is enough for such a path to take more than the margin and the fee leave. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MarginTight
open LeanSVM Percolator Percolator.Core Percolator.Core.Audit.Headline

/-- The price after updates that each move it up by their whole limit. -/
def climb : List Nat → Nat → Nat
  | [], p => p
  | e :: es, p => climb es (p + p * e / 10000)

theorem le_climb : ∀ (es : List Nat) (p : Nat), p ≤ climb es p
  | [], _ => Nat.le_refl _
  | e :: es, p => Nat.le_trans (Nat.le_add_right _ _) (le_climb es (p + p * e / 10000))

theorem climb_takes : ∀ (es : List Nat) (p : Nat), Takes es p (climb es p) (climb es p - p)
  | [], _ => ⟨rfl, Nat.sub_self _⟩
  | e :: es, p => by
    have up := le_climb es (p + p * e / 10000)
    refine ⟨p + p * e / 10000, p * e / 10000, climb es (p + p * e / 10000) - (p + p * e / 10000),
      by omega, Nat.le_refl _, ?_, climb_takes es _⟩
    change climb es (p + p * e / 10000) - p = _
    omega

/-- With 10% margin and 0.5% fee, gaps shorter than `slots` on whose path the margin is not enough. -/
private theorem short (m : Rec.Market) (slots : Nat) (move : UInt64) (gaps : List Nat) (margin : m.mmBps = 1000)
    (fee : m.liqFeeBps = 50) (is : m.maxMoveBps = move) (pos : ∀ g ∈ gaps, 0 < g) (sum : gaps.sum < slots)
    (lost : let q := climb (move.toNat :: gaps.map fun g =>
        if g = 1 ∧ 1 < move.toNat then move.toNat / 2 else move.toNat) 100000000000
      (100000000000 * POS_SCALE.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat * 1000 / 10000 <
        POS_SCALE.toNat * (q - 100000000000) / POS_SCALE.toNat +
          POS_SCALE.toNat * q / POS_SCALE.toNat * 50 / 10000) : ¬ Covers m slots := by
  intro covers
  have out := covers gaps pos sum _ _ _ POS_SCALE.toNat _ (climb_takes _ 100000000000) (Nat.le_refl _)
  have limits : gaps.map (limit m) = gaps.map fun g =>
      if g = 1 ∧ 1 < move.toNat then move.toNat / 2 else move.toNat := by
    unfold limit
    rw [is]
  rw [limits, is, margin, fee] at out
  exact Nat.not_le.2 lost out

private theorem positive (n g : Nat) (some : 0 < g) : ∀ a ∈ List.replicate n g, 0 < a :=
  fun _ h => (List.eq_of_mem_replicate h) ▸ some

theorem not_covers (m : Rec.Market) (margin : m.mmBps = 1000) (fee : m.liqFeeBps = 50) :
    (m.maxMoveBps = 25 → ¬ Covers m (71 + 1)) ∧ (m.maxMoveBps = 20 → ¬ Covers m (89 + 1)) ∧
    (m.maxMoveBps = 12 → ¬ Covers m (149 + 1)) ∧ (m.maxMoveBps = 8 → ¬ Covers m (224 + 1)) := by
  refine ⟨fun is => ?_, fun is => ?_, fun is => ?_, fun is => ?_⟩
  · refine short m _ 25 (List.replicate 35 2 ++ [1]) margin fee is ?_ (by decide +kernel) (by decide +kernel)
    intro a h
    rcases List.mem_append.1 h with h | h
    · exact positive 35 2 (by omega) a h
    · exact positive 1 1 (by omega) a h
  · exact short m _ 20 (List.replicate 89 1) margin fee is (positive _ _ (by omega)) (by decide +kernel)
      (by decide +kernel)
  · exact short m _ 12 (List.replicate 149 1) margin fee is (positive _ _ (by omega)) (by decide +kernel)
      (by decide +kernel)
  · exact short m _ 8 (List.replicate 224 1) margin fee is (positive _ _ (by omega)) (by decide +kernel)
      (by decide +kernel)

end Percolator.Core.Proofs.MarginTight
