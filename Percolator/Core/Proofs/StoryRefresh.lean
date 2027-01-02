import Percolator.Core.Proofs.StoryCompare

/-!
# One history of Core: three refreshes

The kernel runs the calculation of each call once, on the accounts of its stage.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The refreshes -/

def annMoves : List Move := [⟨market, moved.market, annFresh.market⟩, ⟨ann, moved.ann, annFresh.ann⟩]
def bobMoves : List Move := [⟨market, higher.market, bobFresh.market⟩, ⟨bob, higher.bob, bobFresh.bob⟩]
def againMoves : List Move := [⟨market, bobFresh.market, annAgain.market⟩, ⟨ann, bobFresh.ann, annAgain.ann⟩]

theorem ann_words : (Settling.walk .refresh).eval (seenBy .refresh moved .one) moved.slot = .ok [
    (market, [(360, 0), (368, 1520000000), (376, 0), (384, 80000000)]),
    (ann, [(192, 4611686029227387904), (200, 0), (208, 540000000), (216, 669600000), (224, 540000000),
      (104, 539000000), (112, 540000000), (120, 540000000), (128, 669600000)])] :=
  (settle_pieces .refresh moved .one (cash := 499000000) (s := ⟨579000000, 0, 0, 1010⟩)
    (s' := ⟨579000000, 0, 579000000, 1010⟩)
    (g := ⟨579000000, 0, 539000000, 1010⟩)
    (av := [(360, 0), (368, 1520000000), (376, 0), (384, 80000000)])
    (rv := [(56, 4611686029227387904), (64, 0), (72, 540000000), (80, 669600000), (88, 540000000)])
    (sums := [540000000, 540000000, 669600000])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem ann_computed : settleOut .refresh moved .one = some (annMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ ann_words]
  decide +kernel

theorem bob_words : (Settling.walk .refresh).eval (seenBy .refresh higher .two) higher.slot = .ok [
    (market, [(360, 10000000), (368, 1600000000), (376, 0), (384, 0)]),
    (bob, [(192, 4611686007527387904), (200, 0), (208, 545000000), (216, 675800000), (224, 539000000),
      (104, 0), (112, 539000000), (120, 545000000), (128, 675800000)])] :=
  (settle_pieces .refresh higher .two (cash := 129000000) (s := ⟨129000000, 0, 0, 1011⟩)
    (s' := ⟨129000000, 0, 129000000, 1011⟩)
    (g := ⟨129000000, 0, 0, 1011⟩)
    (av := [(360, 10000000), (368, 1600000000), (376, 0), (384, 0)])
    (rv := [(56, 4611686007527387904), (64, 0), (72, 545000000), (80, 675800000), (88, 539000000)])
    (sums := [539000000, 545000000, 675800000])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem bob_computed : settleOut .refresh higher .two = some (bobMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ bob_words]
  decide +kernel

theorem again_words : (Settling.walk .refresh).eval (seenBy .refresh bobFresh .one) bobFresh.slot = .ok [
    (market, [(360, 0), (368, 1600000000), (376, 0), (384, 0)]),
    (ann, [(192, 4611686029327387904), (200, 0), (208, 545000000), (216, 675800000), (224, 545000000),
      (104, 544000000), (112, 545000000), (120, 545000000), (128, 675800000)])] :=
  (settle_pieces .refresh bobFresh .one (cash := 539000000) (s := ⟨549000000, 0, 0, 1011⟩)
    (s' := ⟨549000000, 0, 549000000, 1011⟩)
    (g := ⟨549000000, 0, 544000000, 1011⟩)
    (av := [(360, 0), (368, 1600000000), (376, 0), (384, 0)])
    (rv := [(56, 4611686029327387904), (64, 0), (72, 545000000), (80, 675800000), (88, 545000000)])
    (sums := [545000000, 545000000, 675800000])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem again_computed : settleOut .refresh bobFresh .one = some (againMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ again_words]
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
