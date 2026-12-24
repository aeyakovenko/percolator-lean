import Percolator.Core.Proofs.StoryCompare

/-!
# One history of Core: two refreshes

The kernel runs the calculation of each call once, on the accounts of its stage.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The refreshes -/

def annMoves : List Move := [⟨market, moved.market, annFresh.market⟩, ⟨ann, moved.ann, annFresh.ann⟩]
def bobMoves : List Move := [⟨market, annFresh.market, bobFresh.market⟩, ⟨bob, annFresh.bob, bobFresh.bob⟩]

theorem ann_words : (Settling.walk .refresh).eval (seenBy .refresh moved .one) moved.slot = .ok [
    (market, [(360, 0), (368, 1520000000), (376, 0), (384, 80000000)]),
    (ann, [(192, 4611686029227387904), (200, 0), (208, 540000000), (216, 648000000), (224, 540000000),
      (104, 539000000), (112, 540000000), (120, 540000000), (128, 648000000)])] :=
  (settle_pieces .refresh moved .one (cash := 499000000) (s := ⟨579000000, 0, 0, 1010⟩)
    (s' := ⟨579000000, 0, 579000000, 1010⟩)
    (g := ⟨579000000, 0, 539000000, 1010⟩)
    (av := [(360, 0), (368, 1520000000), (376, 0), (384, 80000000)])
    (rv := [(56, 4611686029227387904), (64, 0), (72, 540000000), (80, 648000000), (88, 540000000)])
    (sums := [540000000, 540000000, 648000000])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem ann_computed : settleOut .refresh moved .one = some (annMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ ann_words]
  decide +kernel

theorem bob_words : (Settling.walk .refresh).eval (seenBy .refresh annFresh .two) annFresh.slot = .ok [
    (market, [(360, 0), (368, 1600000000), (376, 0), (384, 0)]),
    (bob, [(192, 4611686007627387904), (200, 0), (208, 540000000), (216, 648000000), (224, 529000000),
      (104, 0), (112, 529000000), (120, 540000000), (128, 648000000)])] :=
  (settle_pieces .refresh annFresh .two (cash := 109000000) (s := ⟨109000000, 0, 0, 1010⟩)
    (s' := ⟨109000000, 0, 109000000, 1010⟩)
    (g := ⟨109000000, 0, 0, 1010⟩)
    (av := [(360, 0), (368, 1600000000), (376, 0), (384, 0)])
    (rv := [(56, 4611686007627387904), (64, 0), (72, 540000000), (80, 648000000), (88, 529000000)])
    (sums := [529000000, 540000000, 648000000])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem bob_computed : settleOut .refresh annFresh .two = some (bobMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ bob_words]
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
