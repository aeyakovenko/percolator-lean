import Percolator.Core.Proofs.StoryCompare
import Percolator.Core.Proofs.TakeoverExample

/-!
# One history of Core: a takeover

The kernel runs the calculation of each call once, on the accounts of its stage.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The takeover -/

def takeoverMoves : List Move :=
  [⟨market, bobFresh.market, taken.market⟩, ⟨cleo, bobFresh.cleo, taken.cleo⟩, ⟨bob, bobFresh.bob, taken.bob⟩]

theorem takeover_computed : takeoverOut bobFresh .two .three 0xFFFFFFFFFFFFFFFF =
    some (takeoverMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  unfold takeoverOut outOf
  simp only [TakeoverExample.beforeFast.2, TakeoverExample.afterFast.2]
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
