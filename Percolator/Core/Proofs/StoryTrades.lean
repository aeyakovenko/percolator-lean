import Percolator.Core.Proofs.StoryCompare
import Percolator.Core.Proofs.TradeOp11Chain

/-!
# One history of Core: the two trades

The kernel runs the calculation of each call once, on the accounts of its stage.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The trade -/

def tradeMoves : List Move :=
  [⟨market, priced.market, traded.market⟩, ⟨ann, priced.ann, traded.ann⟩, ⟨bob, priced.bob, traded.bob⟩]

theorem trade_computed : tradeOut priced .one .two [.one] [1000000000] =
    some (tradeMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  unfold tradeOut outOf
  simp only [TradeOp11.Example.beforeFast.2, TradeOp11.Example.afterFast.2]
  decide +kernel

/-! ### The trade in the second market -/

def crossMoves : List Move := [⟨second, bothPriced.second, crossed.second⟩, ⟨ann, bothPriced.ann, crossed.ann⟩,
  ⟨cleo, bothPriced.cleo, crossed.cleo⟩]

theorem cross_computed : tradeOut bothPriced .one .three [.one, .two] [0, 10000000] =
    some (crossMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  unfold tradeOut outOf
  simp only [TradeOp11.Example.beforeFast.2, TradeOp11.Example.afterFast.2]
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
