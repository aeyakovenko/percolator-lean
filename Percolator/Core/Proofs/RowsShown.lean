import Percolator.Core.Proofs.TradeAttempts

/-!
# What is still to be shown of the handlers of Op 11, 23 and 15

One statement for each of the three: an accepted attempt is a `Done` of a trade or of a takeover, the right ones
signed, and it changes no record of another DEX. The rows of the table for the three follow from these.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Proofs.TradeAttempts

/-- The three statements. -/
structure RowsShown : Prop where
  trade : ∀ d : Attempt Impl.Trade.entry IxOp.trade 0, d.ok → Trades d
  withMatcher : ∀ d : Attempt Impl.TradeWithMatcher.entry IxOp.tradeWithMatcher 0, d.ok → Trades d
  takeover : ∀ d : Attempt Impl.TakeoverProgram.entry IxOp.takeover 0, d.ok → Takes d

end Percolator.Core.Proofs
