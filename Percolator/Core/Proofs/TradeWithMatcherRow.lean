import Percolator.Core.Proofs.TradeWithMatcherAttempts
import Percolator.Core.Proofs.TradeAttempts

/-! # Op 23 in every table after the first three -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem routed : Attempt.Routes Percolator.Core.program IxOp.tradeWithMatcher Impl.TradeWithMatcher.entry :=
  Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem laterRows : TradeAttempts.LaterRows Impl.TradeWithMatcher.entry IxOp.tradeWithMatcher := .trades routed trades

end Percolator.Core.Proofs.TradeWithMatcherAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAttempts.firstRows"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAttempts.laterRows"
