import Percolator.Core.Proofs.TradeWithMatcherAttempts
import Percolator.Core.Proofs.TradeAttempts

/-! # Op 23 in every table after the first three -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem laterRows : TradeAttempts.LaterRows Percolator.Core.program IxOp.tradeWithMatcher :=
  .trades Percolator.Core.itself trades fun _ _ other => absurd rfl other

end Percolator.Core.Proofs.TradeWithMatcherAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAttempts.firstRows"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAttempts.laterRows"
