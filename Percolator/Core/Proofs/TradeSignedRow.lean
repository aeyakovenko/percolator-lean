import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeAttempts

/-! # Op 11 in every table after the first three -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem laterRows : TradeAttempts.LaterRows Percolator.Core.program IxOp.trade :=
  .trades Percolator.Core.itself trades fun d ok _ => silent d ok

end Percolator.Core.Proofs.TradeSignedAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedAttempts.firstRows"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedAttempts.laterRows"
