import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeAttempts

/-! # Op 11 in every table after the first three -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem routed : Attempt.Routes Percolator.Core.program IxOp.trade Impl.Trade.entry :=
  Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem laterRows : TradeAttempts.LaterRows Impl.Trade.entry IxOp.trade := .trades routed trades

end Percolator.Core.Proofs.TradeSignedAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedAttempts.firstRows"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedAttempts.laterRows"
