import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeAttempts

/-! # Op 15 in every table after the first three -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem routed : Attempt.Routes Percolator.Core.program IxOp.takeover Impl.TakeoverProgram.entry :=
  Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem laterRows : TradeAttempts.LaterRows Impl.TakeoverProgram.entry IxOp.takeover := .takes routed takes

end Percolator.Core.Proofs.TakeoverAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverAttempts.firstRows"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverAttempts.laterRows"
