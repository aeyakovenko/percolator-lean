import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeAttempts

/-! # Op 15 in every table after the first three -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem laterRows : TradeAttempts.LaterRows Percolator.Core.program IxOp.takeover :=
  .takes Percolator.Core.itself takes

end Percolator.Core.Proofs.TakeoverAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverAttempts.firstRows"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverAttempts.laterRows"
