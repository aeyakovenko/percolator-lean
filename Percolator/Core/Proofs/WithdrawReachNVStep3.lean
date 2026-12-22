import Percolator.Core.Proofs.WithdrawReachNVData

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep3

Kernel re-execution of transactions of the #347 witness trace, one leaf module per step so that each
build stays small.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem p1_eq : stepOk L2 L3 nvMs1 [abiWOwnerKey] nvIx1 = true := by decide +kernel

end Percolator.Core.Proofs.WithdrawReachNV
