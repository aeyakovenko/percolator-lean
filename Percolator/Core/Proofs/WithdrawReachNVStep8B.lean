import Percolator.Core.Proofs.WithdrawReachNVData

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep8B

Kernel re-execution of `WithdrawCollateral`. It reads back a 976-byte portfolio, so it is checked in
several modules to keep each build in memory.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem wd_slot1 : slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) 1 = true := by decide +kernel

end Percolator.Core.Proofs.WithdrawReachNV
