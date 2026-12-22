import Percolator.Core.Proofs.WithdrawReachNVData

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep7C

Kernel re-execution of the opening `Trade`. It writes two 976-byte portfolios, so it is checked in
several modules to keep each build in memory.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem tr_slot2 : slotOk L6 L7 msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000) 2 = true := by decide +kernel

end Percolator.Core.Proofs.WithdrawReachNV
