import Percolator.Core.Proofs.WithdrawReachNVData

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep8A

Kernel re-execution of `WithdrawCollateral`. It reads back a 976-byte portfolio, so it is checked in
several modules to keep each build in memory.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem wd_run : WitnessAuto.stepOk (Percolator.Core.dispatch ACC_MEM_LO
    (serializeTx (mk L7) msW [abiWOwnerKey] (withdrawIx 40_000) abiVaultPid)) = true := by
  decide +kernel
theorem wd_outer : listEq (L7.filter (fun a => !(msW.map TxAccMeta.key).contains a.key))
    (L8.filter (fun a => !(msW.map TxAccMeta.key).contains a.key)) = true := by decide +kernel
theorem wd_slot0 : slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) 0 = true := by decide +kernel
theorem wd_slot2 : slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) 2 = true := by decide +kernel
theorem wd_slot4 : slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) 4 = true := by decide +kernel
theorem wd_slot6 : slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) 6 = true := by decide +kernel
theorem wd_slot7 : slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) 7 = true := by decide +kernel

end Percolator.Core.Proofs.WithdrawReachNV
