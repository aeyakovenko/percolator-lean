import Percolator.Core.Proofs.WithdrawReachNVData

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep7A

Kernel re-execution of the opening `Trade`. It writes two 976-byte portfolios, so it is checked in
several modules to keep each build in memory.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem tr_run : WitnessAuto.stepOk (Percolator.Core.dispatch ACC_MEM_LO
    (serializeTx (mk L6) msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000) abiVaultPid)) = true := by
  decide +kernel
theorem tr_outer : listEq (L6.filter (fun a => !(msT.map TxAccMeta.key).contains a.key))
    (L7.filter (fun a => !(msT.map TxAccMeta.key).contains a.key)) = true := by decide +kernel
theorem tr_slot0 : slotOk L6 L7 msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000) 0 = true := by decide +kernel
theorem tr_slot3 : slotOk L6 L7 msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000) 3 = true := by decide +kernel
theorem tr_slot5 : slotOk L6 L7 msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000) 5 = true := by decide +kernel

end Percolator.Core.Proofs.WithdrawReachNV
