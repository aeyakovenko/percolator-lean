import Percolator.Core.Proofs.WithdrawReachNVStep7A
import Percolator.Core.Proofs.WithdrawReachNVStep7B
import Percolator.Core.Proofs.WithdrawReachNVStep7C
import Percolator.Core.Proofs.WithdrawReachNVStep7D

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep7

Kernel re-execution of transactions of the #347 witness trace, one leaf module per step so that each
build stays small.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem tr_eq :
    stepOk L6 L7 msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000) = true := by
  have hAll : (List.range msT.length).all
      (slotOk L6 L7 msT [abiWOwnerKey] (tradeIx 0 1000 1_000_000)) = true := by
    change [0, 1, 2, 3, 4, 5].all _ = true
    simp only [List.all_cons, List.all_nil, tr_slot0, tr_slot1, tr_slot2, tr_slot3, tr_slot4,
      tr_slot5, Bool.and_true]
  unfold stepOk
  dsimp only
  rw [tr_run, hAll, tr_outer]
  rfl

end Percolator.Core.Proofs.WithdrawReachNV
