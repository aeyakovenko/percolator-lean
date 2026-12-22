import Percolator.Core.Proofs.WithdrawReachNVStep8A
import Percolator.Core.Proofs.WithdrawReachNVStep8B
import Percolator.Core.Proofs.WithdrawReachNVStep8C
import Percolator.Core.Proofs.WithdrawReachNVStep8D

/-!
# Percolator.Core.Proofs.WithdrawReachNVStep8

Kernel re-execution of transactions of the #347 witness trace, one leaf module per step so that each
build stays small.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

theorem wd_eq : stepOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000) = true := by
  have hAll : (List.range msW.length).all
      (slotOk L7 L8 msW [abiWOwnerKey] (withdrawIx 40_000)) = true := by
    change [0, 1, 2, 3, 4, 5, 6, 7].all _ = true
    simp only [List.all_cons, List.all_nil, wd_slot0, wd_slot1, wd_slot2, wd_slot3, wd_slot4,
      wd_slot5, wd_slot6, wd_slot7, Bool.and_true]
  unfold stepOk
  dsimp only
  rw [wd_run, hAll, wd_outer]
  rfl

end Percolator.Core.Proofs.WithdrawReachNV
