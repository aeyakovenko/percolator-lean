import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.CancelPromises
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.CancelWitness

Op 5 `CancelWithdraw`: a cancellation that works (`Works`). With it every promise of `Audit/InsuranceCancel.lean` is
proved.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.CancelWitness

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Abi

/-- A receipt with 1,000 shares, 400 of them requested at slot 20. -/
def queued : Chain := mkInsChain 80
  [mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 400 120 20 2_000, mkSysAcct insOwnerKey 500_000]

theorem queued_bounds : AgaveTxBounds queued [⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩] [insOwnerKey] ⟨#[5]⟩ :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : (queued.acctOrEmpty m.key).data.size ≤ 10_000) (by decide)

def attempt : Cancel where
  c := queued
  pid := insPid
  sg := [insOwnerKey]
  ix := ⟨#[5]⟩
  cpi := defaultCpiHandler
  linked := []
  receipt := ⟨insReceiptKey, true⟩
  owner := ⟨insOwnerKey, false⟩
  bounds := queued_bounds
  isCancel := by decide +kernel

theorem works : Cancel.Works := by
  refine ⟨attempt, CancelPromises.owner_can_always_cancel attempt (by decide +kernel) (.head _) (by decide)
    ?_ (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem cancel_promises : Cancel.Promises :=
  ⟨CancelPromises.nothing_left_out, CancelPromises.only_the_owner, CancelPromises.request_is_gone,
    CancelPromises.receipt_stays, CancelPromises.nothing_else_changes, CancelPromises.owner_can_always_cancel, works⟩

end Percolator.Insurance.Proofs.CancelWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.Cancel"
