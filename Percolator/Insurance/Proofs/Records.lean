import LeanSVM.Verify.TypedRecord
import LeanSVM.Verify.TransactionHandler
import Percolator.Insurance.Impl.Records

/-!
# Percolator.Insurance.Proofs.Records

The statements about the insurance records, and their match to the offsets.
-/
set_option autoImplicit false

namespace Percolator.InsuranceModule.Rec

svm_record_theorems Receipt
svm_record_theorems Pool

/-- Size, marker and every field offset are those of `InsRecOff`. -/
theorem Receipt.layout :
    Receipt.size = InsRecOff.size ∧
    Receipt.marker = Percolator.InsuranceModule.MAGIC_INS_RECPT ∧
    Receipt.sharesOff = InsRecOff.shares ∧
    Receipt.poolOff = InsRecOff.pool ∧
    Receipt.ownerOff = InsRecOff.owner ∧
    Receipt.lastDepositSlotOff = InsRecOff.lastDepositSlot ∧
    Receipt.pendingWithdrawSharesOff = InsRecOff.pendingWithdrawShares ∧
    Receipt.withdrawUnlockSlotOff = InsRecOff.withdrawUnlockSlot ∧
    Receipt.startSlotOff = InsRecOff.startSlot ∧
    Receipt.withdrawRequestSlotOff = InsRecOff.withdrawRequestSlot ∧
    Receipt.exitCapPayoutOff = InsRecOff.exitCapPayout ∧
    Receipt.minSharesOff = InsRecOff.minShares := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Size, marker and every field offset are those of `InsPoolOff`. -/
theorem Pool.layout :
    Pool.size = InsPoolOff.size ∧
    Pool.marker = Percolator.InsuranceModule.MAGIC_INS_POOL ∧
    Pool.bumpOff = InsPoolOff.bump ∧
    Pool.poolKindOff = InsPoolOff.poolKind ∧
    Pool.cooldownSlotsOff = InsPoolOff.cooldownSlots ∧
    Pool.totalSharesOff = InsPoolOff.totalShares ∧
    Pool.percolatorProgOff = InsPoolOff.percolatorProg ∧
    Pool.dexOff = InsPoolOff.dex ∧
    Pool.marketOff = InsPoolOff.market ∧
    Pool.quoteMintOff = InsPoolOff.quoteMint ∧
    Pool.withdrawDelaySlotsOff = InsPoolOff.withdrawDelaySlots ∧
    Pool.marketIdOff = InsPoolOff.marketId := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify in
/-- A handler that writes one receipt, which is one of its declared accounts, writes nowhere else. -/
theorem Receipt.one_safe {len : UInt64} {n : Nat} {α β : Type} (h : Handler 1 (Fin n) len α β) {target : Fin n}
    (targets : h.targets = fun _ => target) (listed : (target, Receipt.account { writable := true }) ∈ h.specs)
    (fits : ∀ i a slot b, HandlerContract.Contract.Fits Receipt.size.toNat (h.fields i a slot b).words) :
    h.toUpdateN.Safe := by
  refine h.toVerifiedHandlerN.safe (tSpecs := fun _ => Receipt.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun i => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ a slot b _ _ _ _ _ i => fits i a slot b)
  rw [show h.toVerifiedHandlerN.targets i = target from congrFun targets i]
  exact listed

end Percolator.InsuranceModule.Rec
