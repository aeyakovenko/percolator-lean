import LeanSVM.Verify.TypedRecord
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

end Percolator.InsuranceModule.Rec
