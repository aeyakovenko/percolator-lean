import Percolator.Proofs.ChecksInsideForms
import Percolator.Insurance.Proofs.CancelRun
import Percolator.Insurance.Proofs.CloseRun
import Percolator.Insurance.Proofs.DepositAllowed
import Percolator.Insurance.Proofs.ForfeitRun
import Percolator.Insurance.Proofs.InitPoolPromises
import Percolator.Insurance.Proofs.RequestRun
import Percolator.Insurance.Proofs.WithdrawAllowed

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Insurance.Proofs

namespace ChecksInside.Insurance

theorem initInsuranceRow : ChecksInside initInsuranceEntry := by
  have same : initInsuranceEntry = CheckedDispatch.exactly InitPool.count
      (Handler.createEntry (newPool .insurance) (initPool .insurance) PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ (InitPoolPromises.bounded .insurance))

theorem withdrawInsuranceRow : ChecksInside withdrawInsuranceEntry := by
  have same : withdrawInsuranceEntry = CheckedDispatch.exactly Withdraw.count
      (Handler.signedEntry ((poolSigns .insurance).storedBump Withdraw.pool Pool.bumpOff) (withdraw .insurance)
        (withdrawCpi .insurance) (dupErr := PErr.aliasedAccounts)) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signedCall _ _ _ _ _ _ _ (WithdrawAllowed.bounded .insurance))

theorem initBufferRow : ChecksInside initBufferEntry := by
  have same : initBufferEntry = CheckedDispatch.exactly InitPool.count
      (Handler.createEntry (newPool .buffer) (initPool .buffer) PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.create _ _ _ (InitPoolPromises.bounded .buffer))

theorem withdrawBufferRow : ChecksInside withdrawBufferEntry := by
  have same : withdrawBufferEntry = CheckedDispatch.exactly Withdraw.count
      (Handler.signedEntry ((poolSigns .buffer).storedBump Withdraw.pool Pool.bumpOff) (withdraw .buffer)
        (withdrawCpi .buffer) (dupErr := PErr.aliasedAccounts)) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signedCall _ _ _ _ _ _ _ (WithdrawAllowed.bounded .buffer))

theorem depositRow : ChecksInside depositEntry := by
  rw [DepositRun.depositEntry_eq]
  exact .exactly _ _ (.handler _ _ DepositAllowed.bounded)

theorem closeReceiptRow : ChecksInside closeReceiptEntry := by
  rw [CloseRun.closeReceiptEntry_eq]
  exact .exactly _ _ (.handler _ _ CloseRun.close_bounded)

theorem requestRow : ChecksInside requestEntry := by
  rw [RequestRun.requestEntry_eq]
  exact .exactly _ _ (.handler _ _ RequestRun.request_bounded)

theorem cancelRow : ChecksInside cancelEntry := by
  rw [CancelRun.cancelEntry_eq]
  exact .exactly _ _ (.handler _ _ CancelRun.cancel_bounded)

theorem forfeitRow : ChecksInside forfeitEntry := by
  rw [ForfeitRun.forfeitEntry_eq]
  exact .exactly _ _ (.handler _ _ ForfeitRun.forfeit_bounded)

end ChecksInside.Insurance

theorem insuranceChecksInside : InsuranceChecksInside := by
  unfold InsuranceChecksInside
  rw [dispatch_rows]
  refine .table _ _ fun r member => ?_
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChecksInside.Insurance.initInsuranceRow
  · exact ChecksInside.Insurance.depositRow
  · exact ChecksInside.Insurance.withdrawInsuranceRow
  · exact ChecksInside.Insurance.closeReceiptRow
  · exact ChecksInside.Insurance.requestRow
  · exact ChecksInside.Insurance.cancelRow
  · exact ChecksInside.Insurance.forfeitRow
  · exact ChecksInside.Insurance.initBufferRow
  · exact ChecksInside.Insurance.withdrawBufferRow

end Percolator
