import Percolator.Insurance.Proofs.EverybodyOutPool
import Percolator.Insurance.Audit.InsuranceAll
import Percolator.Insurance.Proofs.DepositRealCore
import Percolator.Insurance.Proofs.EarningPromises
import Percolator.Insurance.Proofs.HistoryExample
import Percolator.Insurance.Proofs.Program
import Percolator.Insurance.Proofs.ShareFloor
import Percolator.Insurance.Proofs.ShareRun
import Percolator.Insurance.Proofs.ShareRunExample
import Percolator.Insurance.Proofs.WithdrawRealCore

/-! Every promise of the insurance program is proved. -/

namespace Percolator.Insurance.Proofs

theorem insurance_promises : Audit.InsurancePromises :=
  ⟨InitPoolPromises.promises, DepositRealCore.deposit_promises, WithdrawRealCore.promises, ClosePromises.close_promises,
    ExitExamples.request_promises, CancelPromises.cancel_promises, ExitExamples.forfeit_promises,
    Program.onlyListed, HistoryExample.history_promises,
    ShareInsurance.insuranceNeverFalls, ShareLoan.resolvingLosesTheLoan, ShareInsurance.resolvedNeverFalls,
    ShareBuffer.bufferFallsOnlyByLosses, ShareBuffer.bufferNeverFallsOtherwise, ShareLoan.theKeyStays,
    ShareFloor.cashStaysAboveTheLimit, ShareRun.nobodyGetsLessByWaiting, ShareRun.waitingGainsOnlyRounding,
    EverybodyOutPool.everybodyLeavesThePool⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
