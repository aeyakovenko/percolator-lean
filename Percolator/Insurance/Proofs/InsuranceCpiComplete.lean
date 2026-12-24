import Percolator.Insurance.Audit.InsuranceAll
import Percolator.Insurance.Proofs.CancelPromises
import Percolator.Insurance.Proofs.DepositRealCore
import Percolator.Insurance.Proofs.EarningStarts
import Percolator.Insurance.Proofs.ExitExamples
import Percolator.Insurance.Proofs.InsuranceCoreDistinct
import Percolator.Insurance.Proofs.InsuranceCpiNVWdr
import Percolator.Insurance.Proofs.InsuranceExitNV
import Percolator.Insurance.Proofs.InsuranceOwnerFrame
import Percolator.Insurance.Proofs.InsuranceShareLedger

/-!
# Percolator.Insurance.Proofs.InsuranceCpiComplete

All of `InsuranceCpiPromises`, over the deployed `Percolator.InsuranceModule.dispatch`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs

open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator.Insurance.Audit

theorem failedCallChangesNothing : FailedCallChangesNothing := by
  intro c pid ms sg ix cpi h
  unfold insCpiOk HandlerContract.Contract.succeeded at h
  unfold runInsCpi executeChainTxnWithCpi
  split at h
  · cases h
  · next hE => simp only [hE]

theorem insurance_cpi_complete : InsuranceCpiPromises := by
  unfold InsuranceCpiPromises
  exact ⟨DepositRealCore.deposit_promises, ExitExamples.request_promises, CancelPromises.cancel_promises,
    ExitExamples.forfeit_promises, failedCallChangesNothing,
    withdraw_cash_only_and_bounds, withdraw_rejects_invalid_call, withdraw_live, delayed_exit_live,
    dispatch_rejects_unknown_opcode, ins_owned_typed_genesis, share_ledger_genesis, owner_only_receipt_frame,
    EarningStarts.earning_starts_now,
    withdraw_cash_only_and_bounds_nv, withdraw_rejects_invalid_call_nv,
    withdraw_live_nv, delayed_exit_live_nv, dispatch_rejects_unknown_opcode_nv, ins_owned_typed_genesis_nv,
    share_ledger_genesis_nv, owner_only_receipt_frame_nv, earning_starts_now_nv⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
