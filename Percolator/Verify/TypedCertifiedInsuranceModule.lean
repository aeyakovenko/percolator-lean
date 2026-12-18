import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractInsuranceSpecs

/- Checked InsuranceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractInsuranceSpecs (compiled_withdraw_timer_gate compiled_withdraw_consumes_pending
  compiled_withdraw_exact_payout
  compiled_withdraw_live_binds_marketId
  insuranceModule_requestWithdraw_mismatched_marketId_zero_cap)
def expectedElfSize : Nat := 28056
def expectedSha256Hex : String := "6602dad35552568a7d97a3d61a654cad4724868d32cfb650bab12ac0fd111164"
def rows : OpcodeRows :=
  [(0, handleInitPool), (1, handleDeposit),
    (2, handleWithdraw), (3, handleCloseReceipt),
    (4, handleRequestWithdraw), (5, handleCancelWithdraw)]
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    InsuranceModule.dispatch input s = selectOp rows PErr.invalidInstruction op input s :=
  dispatchRows_eq rows PErr.invalidInstruction hOp
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `Withdraw` (Op 2, insurance and buffer pools): a succeeding withdrawal passes the timer
    gate, consumes the pending request, pays the exact pro-rata payout and binds a paying market to the pool's
    `marketId`. -/
theorem certified_insuranceModule_withdraw_sound
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 888 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleWithdraw x.ptr s = .ok () post) :
    InsuranceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (compiled_withdraw_timer_gate hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_consumes_pending hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_exact_payout hLo hHi hK hRun) ∧
      type_of% (compiled_withdraw_live_binds_marketId hLo hHi hK hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ⟨compiled_withdraw_timer_gate hLo hHi hK hRun,
      compiled_withdraw_consumes_pending hLo hHi hK hRun,
      compiled_withdraw_exact_payout hLo hHi hK hRun,
      compiled_withdraw_live_binds_marketId hLo hHi hK hRun⟩

/-- Certified-ELF `RequestWithdraw` (Op 4): a mismatched `marketId` forces `exitCapPayout = 0`. -/
theorem certified_insuranceModule_requestWithdraw_sound
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s) (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 48 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleRequestWithdraw x.ptr s = .ok () post) :
    InsuranceModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun)

/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_insuranceModule_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    ((dispatch_eq_of_opcode hOp).trans (selectOp_past hGe (by decide))) (by decide)

theorem certified_insuranceModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert InsuranceModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
