import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractInsuranceSpecs

/- Checked InsuranceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open Percolator Percolator.InsuranceModule LeanSVM.Verify.CheckedDispatch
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
theorem dispatch_eq_of_opcode : Dispatches InsuranceModule.dispatch rows PErr.invalidInstruction :=
  @dispatchRows_eq rows PErr.invalidInstruction
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)

/-- Certified-ELF `Withdraw` (Op 2, insurance and buffer pools): a succeeding withdrawal passes the timer
    gate, consumes the pending request, pays the exact pro-rata payout and binds a paying market to the pool's
    `marketId`. -/
theorem certified_insuranceModule_withdraw_sound (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 888 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleWithdraw x.ptr s = .ok () post) :
    HandlerGuarantee InsuranceModule.entrypoint obs post
      (And.intro (compiled_withdraw_timer_gate hLo hHi hK hRun)
        (And.intro (compiled_withdraw_consumes_pending hLo hHi hK hRun)
          (And.intro (compiled_withdraw_exact_payout hLo hHi hK hRun)
            (compiled_withdraw_live_binds_marketId hLo hHi hK hRun)))) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `RequestWithdraw` (Op 4): a mismatched `marketId` forces `exitCapPayout = 0`. -/
theorem certified_insuranceModule_requestWithdraw_sound (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 48 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleRequestWithdraw x.ptr s = .ok () post) :
    HandlerGuarantee InsuranceModule.entrypoint obs post
      (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_insuranceModule_unknown_opcode_rejects :
    RejectsFrom art InsuranceModule.dispatch PErr.invalidInstruction 6 :=
  dispatch_eq_of_opcode.rejectsFrom (by decide) (by decide)

theorem certified_insuranceModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert InsuranceModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
