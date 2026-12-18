import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.AbstractCompanionSuite

/- Checked PercolatorVault handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedPercolatorVault
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.AbstractCompanionSuite (percolatorVault_deposit_withdraw_nav_bounds)
def expectedElfSize : Nat := 69120
def expectedSha256Hex : String := "abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2"
def rows : OpcodeRows :=
  [(0, handleInitVault), (1, handleSetVaultMatcher),
    (2, handleDepositVault), (3, handleWithdrawVault),
    (4, handleVaultTakeoverLiquidate), (5, handleRequestWithdrawVault),
    (6, handleCancelWithdrawVault), (7, handleRequestVaultAmmExit),
    (8, handleCancelVaultAmmExit), (9, handleSettleMaturedWithdrawVault)]
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    PercolatorVault.dispatch input s = selectOp rows PErr.invalidInstruction op input s :=
  dispatchRows_eq rows PErr.invalidInstruction hOp
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `DepositVault` (Op 2): a succeeding deposit passed `DepositChecks` (fresh-receipt signer
    and fresh, positive-PnL-free NAV). -/
theorem certified_percolatorVault_deposit_sound
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hRun : handleDepositVault x.ptr s = .ok () post) :
    PercolatorVault.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((percolatorVault_deposit_withdraw_nav_bounds (t := post)).1 hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ((percolatorVault_deposit_withdraw_nav_bounds (t := post)).1 hRun)

/-- Certified-ELF `WithdrawVault` (Op 3): a succeeding withdrawal passed `WithdrawChecks` (share and NAV
    bounds, queue-capped payout and the `20%` exit gate). -/
theorem certified_percolatorVault_withdraw_sound
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s) (hOp : OpcodeInput 3 x.ptr s)
    (hRun : handleWithdrawVault x.ptr s = .ok () post) :
    PercolatorVault.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((percolatorVault_deposit_withdraw_nav_bounds (s := s)).2 hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ((percolatorVault_deposit_withdraw_nav_bounds (s := s)).2 hRun)

/-- Unknown opcodes (`op ≥ 10`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_percolatorVault_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 10 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    ((dispatch_eq_of_opcode hOp).trans (selectOp_past hGe (by decide))) (by decide)

theorem certified_percolatorVault_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert PercolatorVault.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedPercolatorVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedPercolatorVault."
