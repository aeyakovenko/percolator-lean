import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractIncentivesSpecs

/- Checked IncentivesModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIncentivesModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.AbstractIncentivesSpecs (incentives_claimEpoch_strictly_bounded)
def expectedElfSize : Nat := 38680
def expectedSha256Hex : String := "4fc407a4b1f345e4b75f1a47e54785d0bbde15d1c88465f23157016cbc02b8e5"
def rows : OpcodeRows :=
  [(0, handleInitWithGenesisTargets),
    (1, handleInitEpochPool), (2, handleSubmitReceipt),
    (3, handleClaimEpoch), (4, handleApplyGovProposal),
    (5, handleAllocRecord), (6, handleCloseReceiptCheckpoint),
    (7, handleCloseAppliedProposal), (8, handleVetoPendingActivation)]
theorem dispatch_eq_of_opcode : Dispatches IncentivesModule.dispatch rows IErr.badOp :=
  @dispatchRows_eq rows IErr.badOp
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `ClaimEpoch` (Op 3): a succeeding claim is owner-signed, unclaimed, past the claim-open
    slot, pays `score * cap / totalScore` and stays inside the epoch mint cap
    (`incentives_claimEpoch_strictly_bounded`). -/
theorem certified_incentivesModule_claimEpoch_sound
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s) (hOp : OpcodeInput 3 x.ptr s)
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleClaimEpoch x.ptr s = .ok () post) :
    HandlerGuarantee IncentivesModule.entrypoint obs post
      (incentives_claimEpoch_strictly_bounded x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Unknown opcodes (`op ≥ 9`) halt with `IErr.badOp` (`≠ 0`) on the checked ELF. -/
theorem certified_incentivesModule_unknown_opcode_rejects :
    RejectsFrom art IncentivesModule.dispatch IErr.badOp 9 :=
  dispatch_eq_of_opcode.rejectsFrom (by decide) (by decide)

theorem certified_incentivesModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert IncentivesModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedIncentivesModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
