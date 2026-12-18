import LeanSVM.Verify.SplTransport
import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedRewardModuleSpecs

/- Checked RewardModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedRewardModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTransport
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.RewardModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedRewardModuleSpecs (rewardModule_init_pins_authorities
  rewardModule_deposit_claim_conserved rewardModule_startEpoch_requires_vault_owner)
def expectedElfSize : Nat := 38752
def expectedSha256Hex : String := "a661b73a8ce77df98e3a20077fd57682261d83591d57ff34133efe365c827694"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    RewardModule.entrypoint input s = (0, post) ↔ RewardModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitReward), (1, handleStartEpoch),
    (2, handleSubmitBid), (3, handleSettleEpoch), (4, handleClaimQuote)]
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    RewardModule.dispatch input s = selectOp rows PErr.invalidInstruction op input s :=
  dispatchRows_eq rows PErr.invalidInstruction hOp
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Certified-ELF `InitReward` (Op 0): a succeeding init is signed by a fresh program-owned config and pins
    the DEX, market, Percolator program and reward-authority PDA (`rewardModule_init_pins_authorities`). -/
theorem certified_rewardModule_init_sound
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s) (hOp : OpcodeInput 0 x.ptr s)
    (hLo : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleInitReward x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (rewardModule_init_pins_authorities x.ptr s post hLo hHi hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (rewardModule_init_pins_authorities x.ptr s post hLo hHi hRun)

/-- Certified-ELF `StartEpoch` (Op 1): binds all 5 `RewardCfg` pubkeys and verifies `quoteVault`
    length (`≥ 165`) and owner (`rewAuthPda.key`) (`rewardModule_startEpoch_requires_vault_owner`, `#224`). -/
theorem certified_rewardModule_startEpoch_sound
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s) (hOp : OpcodeInput 1 x.ptr s)
    (hRun : handleStartEpoch x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (rewardModule_startEpoch_requires_vault_owner x.ptr s post hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    (rewardModule_startEpoch_requires_vault_owner x.ptr s post hRun)

/-- Entrypoint-level `StartEpoch` (Op 1) anti-spoof authorization via `entry_ok_iff` and
    `dispatch_eq_of_opcode` (`#224`). -/
theorem rewardModule_entrypoint_startEpoch_requires_vault_owner {input : Ptr} {s post : SvmState}
    (hOp : OpcodeInput 1 input s) (hEntry : RewardModule.entrypoint input s = (0, post)) :
    type_of% (rewardModule_startEpoch_requires_vault_owner input s post
      ((dispatch_eq_of_opcode hOp).symm.trans (entry_ok_iff.mp hEntry))) :=
  rewardModule_startEpoch_requires_vault_owner input s post
    ((dispatch_eq_of_opcode hOp).symm.trans (entry_ok_iff.mp hEntry))

/-- Certified-ELF `SubmitBid` (Op 2): a succeeding bid is bidder-signed against the live, unsettled active
    epoch (`rewardModule_deposit_claim_conserved`). -/
theorem certified_rewardModule_submitBid_sound
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hRun : handleSubmitBid x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((rewardModule_deposit_claim_conserved x.ptr s post post post).1 hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ((rewardModule_deposit_claim_conserved x.ptr s post post post).1 hRun)

/-- Certified-ELF `ClaimQuote` (Op 4): a succeeding claim is signed by the receipt's bidder against a
    settled epoch and the pinned quote vault (`rewardModule_deposit_claim_conserved`). -/
theorem certified_rewardModule_claimQuote_sound
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s) (hOp : OpcodeInput 4 x.ptr s)
    (hRun : handleClaimQuote x.ptr s = .ok () post) :
    RewardModule.entrypoint x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧
      type_of% ((rewardModule_deposit_claim_conserved x.ptr s post post post).2.1 hRun) :=
  cursor_sound art obs ((dispatch_eq_of_opcode hOp).trans hRun)
    ((rewardModule_deposit_claim_conserved x.ptr s post post post).2.1 hRun)

/-- Unknown opcodes (`op ≥ 5`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_rewardModule_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 5 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    ((dispatch_eq_of_opcode hOp).trans (selectOp_past hGe (by decide))) (by decide)

theorem certified_rewardModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert RewardModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedRewardModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedRewardModule."
