import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedRewardModuleSpecs

/- Checked RewardModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedRewardModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTransport
open Percolator Percolator.RewardModule LeanSVM.Verify.CheckedDispatch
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
theorem dispatch_eq_of_opcode : Dispatches RewardModule.dispatch rows PErr.invalidInstruction :=
  @dispatchRows_eq rows PErr.invalidInstruction
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art RewardModule.dispatch lowerPriv x s)

/-- Certified-ELF `InitReward` (Op 0): a succeeding init is signed by a fresh program-owned config and pins
    the DEX, market, Percolator program and reward-authority PDA (`rewardModule_init_pins_authorities`). -/
theorem certified_rewardModule_init_sound (hOp : OpcodeInput 0 x.ptr s)
    (hLo : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleInitReward x.ptr s = .ok () post) :
    HandlerGuarantee RewardModule.entrypoint obs post (rewardModule_init_pins_authorities x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `StartEpoch` (Op 1): binds all 5 `RewardCfg` pubkeys and verifies `quoteVault`
    length (`≥ 165`) and owner (`rewAuthPda.key`) (`rewardModule_startEpoch_requires_vault_owner`, `#224`). -/
theorem certified_rewardModule_startEpoch_sound (hOp : OpcodeInput 1 x.ptr s)
    (hRun : handleStartEpoch x.ptr s = .ok () post) :
    HandlerGuarantee RewardModule.entrypoint obs post
      (rewardModule_startEpoch_requires_vault_owner x.ptr s post hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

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
theorem certified_rewardModule_submitBid_sound (hOp : OpcodeInput 2 x.ptr s)
    (hRun : handleSubmitBid x.ptr s = .ok () post) :
    HandlerGuarantee RewardModule.entrypoint obs post
      ((rewardModule_deposit_claim_conserved x.ptr s post post post).1 hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `ClaimQuote` (Op 4): a succeeding claim is signed by the receipt's bidder against a
    settled epoch and the pinned quote vault (`rewardModule_deposit_claim_conserved`). -/
theorem certified_rewardModule_claimQuote_sound (hOp : OpcodeInput 4 x.ptr s)
    (hRun : handleClaimQuote x.ptr s = .ok () post) :
    HandlerGuarantee RewardModule.entrypoint obs post
      ((rewardModule_deposit_claim_conserved x.ptr s post post post).2.1 hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Unknown opcodes (`op ≥ 5`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_rewardModule_unknown_opcode_rejects :
    RejectsFrom art RewardModule.dispatch PErr.invalidInstruction 5 :=
  dispatch_eq_of_opcode.rejectsFrom (by decide) (by decide)

theorem certified_rewardModule_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert RewardModule.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedRewardModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedRewardModule."
