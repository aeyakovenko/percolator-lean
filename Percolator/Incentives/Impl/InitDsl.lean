import Percolator.Incentives.Impl.DslKit

/-!
# Percolator.Incentives.Impl.InitDsl

Declarative DSL guard, decode and `VerifiedPostStage` commit stages of Op 0 (`InitIncentives` and its
genesis targets) and the argument decoder of Op 5 (`AllocRecord`).
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Svm.DeclStage
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslPostStage
open Percolator.IncentivesModule

/-- Op 0 config signer/writable guard. Accounts: `0: cfg`. -/
@[inline] def initCfgPermQ : Query (Fin 1) 0 Unit := do
  Query.check (← Query.signer 0) Err.missingRequiredSignature
  Query.check (← Query.writable 0) Err.invalidAccountData

/-- Frozen schedule arguments of Op 0. -/
structure InitArgs where
  initMint   : UInt64
  ramp       : UInt64
  terminal   : UInt64
  epochLen   : UInt64
  delay      : UInt64
  maxTargets : UInt64

/-- Op 0 schedule arguments, bounds, and mint-authority option check. Accounts: `0: cfg`, `1: mint`. -/
@[inline] def initArgsQ : Query (Fin 2) 0 InitArgs := do
  let initMint ← Query.argAt 1
  let ramp ← Query.argAt 9
  let terminal ← Query.argAt 17
  let epochLen ← Query.argAt 25
  let delay ← Query.argAt 33
  let maxTargets ← Query.argAt 41
  Query.check (initMint > 0 && initMint <= terminal) IErr.badParams
  Query.check (epochLen >= 2 && delay >= 1) IErr.badParams
  Query.check (maxTargets >= 1 && maxTargets <= MAX_TARGETS) IErr.badParams
  Query.check ((← Query.tag 1 0) == 1) IErr.authMismatch
  return ⟨initMint, ramp, terminal, epochLen, delay, maxTargets⟩

/-- Op 0 config words: schedule, genesis slot, initial rate and empty counters. -/
@[inline] def initCfgWrites (a : InitArgs) (nowSlot : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveConfig.weightReserveOff 0
    |>.put IncentiveConfig.pendingMintPropIdOff 0
    |>.put IncentiveConfig.targetCountOff 0
    |>.put IncentiveConfig.pendingMintActivateEpochOff 0
    |>.put IncentiveConfig.pendingMintBpsOff 0
    |>.put IncentiveConfig.activeMintBpsOff BPS_DEN
    |>.put IncentiveConfig.maxTargetsOff a.maxTargets
    |>.put IncentiveConfig.activationDelayEpochsOff a.delay
    |>.put IncentiveConfig.genesisSlotOff nowSlot
    |>.put IncentiveConfig.epochLenSlotsOff a.epochLen
    |>.put IncentiveConfig.terminalEpochMintOff a.terminal
    |>.put IncentiveConfig.rampStepOff a.ramp
    |>.put IncentiveConfig.initEpochMintOff a.initMint

/-- Op 0 declarative post-stage: writes the `IncentiveConfig` schedule words. Accounts: `0: cfg (W)`. -/
@[inline] def initCfgCommit (a : InitArgs) (nowSlot : UInt64) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => initCfgWrites a nowSlot)

/-- Flattened Op 0 `IncentiveConfig` commit stage (exact store order). -/
@[inline] def initCfgStage (a : InitArgs) (bump : UInt8) (nowSlot : UInt64)
    (cfg mint : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  IncentiveConfig.set_magic cData INC_CFG_MAGIC
  IncentiveConfig.set_version cData 1
  IncentiveConfig.set_pdaBump cData bump
  IncentiveConfig.copy_govProgram cData (ix.ptr + 49)
  IncentiveConfig.copy_govRealm cData (ix.ptr + 81)
  unroll_post_stage [initCfgCommit, initCfgWrites]
    ((initCfgCommit a nowSlot).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 cfg) ix progId))
  IncentiveConfig.copy_mint cData (AccountView.keyPtr mint)

/-- Genesis target words: immediately active weight, index and no pending change. -/
@[inline] def genesisTargetWrites (weight idx : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff 0
    |>.put IncentiveTarget.targetIndexOff idx
    |>.put IncentiveTarget.pendingActivateEpochOff 0
    |>.put IncentiveTarget.pendingWeightOff 0
    |>.put IncentiveTarget.activeWeightOff weight

/-- Genesis target declarative post-stage: writes the weight and index words. Accounts: `0: target (W)`. -/
@[inline] def genesisTargetCommit (weight idx : UInt64) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => genesisTargetWrites weight idx)

/-- Flattened genesis target commit stage (exact store order). -/
@[inline] def genesisTargetStage (kind : UInt8) (weight idx : UInt64)
    (cfg target : AccountView) (ixEntry progId : Ptr) : SolanaM Unit := do
  let tData := AccountView.dataPtr target
  IncentiveTarget.set_magic tData INC_TARGET_MAGIC
  IncentiveTarget.set_targetKind tData kind
  IncentiveTarget.copy_cfg tData (AccountView.keyPtr cfg)
  IncentiveTarget.copy_targetKey tData (ixEntry + 1)
  IncentiveTarget.copy_receiptProgram tData (ixEntry + 33)
  unroll_post_stage [genesisTargetCommit, genesisTargetWrites]
    ((genesisTargetCommit weight idx).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 target) ⟨ixEntry, 73⟩ progId))

/-- Op 5 arguments: the record kind and the rent to fund. -/
@[inline] def allocArgsQ : Query (Fin 1) 0 (UInt8 × UInt64) := do
  let kind ← Query.argByteAt 1
  let lamports ← Query.argAt 2
  Query.check (kind <= 3) IErr.badParams
  return (kind, lamports)

end Percolator.Incentives.Impl
