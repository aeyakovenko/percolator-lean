import Percolator.Incentives.Impl.DslKit

/-!
# Percolator.Incentives.Impl.ApplyDsl

Declarative DSL guard, read, compute and `VerifiedPostStage` / `VerifiedPostStageN 2` commit stages of
Op 4 (`ApplyGovProposal`, `AddTarget`, `SetTargetWeight`, `SetMintRate`).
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
open Percolator.GovernanceModule (GovProposal GOV_PROP_MAGIC)

/-- Proposal, config and replay-marker values of Op 4. -/
structure ApplyRead where
  actionKind    : UInt8
  targetKind    : UInt8
  newValue      : UInt64
  proposalId    : UInt64
  votingEndSlot : UInt64
  epochLen      : UInt64
  genesis       : UInt64
  delay         : UInt64
  maxTargets    : UInt64
  count         : UInt64
  active        : UInt64
  pending       : UInt64
  activate      : UInt64
  appliedFlag   : UInt8

/-- Op 4 pre-PDA guards and reads. Accounts: `0: cfg (W)`, `1: prop`, `2: applied (W)`. -/
@[inline] def applyReadQ : Query (Fin 3) 0 ApplyRead := do
  Query.check (← Query.same (.owner 1) (.field 0 IncentiveConfig.govProgramOff)) IErr.notGovernance
  Query.check ((← Query.size 1) == GovProposal.size) IErr.notGovernance
  Query.check ((← Query.tag 1 GovProposal.magicOff) == GOV_PROP_MAGIC) IErr.notGovernance
  Query.check (← Query.same (.field 1 GovProposal.realmOff) (.field 0 IncentiveConfig.govRealmOff))
    IErr.notGovernance
  Query.check ((← Query.byte 1 GovProposal.passedOff) == 1) IErr.notPassed
  let actionKind ← Query.byte 1 GovProposal.actionKindOff
  let targetKind ← Query.byte 1 GovProposal.targetKindOff
  let newValue ← Query.word 1 GovProposal.newValueOff
  let proposalId ← Query.word 1 GovProposal.proposalIdOff
  let votingEndSlot ← Query.word 1 GovProposal.votingEndSlotOff
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
  let delay ← Query.word 0 IncentiveConfig.activationDelayEpochsOff
  let maxTargets ← Query.word 0 IncentiveConfig.maxTargetsOff
  let count ← Query.word 0 IncentiveConfig.targetCountOff
  let active ← Query.word 0 IncentiveConfig.activeMintBpsOff
  let pending ← Query.word 0 IncentiveConfig.pendingMintBpsOff
  let activate ← Query.word 0 IncentiveConfig.pendingMintActivateEpochOff
  let appliedFlag ← Query.byte 2 AppliedProposal.appliedOff
  return ⟨actionKind, targetKind, newValue, proposalId, votingEndSlot, epochLen, genesis, delay, maxTargets,
    count, active, pending, activate, appliedFlag⟩

/-- Flattened Op 4 guard + read stage. -/
@[inline] def applyReadStage (cfg prop applied : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM ApplyRead :=
  unroll_handler [applyReadQ]
    (applyReadQ.run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslMultiWrite.vec3 cfg prop applied) ix progId))

/-- Op 4 post-clock checks. Returns the current epoch, whether the previous epoch's grace window is over,
    and the activation epoch. -/
@[inline] def applyCompute (r : ApplyRead) (nowSlot : UInt64) : Scalar (UInt64 × Bool × UInt64) := do
  let deadline ← applyDeadlineScalar r.votingEndSlot r.delay r.epochLen
  Scalar.require (r.appliedFlag == 0) IErr.alreadyApplied
  Scalar.require (r.epochLen > 0 && nowSlot >= r.genesis) IErr.epochNotOpen
  Scalar.require (r.delay >= 1 && r.newValue <= BPS_DEN) IErr.badParams
  Scalar.require (nowSlot < deadline) IErr.proposalExpired
  let currentEpoch := (nowSlot - r.genesis) / r.epochLen
  let graceOver := (nowSlot - r.genesis) % r.epochLen >= submitGraceSlots r.epochLen
  let activateEpoch ← Scalar.add currentEpoch r.delay
  return (currentEpoch, graceOver, activateEpoch)

/-- Op 4 replay-marker `proposalId` commit (`AppliedProposal`). Accounts: `0: applied (W)`. -/
@[inline] def appliedIdCommit (proposalId : UInt64) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => Writes.nil |>.put AppliedProposal.proposalIdOff proposalId)

/-- Flattened Op 4 `AppliedProposal` commit stage (exact store order). -/
@[inline] def appliedStage (proposalId : UInt64) (cfg prop applied : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let aData := AccountView.dataPtr applied
  AppliedProposal.set_magic aData INC_APPLIED_MAGIC
  AppliedProposal.set_applied aData 1
  AppliedProposal.copy_cfg aData (AccountView.keyPtr cfg)
  AppliedProposal.copy_proposalKey aData (AccountView.keyPtr prop)
  unroll_post_stage [appliedIdCommit]
    ((appliedIdCommit proposalId).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 applied) ix progId))

/-- `AddTarget`: the new target's weight, index and proposal words. -/
@[inline] def addTargetWrites (newValue activateEpoch count proposalId : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff proposalId
    |>.put IncentiveTarget.targetIndexOff count
    |>.put IncentiveTarget.pendingActivateEpochOff activateEpoch
    |>.put IncentiveTarget.pendingWeightOff newValue
    |>.put IncentiveTarget.activeWeightOff 0

/-- `AddTarget`: the config's target count and reserve. -/
@[inline] def addConfigWrites (count newReserve : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveConfig.weightReserveOff newReserve
    |>.put IncentiveConfig.targetCountOff (count + 1)

/-- `AddTarget` guard + reserve stage. Accounts: `0: cfg (W)`, `1: target (W)`. -/
@[inline] def addTargetGuardQ (count maxTargets newValue : UInt64) (targetKind : UInt8) :
    Query (Fin 2) 0 UInt64 := do
  Query.check ((← Query.tag 1 IncentiveTarget.magicOff) == 0) Err.accountAlreadyInitialized
  Query.check (targetKind <= 4) IErr.badParams
  Query.check (count < maxTargets && maxTargets <= MAX_TARGETS) IErr.targetsFull
  let reserve ← Query.word 0 IncentiveConfig.weightReserveOff
  let newReserve ← Query.add reserve newValue
  Query.check (newReserve <= BPS_DEN) IErr.badParams
  return newReserve

/-- `AddTarget` target words declarative post-stage. Accounts: `0: target (W)`. -/
@[inline] def addTargetTgtCommit (newValue activateEpoch count proposalId : UInt64) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => addTargetWrites newValue activateEpoch count proposalId)

/-- `AddTarget` config declarative post-stage. Accounts: `0: cfg (W)`. -/
@[inline] def addTargetCfgCommit (count newReserve : UInt64) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => addConfigWrites count newReserve)

/-- Flattened `AddTarget` commit stage (exact store order). -/
@[inline] def addTargetStage (count maxTargets newValue activateEpoch proposalId : UInt64)
    (targetKind : UInt8) (cfg target : AccountView) (pData progId : Ptr) : SolanaM Unit := do
  let propSlice : LeanSVM.ByteSlice := ⟨pData, GovProposal.size⟩
  let newReserve ← unroll_handler [addTargetGuardQ]
    ((addTargetGuardQ count maxTargets newValue targetKind).run
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) propSlice progId))
  let tData := AccountView.dataPtr target
  IncentiveTarget.set_magic tData INC_TARGET_MAGIC
  IncentiveTarget.set_targetKind tData targetKind
  IncentiveTarget.copy_cfg tData (AccountView.keyPtr cfg)
  IncentiveTarget.copy_targetKey tData (pData + GovProposal.targetKeyOff)
  IncentiveTarget.copy_receiptProgram tData (pData + GovProposal.receiptProgramOff)
  unroll_post_stage [addTargetTgtCommit, addTargetWrites]
    ((addTargetTgtCommit newValue activateEpoch count proposalId).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 target) propSlice progId))
  unroll_post_stage [addTargetCfgCommit, addConfigWrites]
    ((addTargetCfgCommit count newReserve).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 cfg) propSlice progId))

/-- `SetTargetWeight`: the stored weight pair and the reserve. -/
structure SetWeightRead where
  active   : UInt64
  pending  : UInt64
  activate : UInt64
  reserve  : UInt64

/-- `SetTargetWeight`: the target's new weight pair. -/
@[inline] def setWeightWrites (effActive newValue activateEpoch proposalId : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff proposalId
    |>.put IncentiveTarget.pendingActivateEpochOff activateEpoch
    |>.put IncentiveTarget.pendingWeightOff newValue
    |>.put IncentiveTarget.activeWeightOff effActive

/-- `SetTargetWeight` pre-key guards. Accounts: `0: cfg (W)`, `1: target (W)`. -/
@[inline] def setWeightGuardQ : Query (Fin 2) 0 Unit := do
  Query.check (← Query.writable 1) Err.invalidAccountData
  Query.check (← Query.same (.field 1 IncentiveTarget.cfgOff) (.account 0)) IErr.cfgMismatch

/-- `SetTargetWeight` two-target declarative post-stage. Accounts: `0: cfg (W)`, `1: target (W)`.
    `pData` points to the `GovProposal` account data. -/
@[inline] def setWeightCommit (pData newValue currentEpoch activateEpoch proposalId : UInt64)
    (graceOver : Bool) : VerifiedPostStageN 2 (Fin 2) 0 Unit SetWeightRead (UInt64 × UInt64) :=
  VerifiedPostStageN.mk2
    (prefixStage := fun p => do
      setWeightGuardQ.run p
      SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot 1)) (pData + GovProposal.targetKeyOff))
        IErr.cfgMismatch)
    (t₁ := 1) (t₂ := 0)
    (read := fun _ => do
      let active ← Query.word 1 IncentiveTarget.activeWeightOff
      let pending ← Query.word 1 IncentiveTarget.pendingWeightOff
      let activate ← Query.word 1 IncentiveTarget.pendingActivateEpochOff
      Query.check (activate == 0 || activate != currentEpoch || graceOver) IErr.graceOpen
      let reserve ← Query.word 0 IncentiveConfig.weightReserveOff
      return ⟨active, pending, activate, reserve⟩)
    (compute := fun _ w _ => do
      let oldBound := targetWeightBound w.active w.pending w.activate
      let effActive := effValue w.active w.pending w.activate currentEpoch
      let newBound := if newValue > effActive then newValue else effActive
      let remaining ← scalarSub w.reserve oldBound IErr.badParams
      let newReserve ← Scalar.add remaining newBound
      Scalar.require (newReserve <= BPS_DEN) IErr.badParams
      return (effActive, newReserve))
    (f₁ := fun _ _ _ out => setWeightWrites out.1 newValue activateEpoch proposalId)
    (f₂ := fun _ _ _ out => Writes.nil |>.put IncentiveConfig.weightReserveOff out.2)

/-- Flattened `SetTargetWeight` two-target commit stage. -/
@[inline] def setWeightStage (newValue currentEpoch activateEpoch proposalId : UInt64)
    (graceOver : Bool) (cfg target : AccountView) (pData progId : Ptr) : SolanaM Unit :=
  unroll_post_stage [setWeightCommit, setWeightGuardQ, setWeightWrites, scalarSub]
    ((setWeightCommit pData newValue currentEpoch activateEpoch proposalId graceOver).run
      VerifiedHandler.noClock
          (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target)
            ⟨pData, GovProposal.size⟩ progId))

/-- `SetMintRate`: the config's new rate pair. -/
@[inline] def setRateWrites (effActive newValue activateEpoch proposalId : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveConfig.pendingMintPropIdOff proposalId
    |>.put IncentiveConfig.pendingMintActivateEpochOff activateEpoch
    |>.put IncentiveConfig.pendingMintBpsOff newValue
    |>.put IncentiveConfig.activeMintBpsOff effActive

/-- `SetMintRate` declarative post-stage. Accounts: `0: cfg (W)`. -/
@[inline] def setRateCommit (r : ApplyRead) (currentEpoch activateEpoch : UInt64)
    (graceOver : Bool) : VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ =>
      Scalar.require (r.activate == 0 || r.activate != currentEpoch || graceOver) IErr.graceOpen)
    (fields := fun _ _ _ _ =>
      setRateWrites (effValue r.active r.pending r.activate currentEpoch) r.newValue
        activateEpoch r.proposalId)

/-- Flattened `SetMintRate` commit stage. -/
def setRateStage (r : ApplyRead) (currentEpoch activateEpoch : UInt64)
    (graceOver : Bool) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit :=
  unroll_post_stage [setRateCommit, setRateWrites]
    ((setRateCommit r currentEpoch activateEpoch graceOver).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 cfg) ix progId))

end Percolator.Incentives.Impl
