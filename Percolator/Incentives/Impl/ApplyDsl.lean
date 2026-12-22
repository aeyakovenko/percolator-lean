import Percolator.Incentives.Impl.DslKit
import Percolator.Governance.Impl.Layout

/-!
# Percolator.Incentives.Impl.ApplyDsl

DSL read phases, post-clock checks and word writes of Op 4 (`ApplyGovProposal`). The module keeps the
account and PDA guards, the clock read, the branch on `actionKind`, and the `u32`, `u8` and pubkey stores.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Query
open Percolator.IncentivesModule
open Percolator.GovernanceModule (GovProposal)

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

/-- Op 4 reads. Accounts: `0: cfg`, `1: prop`, `2: applied`. -/
@[inline] def applyReadQ : Query (Fin 3) 0 ApplyRead := do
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

/-- `AddTarget`: room in the weight reserve. Accounts: `0: cfg`. Returns the new reserve. -/
@[inline] def addReserveQ (newValue : UInt64) : Query (Fin 1) 0 UInt64 := do
  let reserve ← Query.word 0 IncentiveConfig.weightReserveOff
  let newReserve ← Query.add reserve newValue
  Query.check (newReserve <= BPS_DEN) IErr.badParams
  return newReserve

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

/-- `SetTargetWeight`: the stored weight pair and the reserve. -/
structure SetWeightRead where
  active   : UInt64
  pending  : UInt64
  activate : UInt64
  reserve  : UInt64

/-- `SetTargetWeight`: reads and the grace check. Accounts: `0: cfg`, `1: target`. -/
@[inline] def setWeightQ (currentEpoch : UInt64) (promotableNow : UInt64 → UInt64 → Bool) :
    Query (Fin 2) 0 SetWeightRead := do
  let active ← Query.word 1 IncentiveTarget.activeWeightOff
  let pending ← Query.word 1 IncentiveTarget.pendingWeightOff
  let activate ← Query.word 1 IncentiveTarget.pendingActivateEpochOff
  Query.check (promotableNow activate currentEpoch) IErr.graceOpen
  let reserve ← Query.word 0 IncentiveConfig.weightReserveOff
  return ⟨active, pending, activate, reserve⟩

/-- `SetTargetWeight`: the target's new weight pair. -/
@[inline] def setWeightWrites (effActive newValue activateEpoch proposalId : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff proposalId
    |>.put IncentiveTarget.pendingActivateEpochOff activateEpoch
    |>.put IncentiveTarget.pendingWeightOff newValue
    |>.put IncentiveTarget.activeWeightOff effActive

/-- `SetMintRate`: the config's new rate pair. -/
@[inline] def setRateWrites (effActive newValue activateEpoch proposalId : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveConfig.pendingMintPropIdOff proposalId
    |>.put IncentiveConfig.pendingMintActivateEpochOff activateEpoch
    |>.put IncentiveConfig.pendingMintBpsOff newValue
    |>.put IncentiveConfig.activeMintBpsOff effActive

end Percolator.Incentives.Impl
