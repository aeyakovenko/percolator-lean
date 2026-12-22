import Percolator.Incentives.Impl.DslKit

/-!
# Percolator.Incentives.Impl.InitDsl

DSL instruction decoding and word writes of Op 0 (`InitIncentives` and its genesis targets) and the
instruction decoding of Op 5 (`AllocRecord`). The module keeps the account, mint and PDA guards, the clock
read, the System CPIs, and the `u32`, `u8` and pubkey stores.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Query
open Percolator.IncentivesModule

/-- Frozen schedule arguments of Op 0. -/
structure InitArgs where
  initMint   : UInt64
  ramp       : UInt64
  terminal   : UInt64
  epochLen   : UInt64
  delay      : UInt64
  maxTargets : UInt64

/-- Op 0 schedule arguments and their bounds. -/
@[inline] def initArgsQ : Query (Fin 1) 0 InitArgs := do
  let initMint ← Query.argAt 1
  let ramp ← Query.argAt 9
  let terminal ← Query.argAt 17
  let epochLen ← Query.argAt 25
  let delay ← Query.argAt 33
  let maxTargets ← Query.argAt 41
  Query.check (initMint > 0 && initMint <= terminal) IErr.badParams
  Query.check (epochLen >= 2 && delay >= 1) IErr.badParams
  Query.check (maxTargets >= 1 && maxTargets <= MAX_TARGETS) IErr.badParams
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

/-- Genesis target words: immediately active weight, index and no pending change. -/
@[inline] def genesisTargetWrites (weight idx : UInt64) : Writes :=
  Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff 0
    |>.put IncentiveTarget.targetIndexOff idx
    |>.put IncentiveTarget.pendingActivateEpochOff 0
    |>.put IncentiveTarget.pendingWeightOff 0
    |>.put IncentiveTarget.activeWeightOff weight

/-- Op 5 arguments: the record kind and the rent to fund. -/
@[inline] def allocArgsQ : Query (Fin 1) 0 (UInt8 × UInt64) := do
  let kind ← Query.argByteAt 1
  let lamports ← Query.argAt 2
  Query.check (kind <= 3) IErr.badParams
  return (kind, lamports)

end Percolator.Incentives.Impl
