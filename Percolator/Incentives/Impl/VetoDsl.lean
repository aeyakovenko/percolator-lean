import Percolator.Incentives.Impl.DslKit

/-!
# Percolator.Incentives.Impl.VetoDsl

Declarative DSL guard, read, compute and `VerifiedPostStage` / `VerifiedPostStageN 2` commit stages of
Op 8 (`VetoPendingActivation`).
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

/-- Proposal and schedule words of Op 8. -/
structure VetoRead where
  actionKind : UInt8
  proposalId : UInt64
  epochLen   : UInt64
  genesis    : UInt64

/-- Op 8 pre-clock guards (gov proposal header/realm/vetoed) and schedule reads.
    Accounts: `0: cfg (W)`, `1: origProp`. -/
@[inline] def vetoGateQ : Query (Fin 2) 0 VetoRead := do
  Query.check (← Query.same (.owner 1) (.field 0 IncentiveConfig.govProgramOff)) IErr.notGovernance
  Query.check ((← Query.size 1) == GovProposal.size) IErr.notGovernance
  Query.check ((← Query.tag 1 GovProposal.magicOff) == GOV_PROP_MAGIC) IErr.notGovernance
  Query.check (← Query.same (.field 1 GovProposal.realmOff) (.field 0 IncentiveConfig.govRealmOff))
    IErr.notGovernance
  Query.check ((← Query.byte 1 GovProposal.passedOff) == 2) IErr.notPassed
  let actionKind ← Query.byte 1 GovProposal.actionKindOff
  let proposalId ← Query.word 1 GovProposal.proposalIdOff
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
  return ⟨actionKind, proposalId, epochLen, genesis⟩

/-- Flattened Op 8 guard + read stage. -/
@[inline] def vetoGateStage (cfg origProp : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM VetoRead :=
  unroll_handler [vetoGateQ]
    (vetoGateQ.run (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg origProp) ix progId))

/-- The epoch in progress at `nowSlot`. -/
@[inline] def vetoEpoch (r : VetoRead) (nowSlot : UInt64) : Scalar UInt64 := do
  Scalar.require (r.epochLen > 0 && nowSlot >= r.genesis) IErr.epochNotOpen
  return (nowSlot - r.genesis) / r.epochLen

/-- The pending mint rate belongs to this proposal and is not yet active. Accounts: `0: cfg`. -/
@[inline] def vetoRateQ (currentEpoch proposalId : UInt64) : Query (Fin 1) 0 Unit := do
  let activate ← Query.word 0 IncentiveConfig.pendingMintActivateEpochOff
  let propId ← Query.word 0 IncentiveConfig.pendingMintPropIdOff
  Query.check (activate > currentEpoch) IErr.badParams
  Query.check (propId == proposalId) IErr.badParams

/-- Clear the pending mint rate words. -/
@[inline] def clearPendingRateWrites : Writes :=
  Writes.nil
    |>.put IncentiveConfig.pendingMintPropIdOff 0
    |>.put IncentiveConfig.pendingMintActivateEpochOff 0
    |>.put IncentiveConfig.pendingMintBpsOff 0

/-- Op 8 `SetMintRate` veto declarative post-stage. Accounts: `0: cfg (W)`. -/
@[inline] def vetoRateCommit (currentEpoch proposalId : UInt64) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => vetoRateQ currentEpoch proposalId)
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => clearPendingRateWrites)

/-- Flattened Op 8 `SetMintRate` veto stage. -/
def vetoRateStage (currentEpoch proposalId : UInt64) (cfg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit :=
  unroll_post_stage [vetoRateCommit, vetoRateQ, clearPendingRateWrites]
    ((vetoRateCommit currentEpoch proposalId).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 cfg) ix progId))

/-- Op 8 target writability and config binding guard. Accounts: `0: cfg`, `1: target (W)`. -/
@[inline] def vetoTargetGuardQ : Query (Fin 2) 0 Unit := do
  Query.check (← Query.writable 1) Err.invalidAccountData
  Query.check (← Query.same (.field 1 IncentiveTarget.cfgOff) (.account 0)) IErr.cfgMismatch

/-- Flattened Op 8 target guard stage. -/
@[inline] def vetoTargetGuardStage (cfg target : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit :=
  unroll_handler [vetoTargetGuardQ]
    (vetoTargetGuardQ.run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))

/-- Target weights and the reserve before a weight veto. -/
structure VetoWeights where
  activate : UInt64
  active   : UInt64
  pending  : UInt64
  reserve  : UInt64

/-- The pending weight belongs to this proposal and is not yet active. Accounts: `0: cfg`, `1: target`. -/
@[inline] def vetoWeightQ (currentEpoch proposalId : UInt64) : Query (Fin 2) 0 VetoWeights := do
  let activate ← Query.word 1 IncentiveTarget.pendingActivateEpochOff
  let propId ← Query.word 1 IncentiveTarget.pendingPropIdOff
  Query.check (activate > currentEpoch) IErr.badParams
  Query.check (propId == proposalId) IErr.badParams
  let active ← Query.word 1 IncentiveTarget.activeWeightOff
  let pending ← Query.word 1 IncentiveTarget.pendingWeightOff
  let reserve ← Query.word 0 IncentiveConfig.weightReserveOff
  return ⟨activate, active, pending, reserve⟩

/-- Clear the pending weight words of a target. -/
@[inline] def clearPendingWeightWrites : Writes :=
  Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff 0
    |>.put IncentiveTarget.pendingActivateEpochOff 0
    |>.put IncentiveTarget.pendingWeightOff 0

/-- Op 8 `AddTarget` veto step 1: clears target magic and pending weight, and decrements
    `cfg.targetCount`. Accounts: `0: cfg (W)`, `1: target (W)`. -/
@[inline] def vetoAddClearCommit (newCount : UInt64) :
    VerifiedPostStageN 2 (Fin 2) 0 Unit UInt64 Unit :=
  VerifiedPostStageN.mk2
    (prefixStage := fun _ => Pure.pure ())
    (t₁ := 1) (t₂ := 0)
    (read := fun _ => Query.word 1 0)
    (compute := fun _ _ _ => Pure.pure ())
    (f₁ := fun _ tW0 _ _ => clearPendingWeightWrites |> putU32 0 0 tW0 0)
    (f₂ := fun _ _ _ _ => Writes.nil |>.put IncentiveConfig.targetCountOff newCount)

/-- Op 8 `SetTargetWeight` veto step 1: clears pending weight on `target`.
    Accounts: `0: cfg (W)`, `1: target (W)`. -/
@[inline] def vetoWeightClearCommit : VerifiedPostStage (Fin 2) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 1)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => clearPendingWeightWrites)

/-- Op 8 weight-veto step 2: releases `cfg.weightReserve` from `oldBound` back to `active`.
    Accounts: `0: cfg (W)`, `1: target (W)`. -/
@[inline] def vetoReserveCommit (w : VetoWeights) : VerifiedPostStage (Fin 2) 0 Unit Unit UInt64 :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => do
      let oldBound := targetWeightBound w.active w.pending w.activate
      let rem ← scalarSub w.reserve oldBound IErr.badParams
      Scalar.add rem w.active)
    (fields := fun _ _ _ newReserve => Writes.nil |>.put IncentiveConfig.weightReserveOff newReserve)

/-- A vetoed `AddTarget` must still have weight zero. Returns the target count. -/
@[inline] def vetoAddQ : Query (Fin 2) 0 UInt64 := do
  let activeW ← Query.word 1 IncentiveTarget.activeWeightOff
  let count ← Query.word 0 IncentiveConfig.targetCountOff
  Query.check (activeW == 0) IErr.badParams
  return count

/-- Flattened Op 8 `AddTarget` veto stage. -/
def vetoAddStage (currentEpoch proposalId : UInt64) (cfg target : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let w ← unroll_handler [vetoWeightQ]
    ((vetoWeightQ currentEpoch proposalId).run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))
  let count ← unroll_handler [vetoAddQ]
    (vetoAddQ.run (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))
  let newCount ← checkedSub64 count 1 IErr.badParams
  unroll_post_stage [vetoAddClearCommit, clearPendingWeightWrites, putU32]
    ((vetoAddClearCommit newCount).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))
  unroll_post_stage [vetoReserveCommit, scalarSub]
    ((vetoReserveCommit w).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))

/-- Flattened Op 8 `SetTargetWeight` veto stage. -/
def vetoWeightStage (currentEpoch proposalId : UInt64) (cfg target : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let w ← unroll_handler [vetoWeightQ]
    ((vetoWeightQ currentEpoch proposalId).run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))
  unroll_post_stage [vetoWeightClearCommit, clearPendingWeightWrites]
    (vetoWeightClearCommit.run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))
  unroll_post_stage [vetoReserveCommit, scalarSub]
    ((vetoReserveCommit w).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec2 cfg target) ix progId))

end Percolator.Incentives.Impl
