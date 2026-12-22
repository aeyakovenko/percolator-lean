import Percolator.Incentives.Impl.DslKit
import Percolator.Governance.Impl.Layout

/-!
# Percolator.Incentives.Impl.VetoDsl

DSL read phases and word writes of Op 8 (`VetoPendingActivation`). The module keeps the account guards,
the branch on `actionKind`, the clock read and the `u32` magic store.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Query
open Percolator.IncentivesModule
open Percolator.GovernanceModule (GovProposal)

/-- Proposal and schedule words of Op 8. -/
structure VetoRead where
  actionKind : UInt8
  proposalId : UInt64
  epochLen   : UInt64
  genesis    : UInt64

/-- The proposal is vetoed, then the schedule reads. Accounts: `0: cfg`, `1: origProp`. -/
@[inline] def vetoGateQ : Query (Fin 2) 0 VetoRead := do
  Query.check ((← Query.byte 1 GovProposal.passedOff) == 2) IErr.notPassed
  let actionKind ← Query.byte 1 GovProposal.actionKindOff
  let proposalId ← Query.word 1 GovProposal.proposalIdOff
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
  return ⟨actionKind, proposalId, epochLen, genesis⟩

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

/-- Clear the pending mint rate. -/
@[inline] def clearPendingRate (data : Ptr) : SolanaM Unit :=
  (Writes.nil
    |>.put IncentiveConfig.pendingMintPropIdOff 0
    |>.put IncentiveConfig.pendingMintActivateEpochOff 0
    |>.put IncentiveConfig.pendingMintBpsOff 0).emit data (pure ())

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

/-- A vetoed `AddTarget` must still have weight zero. Returns the target count. -/
@[inline] def vetoAddQ : Query (Fin 2) 0 UInt64 := do
  let activeW ← Query.word 1 IncentiveTarget.activeWeightOff
  let count ← Query.word 0 IncentiveConfig.targetCountOff
  Query.check (activeW == 0) IErr.badParams
  return count

/-- Clear the pending weight of a target. -/
@[inline] def clearPendingWeight (data : Ptr) : SolanaM Unit :=
  (Writes.nil
    |>.put IncentiveTarget.pendingPropIdOff 0
    |>.put IncentiveTarget.pendingActivateEpochOff 0
    |>.put IncentiveTarget.pendingWeightOff 0).emit data (pure ())

end Percolator.Incentives.Impl
