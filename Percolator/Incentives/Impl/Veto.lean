import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.DispatchRows
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.Veto

Ops 8, 10 and 11: a vetoed proposal cancels a pending rate, a pending weight or an added target.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

accounts VetoRateAcc := cfg, prop
accounts VetoWeightAcc := cfg, prop, target
accounts VetoAddAcc := cfg, prop, target, payer

/-- A proposal account of this distributor's governance. Its owner and lamports are checked in `read`. -/
@[inline] def proposalSpec {ι : Type} : AccountSpec ι :=
  { minSize := 144, exactSize := some 144, tag := some (0, 0x50525647) }

/-! ### Veto a rate. Data: `[8]`. -/

structure RateView where
  genesis : UInt64
  len : UInt64
  activate : UInt64

open VetoRateAcc in
@[inline] def vetoRate (_ : UInt64) : Handler 1 (Fin VetoRateAcc.count) 1 RateView Unit where
  targets := fun _ => cfg
  specs := [(cfg, IncentiveConfig.account { writable := true }), (prop, proposalSpec)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (.owner prop) (IncentiveConfig.q.govProgram cfg)) notOwner
    check ((← lamports prop) != 0) notOwner
    check (← same (GovProposal.q.realm prop) (IncentiveConfig.q.govRealm cfg)) notOwner
    check ((← GovProposal.q.passed prop) == 2) refused
    check ((← GovProposal.q.actionKind prop) == 2) refused
    let id ← GovProposal.q.proposalId prop
    check (id == (← IncentiveConfig.q.pendingMintPropId cfg)) refused
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
        ← IncentiveConfig.q.pendingMintActivateEpoch cfg⟩
  compute := fun v slot => do
    let since ← Scalar.sub slot v.genesis
    let now ← Scalar.mulDiv since 1 v.len
    Scalar.require (now < v.activate) refused
  fields := fun _ _ _ _ => IncentiveConfig.set [.pendingMintBps 0, .pendingMintActivateEpoch 0, .pendingMintPropId 0]
  event := fun v slot _ => ⟨8, v.activate, slot, 0, 0⟩

/-! ### Veto a weight. Data: `[10]`. -/

structure WeightView where
  genesis : UInt64
  len : UInt64
  activate : UInt64
  active : UInt64
  pending : UInt64
  reserve : UInt64

/-- What the pair takes of the reserve while a change is pending. -/
@[inline] def held (active pending : UInt64) : UInt64 := if active < pending then pending else active

open VetoWeightAcc in
@[inline] def vetoWeight (_ : UInt64) : Handler 2 (Fin VetoWeightAcc.count) 1 WeightView UInt64 where
  targets := fun i => if i = 0 then cfg else target
  specs := [(cfg, IncentiveConfig.account { writable := true }), (prop, proposalSpec),
    (target, IncentiveTarget.account { writable := true })]
  distinct := [(cfg, target)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (.owner prop) (IncentiveConfig.q.govProgram cfg)) notOwner
    check ((← lamports prop) != 0) notOwner
    check (← same (GovProposal.q.realm prop) (IncentiveConfig.q.govRealm cfg)) notOwner
    check ((← GovProposal.q.passed prop) == 2) refused
    check ((← GovProposal.q.actionKind prop) == 1) refused
    check (← same (IncentiveTarget.q.cfg target) (.account cfg)) notOwner
    check (← same (GovProposal.q.targetKey prop) (.account target)) refused
    let id ← IncentiveTarget.q.pendingPropId target
    check (id == (← GovProposal.q.proposalId prop)) refused
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
        ← IncentiveTarget.q.pendingActivateEpoch target,
      ← IncentiveTarget.q.activeWeight target, ← IncentiveTarget.q.pendingWeight target,
          ← IncentiveConfig.q.weightReserve cfg⟩
  compute := fun v slot => do
    let since ← Scalar.sub slot v.genesis
    let now ← Scalar.mulDiv since 1 v.len
    Scalar.require (now < v.activate) refused
    let rest ← Scalar.sub v.reserve (held v.active v.pending)
    Scalar.add rest v.active
  fields := fun i _ _ reserve =>
    if i = 0 then IncentiveConfig.set [.weightReserve reserve]
    else IncentiveTarget.set [.pendingWeight 0, .pendingActivateEpoch 0, .pendingPropId 0]
  event := fun v slot _ => ⟨8, v.activate, slot, 0, 0⟩

/-! ### Veto an added target. Data: `[11]`. The record is closed to whoever paid for it. -/

structure AddView where
  genesis : UInt64
  len : UInt64
  activate : UInt64
  pending : UInt64
  reserve : UInt64
  count : UInt64

open VetoAddAcc in
@[inline] def vetoAddBase (_ : UInt64) : Handler 2 (Fin VetoAddAcc.count) 1 AddView (UInt64 × UInt64) where
  targets := fun i => if i = 0 then cfg else target
  specs := [(cfg, IncentiveConfig.account { writable := true }), (prop, proposalSpec),
    (target, IncentiveTarget.account { writable := true }), (payer, { writable := true })]
  distinct := [(cfg, target)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (.owner prop) (IncentiveConfig.q.govProgram cfg)) notOwner
    check ((← lamports prop) != 0) notOwner
    check (← same (GovProposal.q.realm prop) (IncentiveConfig.q.govRealm cfg)) notOwner
    check ((← GovProposal.q.passed prop) == 2) refused
    check ((← GovProposal.q.actionKind prop) == 0) refused
    check (← same (IncentiveTarget.q.cfg target) (.account cfg)) notOwner
    check (← same (GovProposal.q.targetKey prop) (IncentiveTarget.q.targetKey target)) refused
    let id ← IncentiveTarget.q.pendingPropId target
    check (id == (← GovProposal.q.proposalId prop)) refused
    check ((← IncentiveTarget.q.activeWeight target) == 0) refused
    check (← same (IncentiveTarget.q.payer target) (.account payer)) notOwner
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
        ← IncentiveTarget.q.pendingActivateEpoch target,
      ← IncentiveTarget.q.pendingWeight target, ← IncentiveConfig.q.weightReserve cfg,
          ← IncentiveConfig.q.targetCount cfg⟩
  compute := fun v slot => do
    let since ← Scalar.sub slot v.genesis
    let now ← Scalar.mulDiv since 1 v.len
    Scalar.require (now < v.activate) refused
    let rest ← Scalar.sub v.reserve v.pending
    let count ← Scalar.sub v.count 1
    return (rest, count)
  fields := fun i _ _ new =>
    if i = 0 then IncentiveConfig.set [.targetCount new.2, .weightReserve new.1] else Writes.nil
  event := fun v slot _ => ⟨8, v.activate, slot, 0, 0⟩

@[inline] def vetoAdd (now : UInt64) : Handler 2 (Fin VetoAddAcc.count) 1 AddView (UInt64 × UInt64) :=
  (vetoAddBase now).closes 1 VetoAddAcc.payer

def vetoRateEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly vetoRate getClockSlot 1 input
def vetoWeightEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly vetoWeight getClockSlot 1 input
def vetoAddEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly vetoAdd getClockSlot 1 input

end Percolator.Incentives
