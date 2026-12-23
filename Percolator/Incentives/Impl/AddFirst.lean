import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.DispatchRows
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.AddFirst

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Op 5 adds one first target to a distributor that is being built. Accounts `cfg (S, W), target (W), payer (S, W), sys,
rewarded`, data `[5, kind : u8, receiptProgram : 32, weight : u64, last : u8]`. The key of `rewarded` is the target's
key. The last one gives the config its real tag (with version 1 in the same word) and starts the schedule.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts FirstAcc := cfg, target, payer, sys, rewarded

structure FirstView where
  initMint : UInt64
  maxTargets : UInt64
  count : UInt64
  reserve : UInt64
  kind : UInt8
  last : UInt8
  weight : UInt64
  receiptProgram : Pubkey
  cfgKey : Pubkey
  targetKey : Pubkey
  payerKey : Pubkey

structure FirstOut where
  count : UInt64
  reserve : UInt64
  word : UInt64
  genesis : UInt64

/-- The target that the payer pays for. -/
@[inline] def firstTarget : CreateCall (Fin FirstAcc.count) FirstView FirstOut where
  address := { tag := 0x74636E69, seed1 := .account FirstAcc.cfg, seed2 := .account FirstAcc.rewarded,
               account := FirstAcc.target }
  payer := FirstAcc.payer
  system := FirstAcc.sys
  size := IncentiveTarget.size
  contents := fun v _ _ _ => IncentiveTarget.init
    { targetKind := v.kind, reservedHead := 0, reservedHead2 := 0, cfg := v.cfgKey, targetKey := v.targetKey,
      receiptProgram := v.receiptProgram, activeWeight := v.weight, pendingWeight := 0, pendingActivateEpoch := 0,
      pendingPropId := 0, payer := v.payerKey }

/-- A config that is being built: the record's size, this program's, with the tag "INCB". -/
@[inline] def buildingSpec {ι : Type} : AccountSpec ι :=
  { writable := true, signer := true, owner := .program, minSize := 208, exactSize := some 208,
    tag := some (0, 0x42434E49) }

open FirstAcc in
@[inline] def addFirst (_ : UInt64) : VerifiedHandlerN 1 (Fin FirstAcc.count) 43 FirstView FirstOut where
  targets := fun _ => cfg
  specs := [(cfg, buildingSpec), (target, { writable := true }), (payer, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 43) Err.invalidInstructionData
    return ⟨← IncentiveConfig.q.initEpochMint cfg, ← IncentiveConfig.q.maxTargets cfg,
      ← IncentiveConfig.q.targetCount cfg, ← IncentiveConfig.q.weightReserve cfg,
      ← argByteAt 1, ← argByteAt 42, ← arg 34, ← argPubkey 2, ← readKey cfg, ← readKey rewarded, ← readKey payer⟩
  compute := fun v slot => do
    Scalar.require (v.kind <= 2) refused
    Scalar.require (0 < v.weight && v.weight <= 10000) refused
    let share ← Scalar.mulDiv v.initMint v.weight 10000
    Scalar.require (0 < share) refused
    Scalar.require (v.count < v.maxTargets) refused
    let count ← Scalar.add v.count 1
    let reserve ← Scalar.add v.reserve v.weight
    Scalar.require (reserve <= 10000) refused
    Scalar.require (v.last <= 1) Err.invalidInstructionData
    return ⟨count, reserve, if v.last == 1 then 0x147434E49 else 0x142434E49,
      if v.last == 1 then slot else 0⟩
  fields := fun _ _ _ out =>
    (IncentiveConfig.set [.targetCount out.count, .genesisSlot out.genesis, .weightReserve out.reserve]).put 0 out.word
  event := fun v slot out => ⟨5, out.count, slot, v.weight, 0⟩

def addFirstCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry firstTarget addFirst Err.invalidAccountData input)

def addFirstEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 5 addFirstCreate refused input

end Percolator.Incentives
