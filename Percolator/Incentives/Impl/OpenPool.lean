import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.DispatchRows
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.OpenPool

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Op 1 (`InitEpochPool`) as one declared handler. Accounts `cfg, target, pool (W), payer (S, W), sys`, data
`[1, epoch : u64]`. It creates the pool of the current epoch at `["incp", target, epoch]`, with its cap.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

accounts PoolAcc := cfg, target, pool, payer, sys

structure PoolView where
  genesis : UInt64
  len : UInt64
  initMint : UInt64
  ramp : UInt64
  terminal : UInt64
  bps : UInt64
  nextBps : UInt64
  bpsFrom : UInt64
  weight : UInt64
  nextWeight : UInt64
  weightFrom : UInt64
  epoch : UInt64
  cfgKey : Pubkey
  targetKey : Pubkey

/-- The value in force at `epoch`: `pending` once its activation epoch is reached. -/
@[inline] def inEffect (active pending activate epoch : UInt64) : UInt64 :=
  if activate != 0 && activate <= epoch then pending else active

/-- `min(terminal, init + epoch * ramp)`, without overflow when `init <= terminal`. -/
@[inline] def baseMint (init ramp terminal epoch : UInt64) : UInt64 :=
  if ramp == 0 then init else if (terminal - init) / ramp < epoch then terminal else init + epoch * ramp

/-- The pool that the payer pays for. -/
@[inline] def newPool : CreateCall (Fin PoolAcc.count) PoolView UInt64 where
  address := { tag := 0x70636E69, seed1 := .account PoolAcc.target, seed2 := .u64Ix 1, account := PoolAcc.pool }
  payer := PoolAcc.payer
  system := PoolAcc.sys
  size := EpochPool.size
  contents := fun v _ cap _ => EpochPool.init
    { cfg := v.cfgKey, epoch := v.epoch, epochMintCap := cap, totalScore := 0, totalMinted := 0,
      target := v.targetKey }

open PoolAcc in
@[inline] def openPool (_ : UInt64) : VerifiedHandlerN 0 (Fin PoolAcc.count) 9 PoolView UInt64 where
  targets := nofun
  specs := [(cfg, IncentiveConfig.account {}), (target, IncentiveTarget.account {}), (pool, { writable := true }),
    (payer, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 9) Err.invalidInstructionData
    check (← same (IncentiveTarget.q.cfg target) (.account cfg)) notOwner
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← IncentiveConfig.q.initEpochMint cfg, ← IncentiveConfig.q.rampStep cfg,
      ← IncentiveConfig.q.terminalEpochMint cfg, ← IncentiveConfig.q.activeMintBps cfg,
      ← IncentiveConfig.q.pendingMintBps cfg, ← IncentiveConfig.q.pendingMintActivateEpoch cfg,
      ← IncentiveTarget.q.activeWeight target, ← IncentiveTarget.q.pendingWeight target,
      ← IncentiveTarget.q.pendingActivateEpoch target, ← arg 1, ← readKey cfg, ← readKey target⟩
  compute := fun v slot => do
    Scalar.require (0 < v.len) refused
    Scalar.require (v.genesis <= slot) tooEarly
    Scalar.require (v.epoch == (slot - v.genesis) / v.len) refused
    let bps := inEffect v.bps v.nextBps v.bpsFrom v.epoch
    let weight := inEffect v.weight v.nextWeight v.weightFrom v.epoch
    Scalar.require (v.initMint <= v.terminal && bps <= 10000) refused
    Scalar.require (0 < weight && weight <= 10000) refused
    let budget ← Scalar.mulDiv (baseMint v.initMint v.ramp v.terminal v.epoch) bps 10000
    Scalar.mulDiv budget weight 10000
  fields := nofun
  event := fun v slot cap => ⟨1, v.epoch, slot, cap, 0⟩

def openPoolCreate (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry newPool openPool Err.invalidAccountData input)

def openPoolEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 5 openPoolCreate refused input

end Percolator.Incentives
