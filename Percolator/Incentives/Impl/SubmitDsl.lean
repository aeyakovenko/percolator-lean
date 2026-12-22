import Percolator.Incentives.Impl.DslKit

/-!
# Percolator.Incentives.Impl.SubmitDsl

DSL read phase, post-clock checks and word writes of Op 2 (`SubmitReceipt`). The module keeps the account,
receipt, owner and PDA guards, the clock read, and the `u32`, `u8` and pubkey stores.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Math
open Percolator.IncentivesModule

/-- Receipt, schedule, pool and checkpoint values of Op 2. -/
structure SubmitRead where
  shares        : UInt64
  pendingShares : UInt64
  startSlot     : UInt64
  reqSlot       : UInt64
  epochLen      : UInt64
  genesis       : UInt64
  epoch         : UInt64
  totalScore    : UInt64
  cap           : UInt64
  chkMagic      : UInt32
  lastEpoch     : UInt64
  counted       : UInt64
  score         : UInt64
  claimed       : UInt8
  forfeitPrev   : UInt8

/-- Op 2 reads, then the checkpoint identity check. Accounts: `0: cfg`, `1: target`, `2: pool`, `3: chk`,
    `4: receipt`. `sharesOff` is the receipt kind's share word. -/
@[inline] def submitReadQ (sharesOff : UInt64) : Query (Fin 5) 0 SubmitRead := do
  let shares ← Query.word 4 sharesOff
  let pendingShares ← Query.word 4 88
  let startSlot ← Query.word 4 104
  let reqSlot ← Query.word 4 112
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
  let epoch ← Query.word 2 EpochPool.epochOff
  let totalScore ← Query.word 2 EpochPool.totalScoreOff
  let cap ← Query.word 2 EpochPool.epochMintCapOff
  let chkMagic ← Query.tag 3 ReceiptCheckpoint.magicOff
  let lastEpoch ← Query.word 3 ReceiptCheckpoint.lastEpochOff
  let counted ← Query.word 3 ReceiptCheckpoint.lastCountedSlotOff
  let score ← Query.word 3 ReceiptCheckpoint.epochScoreOff
  let claimed ← Query.byte 3 ReceiptCheckpoint.hasClaimedOff
  let forfeitPrev ← Query.argByteAt 1
  let sameCfg ← Query.same (.field 3 ReceiptCheckpoint.cfgOff) (.account 0)
  let sameReceipt ← Query.same (.field 3 ReceiptCheckpoint.receiptKeyOff) (.account 4)
  let sameTarget ← Query.same (.field 3 ReceiptCheckpoint.targetOff) (.account 1)
  Query.check (chkMagic == 0 || (sameCfg && sameReceipt && sameTarget)) IErr.cfgMismatch
  return ⟨shares, pendingShares, startSlot, reqSlot, epochLen, genesis, epoch, totalScore, cap, chkMagic,
    lastEpoch, counted, score, claimed, forfeitPrev⟩

/-- Values Op 2 writes. -/
structure SubmitTotals where
  newScore    : UInt64
  newTotal    : UInt64
  nextCounted : UInt64

/-- Op 2 post-clock checks and accrual. -/
@[inline] def submitCompute (r : SubmitRead) (nowSlot : UInt64) : Scalar SubmitTotals := do
  let (epochStart, epochEnd, claimOpen) ← claimOpenScalar r.genesis r.epochLen r.epoch
  Scalar.require (r.epochLen > 0) IErr.badParams
  Scalar.require (nowSlot < claimOpen) IErr.submitClosed
  let isNew := r.chkMagic == 0
  let rolls := isNew || r.lastEpoch < r.epoch
  Scalar.require (isNew || (r.chkMagic == INC_CHK_MAGIC && r.lastEpoch <= r.epoch)) IErr.staleEpoch
  Scalar.require (isNew || r.lastEpoch == r.epoch || r.claimed == 1 || r.score == 0 || r.forfeitPrev == 1)
    IErr.unclaimedPrev
  Scalar.require (rolls || r.claimed == 0) IErr.alreadyClaimed
  Scalar.require (r.cap > 0) IErr.badParams
  let prevCounted := if isNew then 0 else r.counted
  let dt := uncountedSlots r.startSlot epochStart prevCounted nowSlot epochEnd r.reqSlot
  let delta ← Scalar.mulDiv (activeShares r.shares r.pendingShares) dt r.epochLen
  let newScore ← Scalar.add (if rolls then 0 else r.score) delta
  let newTotal ← Scalar.add r.totalScore delta
  let nextCounted := if delta > 0 then maxU64 (minU64 nowSlot epochEnd) prevCounted
    else prevCounted
  return ⟨newScore, newTotal, nextCounted⟩

/-- Op 2 checkpoint words. -/
@[inline] def submitChkWrites (epoch : UInt64) (t : SubmitTotals) : Writes :=
  Writes.nil
    |>.put ReceiptCheckpoint.epochScoreOff t.newScore
    |>.put ReceiptCheckpoint.lastCountedSlotOff t.nextCounted
    |>.put ReceiptCheckpoint.lastEpochOff epoch

end Percolator.Incentives.Impl
