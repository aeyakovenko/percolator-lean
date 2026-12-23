import Percolator.Incentives.Impl.DslKit

/-!
# Percolator.Incentives.Impl.SubmitDsl

Declarative DSL guard, read, compute and `VerifiedPostStageN 2` commit stages of Op 2 (`SubmitReceipt`).
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Svm.DeclStage
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslPostStage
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

/-- Op 2 pre-checkpoint guards (writability, bindings, receipt layout/owner/magic/target).
    Accounts: `0: cfg`, `1: target`, `2: pool (W)`, `3: receipt`. Returns `isVault`. -/
@[inline] def submitGuardQ : Query (Fin 4) 0 Bool := do
  Query.check (← Query.writable 2) Err.invalidAccountData
  Query.check (← Query.same (.field 1 IncentiveTarget.cfgOff) (.account 0)) IErr.cfgMismatch
  Query.check (← Query.same (.field 2 EpochPool.cfgOff) (.account 0)) IErr.cfgMismatch
  Query.check (← Query.same (.field 2 EpochPool.targetOff) (.account 1)) IErr.cfgMismatch
  Query.check (← Query.same (.owner 3) (.field 1 IncentiveTarget.receiptProgramOff)) IErr.receiptBad
  let kind ← Query.byte 1 IncentiveTarget.targetKindOff
  Query.check (kind <= 2) IErr.unsupported
  let isVault := kind == 0
  Query.check ((← Query.size 3) == (if isVault then 152 else 136)) IErr.receiptBad
  Query.check ((← Query.tag 3 0) == (if isVault then VAULT_RECEIPT_MAGIC else INS_RECEIPT_MAGIC))
    IErr.receiptBad
  Query.check (← Query.same (.field 3 (if isVault then 8 else 16))
    (.field 1 IncentiveTarget.targetKeyOff)) IErr.receiptBad
  return isVault

/-- Op 2 receipt, schedule and pool reads. Accounts: `0: cfg`, `1: pool`, `2: receipt`. -/
@[inline] def submitPoolReadQ (sharesOff : UInt64) :
    Query (Fin 3) 0 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let shares ← Query.word 2 sharesOff
  let pendingShares ← Query.word 2 88
  let startSlot ← Query.word 2 104
  let reqSlot ← Query.word 2 112
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
  let epoch ← Query.word 1 EpochPool.epochOff
  let totalScore ← Query.word 1 EpochPool.totalScoreOff
  let cap ← Query.word 1 EpochPool.epochMintCapOff
  return (shares, pendingShares, startSlot, reqSlot, epochLen, genesis, epoch, totalScore, cap)

/-- Op 2 checkpoint reads and identity check. Accounts: `0: cfg`, `1: target`, `2: chk`, `3: receipt`. -/
@[inline] def submitChkReadQ :
    Query (Fin 4) 0 (UInt32 × UInt64 × UInt64 × UInt64 × UInt8 × UInt8) := do
  let chkMagic ← Query.tag 2 ReceiptCheckpoint.magicOff
  let lastEpoch ← Query.word 2 ReceiptCheckpoint.lastEpochOff
  let counted ← Query.word 2 ReceiptCheckpoint.lastCountedSlotOff
  let score ← Query.word 2 ReceiptCheckpoint.epochScoreOff
  let claimed ← Query.byte 2 ReceiptCheckpoint.hasClaimedOff
  let forfeitPrev ← Query.argByteAt 1
  let sameCfg ← Query.same (.field 2 ReceiptCheckpoint.cfgOff) (.account 0)
  let sameReceipt ← Query.same (.field 2 ReceiptCheckpoint.receiptKeyOff) (.account 3)
  let sameTarget ← Query.same (.field 2 ReceiptCheckpoint.targetOff) (.account 1)
  Query.check (chkMagic == 0 || (sameCfg && sameReceipt && sameTarget)) IErr.cfgMismatch
  return (chkMagic, lastEpoch, counted, score, claimed, forfeitPrev)

/-- Flattened Op 2 guard + read stage. -/
@[inline] def submitGuardReadStage (cfg target pool chk receipt : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM (Bool × SubmitRead) := do
  let isVault ← unroll_handler [submitGuardQ]
    (submitGuardQ.run (LeanSVM.Verify.Query.Cursor.fixed (slot4 cfg target pool receipt) ix progId))
  let (shares, pendingShares, startSlot, reqSlot, epochLen, genesis, epoch, totalScore, cap) ←
    unroll_handler [submitPoolReadQ]
      ((submitPoolReadQ (if isVault then 72 else 8)).run
          (LeanSVM.Verify.Query.Cursor.fixed (slot3 cfg pool receipt) ix progId))
  let (chkMagic, lastEpoch, counted, score, claimed, forfeitPrev) ←
    unroll_handler [submitChkReadQ]
      (submitChkReadQ.run (LeanSVM.Verify.Query.Cursor.fixed (slot4 cfg target chk receipt) ix progId))
  return (isVault, ⟨shares, pendingShares, startSlot, reqSlot, epochLen, genesis, epoch, totalScore,
    cap, chkMagic, lastEpoch, counted, score, claimed, forfeitPrev⟩)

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

/-- Op 2 checkpoint words declarative post-stage. Accounts: `0: chk (W)`. -/
@[inline] def submitChkCommit (epoch : UInt64) (t : SubmitTotals) :
    VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => submitChkWrites epoch t)

/-- Op 2 pool declarative post-stage: writes `EpochPool.totalScore`. Accounts: `0: pool (W)`. -/
@[inline] def submitPoolCommit (newTotal : UInt64) : VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => Writes.nil |>.put EpochPool.totalScoreOff newTotal)

/-- Flattened Op 2 post-clock compute + checkpoint & pool commit stages (exact store order). -/
@[inline] def submitCommitStage (r : SubmitRead) (isVault : Bool) (nowSlot : UInt64)
    (cfg target pool chk receipt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    SolanaM Unit := do
  let t ← unroll_handler [submitCompute, claimOpenScalar, scalarMul] (submitCompute r nowSlot).run
  let kData := AccountView.dataPtr chk
  let rData := AccountView.dataPtr receipt
  ReceiptCheckpoint.set_magic kData INC_CHK_MAGIC
  ReceiptCheckpoint.set_hasClaimed kData 0
  ReceiptCheckpoint.copy_cfg kData (AccountView.keyPtr cfg)
  ReceiptCheckpoint.copy_target kData (AccountView.keyPtr target)
  ReceiptCheckpoint.copy_receiptKey kData (AccountView.keyPtr receipt)
  ReceiptCheckpoint.copy_owner kData (rData + (if isVault then 40 else 48))
  unroll_post_stage [submitChkCommit, submitChkWrites]
    ((submitChkCommit r.epoch t).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 chk) ix progId))
  unroll_post_stage [submitPoolCommit]
    ((submitPoolCommit t.newTotal).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 pool) ix progId))

end Percolator.Incentives.Impl
