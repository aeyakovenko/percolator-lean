import Percolator.Incentives.Impl.DslKit
import Percolator.GovernanceModule
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslCloseSilent

/-!
# Percolator.Incentives.Impl.ClaimDsl

Op 6 (`CloseReceiptCheckpoint`) as one declared handler, and the DSL ledger stages of Op 3 (`ClaimEpoch`) and
Op 7 (`CloseAppliedProposal`). Each stage declares its reads, post-clock checks and writes. For those two ops
the module keeps the account parser and guards ahead of the stage, and the `MintTo` CPI or account drain
after it.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Svm.DeclStage
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslPostStage
open LeanSVM.Verify.DslCloseSilent
open Percolator.IncentivesModule
open Percolator.GovernanceModule (GovProposal GOV_PROP_MAGIC)

/-! ### Op 3 (`ClaimEpoch`) -/

/-- Decoded inputs of Op 3. -/
structure ClaimRead where
  epoch      : UInt64
  cap        : UInt64
  totalScore : UInt64
  minted     : UInt64
  lastEpoch  : UInt64
  claimed    : UInt8
  score      : UInt64
  epochLen   : UInt64
  genesis    : UInt64
  terminal   : UInt64
  bump       : UInt8

/-- Op 3 signer/writable guards. Accounts: `0: pool`, `1: chk`, `2: owner`. -/
@[inline] def claimPermQ : Query (Fin 3) 0 Unit := do
  Query.check (← Query.signer 2) Err.missingRequiredSignature
  Query.check (← Query.writable 0) Err.invalidAccountData
  Query.check (← Query.writable 1) Err.invalidAccountData

/-- Op 3 key bindings (`pool`, `chk`, `owner`). Accounts: `0: cfg`, `1: pool`, `2: chk`, `3: owner`. -/
@[inline] def claimBindQ : Query (Fin 4) 0 Unit := do
  Query.check (← Query.same (.field 1 EpochPool.cfgOff) (.account 0)) IErr.cfgMismatch
  Query.check (← Query.same (.field 1 EpochPool.targetOff) (.field 2 ReceiptCheckpoint.targetOff))
    IErr.cfgMismatch
  Query.check (← Query.same (.field 2 ReceiptCheckpoint.cfgOff) (.account 0)) IErr.cfgMismatch
  Query.check (← Query.same (.field 2 ReceiptCheckpoint.ownerOff) (.account 3)) IErr.notOwner

/-- Op 3 mint binding. Accounts: `0: cfg`, `1: mint`. -/
@[inline] def claimMintQ : Query (Fin 2) 0 Unit := do
  Query.check (← Query.same (.field 0 IncentiveConfig.mintOff) (.account 1)) IErr.authMismatch

/-- Op 3 reads. Accounts: `0: cfg`, `1: pool`, `2: chk`. -/
@[inline] def claimRead : Query (Fin 3) 0 ClaimRead := do
  let epoch ← Query.word 1 EpochPool.epochOff
  let cap ← Query.word 1 EpochPool.epochMintCapOff
  let totalScore ← Query.word 1 EpochPool.totalScoreOff
  let minted ← Query.word 1 EpochPool.totalMintedOff
  let lastEpoch ← Query.word 2 ReceiptCheckpoint.lastEpochOff
  let claimed ← Query.byte 2 ReceiptCheckpoint.hasClaimedOff
  let score ← Query.word 2 ReceiptCheckpoint.epochScoreOff
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
  let terminal ← Query.word 0 IncentiveConfig.terminalEpochMintOff
  let bump ← Query.byte 0 IncentiveConfig.pdaBumpOff
  return ⟨epoch, cap, totalScore, minted, lastEpoch, claimed, score, epochLen, genesis, terminal, bump⟩

/-- Op 3 post-clock checks. Returns the payout and the pool's new `totalMinted`. -/
@[inline] def claimCompute (r : ClaimRead) (nowSlot : UInt64) : Scalar (UInt64 × UInt64) := do
  let (_, _, claimOpen) ← claimOpenScalar r.genesis r.epochLen r.epoch
  Scalar.require (nowSlot >= claimOpen) IErr.claimNotOpen
  Scalar.require (r.lastEpoch == r.epoch && r.claimed == 0) IErr.alreadyClaimed
  Scalar.require (r.score > 0 && r.totalScore > 0 && r.cap > 0) IErr.nothingToClaim
  Scalar.require (r.cap <= r.terminal) IErr.capExceeded
  let payout ← Scalar.mulDiv r.score r.cap r.totalScore
  let newMinted ← Scalar.add r.minted payout
  Scalar.require (newMinted <= r.cap) IErr.capExceeded
  return (payout, newMinted)

/-- Op 3 pool write: the new `totalMinted`. -/
@[inline] def claimPoolWrites (newMinted : UInt64) : Writes :=
  Writes.nil |>.put EpochPool.totalMintedOff newMinted

/-- Op 3 checkpoint post-stage commit: sets `chk.hasClaimed := 1`. Accounts: `0: chk (W)`. -/
@[inline] def claimChkCommit : VerifiedPostStage (Fin 1) 0 Unit UInt64 Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Query.word 0 0)
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ chkW0 _ _ => Writes.nil |> putU8 0 4 chkW0 1)

/-- Op 3 pool post-stage commit: sets `pool.totalMinted := newMinted`. Accounts: `0: pool (W)`. -/
@[inline] def claimPoolCommit (newMinted : UInt64) : VerifiedPostStage (Fin 1) 0 Unit Unit Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun _ => Pure.pure ())
    (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ _ _ _ => claimPoolWrites newMinted)

/-- Op 3 ledger stage on the parsed accounts. Returns the payout and the mint authority bump. -/
@[inline] def claimStage (clock : SolanaM UInt64) (cfg pool chk owner mint tokProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM (UInt64 × UInt8) := do
  unroll_handler [claimPermQ] (claimPermQ.run
      (LeanSVM.Verify.Query.Cursor.fixed (slot3 pool chk owner) ix progId))
  LeanSVM.CPI.checkTokenProg tokProg
  unroll_handler [claimBindQ] (claimBindQ.run
      (LeanSVM.Verify.Query.Cursor.fixed (slot4 cfg pool chk owner) ix progId))
  unroll_handler [claimMintQ] (claimMintQ.run (LeanSVM.Verify.Query.Cursor.fixed (slot2 cfg mint) ix progId))
  let r ← unroll_handler [claimRead] (claimRead.run
      (LeanSVM.Verify.Query.Cursor.fixed (slot3 cfg pool chk) ix progId))
  let nowSlot ← clock
  let (payout, newMinted) ←
    unroll_handler [claimCompute, claimOpenScalar, scalarMul] (claimCompute r nowSlot).run
  unroll_post_stage [claimChkCommit, putU8]
    (claimChkCommit.run VerifiedHandler.noClock
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 chk) ix progId))
  unroll_post_stage [claimPoolCommit, claimPoolWrites]
    ((claimPoolCommit newMinted).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 pool) ix progId))
  return (payout, r.bump)

/-! ### Op 6 (`CloseReceiptCheckpoint`) -/

accounts CloseCheckpoint := config, checkpoint, owner

open CloseCheckpoint in
/-- Op 6: the receipt owner closes a checkpoint once claims are open for its last epoch, and gets its rent.
    An unclaimed score blocks the close unless the owner gives it up with `forfeit = 1`.
    Data: `[6, forfeit]`. The closed record is marked dead, so it cannot be used again even if someone
    refills it later in the same transaction. -/
@[inline] def closeCheckpoint :
    VerifiedCloseHandlerSilent (Fin CloseCheckpoint.count) 2 (UInt64 × UInt64 × UInt64) Unit where
  target := checkpoint
  dest := owner
  specs := [
    (config, { owner := .program, minSize := IncentiveConfig.size, tag := some (0, INC_CFG_MAGIC) }),
    (checkpoint, { writable := true, owner := .program, minSize := ReceiptCheckpoint.size,
                   tag := some (0, INC_CHK_MAGIC) }),
    (owner, { signer := true, writable := true })]
  distinct := [(checkpoint, owner)]
  read := do
    Query.check (← Query.same (.field checkpoint ReceiptCheckpoint.cfgOff) (.account config)) IErr.cfgMismatch
    Query.check (← Query.same (.field checkpoint ReceiptCheckpoint.ownerOff) (.account owner)) IErr.notOwner
    let claimed ← Query.byte checkpoint ReceiptCheckpoint.hasClaimedOff
    let score ← Query.word checkpoint ReceiptCheckpoint.epochScoreOff
    let forfeit ← Query.argByteAt 1
    Query.check (claimed == 1 || score == 0 || forfeit == 1) IErr.nothingToClaim
    return (← Query.word config IncentiveConfig.genesisSlotOff,
      ← Query.word config IncentiveConfig.epochLenSlotsOff,
      ← Query.word checkpoint ReceiptCheckpoint.lastEpochOff)
  compute := fun (genesis, epochLen, lastEpoch) nowSlot => do
    let (_, _, claimOpen) ← claimOpenScalar genesis epochLen lastEpoch
    Scalar.require (nowSlot >= claimOpen) IErr.claimNotOpen
  fields := fun _ _ _ => Writes.nil |>.put ReceiptCheckpoint.magicOff DEAD_MAGIC.toUInt64

/-! ### Op 7 (`CloseAppliedProposal`) -/

/-- Op 7 pre-PDA guards. Accounts: `0: cfg`, `1: prop`, `2: applied (W)`. -/
@[inline] def closeAppliedGuardQ : Query (Fin 3) 0 Unit := do
  Query.check (← Query.writable 2) Err.invalidAccountData
  Query.check (← Query.same (.owner 1) (.field 0 IncentiveConfig.govProgramOff)) IErr.notGovernance
  Query.check ((← Query.size 1) == GovProposal.size) IErr.notGovernance
  Query.check ((← Query.tag 1 GovProposal.magicOff) == GOV_PROP_MAGIC) IErr.notGovernance
  Query.check (← Query.same (.field 1 GovProposal.realmOff) (.field 0 IncentiveConfig.govRealmOff))
    IErr.notGovernance
  Query.check (← Query.same (.field 2 AppliedProposal.cfgOff) (.account 0)) IErr.cfgMismatch

/-- `closeAppliedGuardQ` on the parsed accounts, flattened to straight-line code. -/
@[inline] def closeAppliedGuardStage (cfg prop applied : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit :=
  unroll_handler [closeAppliedGuardQ]
    (closeAppliedGuardQ.run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslMultiWrite.vec3 cfg prop applied) ix progId))

/-- Decoded inputs of Op 7. -/
structure CloseAppliedRead where
  proposalId    : UInt64
  appliedId     : UInt64
  votingEndSlot : UInt64
  epochLen      : UInt64
  delay         : UInt64

/-- Op 7 post-PDA reads. Accounts: `0: cfg`, `1: prop`, `2: applied (W)`. -/
@[inline] def closeAppliedReadQ : Query (Fin 3) 0 CloseAppliedRead := do
  let proposalId ← Query.word 1 GovProposal.proposalIdOff
  let appliedId ← Query.word 2 AppliedProposal.proposalIdOff
  let votingEndSlot ← Query.word 1 GovProposal.votingEndSlotOff
  let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
  let delay ← Query.word 0 IncentiveConfig.activationDelayEpochsOff
  return ⟨proposalId, appliedId, votingEndSlot, epochLen, delay⟩

/-- Op 7 post-clock deadline check. -/
@[inline] def closeAppliedCompute (r : CloseAppliedRead) (nowSlot : UInt64) : Scalar Unit := do
  let deadline ← applyDeadlineScalar r.votingEndSlot r.delay r.epochLen
  Scalar.require (r.appliedId == r.proposalId) IErr.badParams
  Scalar.require (nowSlot >= deadline) IErr.badParams

/-- Op 7 declarative post-stage: checks the apply deadline and clears `applied` in word 0. -/
@[inline] def closeAppliedCommit (clock : SolanaM UInt64) :
    VerifiedPostStage (Fin 3) 0 Unit UInt64 Unit :=
  VerifiedPostStageN.mk1
    (prefixStage := fun p => do
      let r ← closeAppliedReadQ.run p
      let nowSlot ← clock
      (closeAppliedCompute r nowSlot).run)
    (target := 2)
    (read := fun _ => Query.word 2 0)
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun _ appW0 _ _ => Writes.nil |> putU8 0 4 appW0 0)

/-- `closeAppliedCommit` on the parsed accounts, flattened to straight-line code. -/
@[inline] def closeAppliedStage (clock : SolanaM UInt64) (cfg prop applied : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit :=
  unroll_post_stage [closeAppliedCommit, closeAppliedReadQ, closeAppliedCompute,
    applyDeadlineScalar, scalarMul, putU8]
    ((closeAppliedCommit clock).run VerifiedHandler.noClock
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslMultiWrite.vec3 cfg prop applied) ix progId))

end Percolator.Incentives.Impl
