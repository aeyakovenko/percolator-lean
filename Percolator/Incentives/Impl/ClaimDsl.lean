import Percolator.Incentives.Impl.DslKit
import Percolator.GovernanceModule

/-!
# Percolator.Incentives.Impl.ClaimDsl

DSL ledger stages of Op 3 (`ClaimEpoch`), Op 6 (`CloseReceiptCheckpoint`) and Op 7
(`CloseAppliedProposal`). Each declares the reads, the post-clock checks and the word writes. The module
keeps the account parser and guards ahead of the stage, the one-byte flag stores, and the `MintTo` CPI or
account drain after it.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open Percolator.IncentivesModule
open Percolator.GovernanceModule (GovProposal)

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

/-- Op 3 ledger stage on the parsed accounts. Returns the payout and the mint authority bump. -/
@[inline] def claimStage (clock : SolanaM UInt64) (cfg pool chk : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM (UInt64 × UInt8) := do
  let r ← unroll_handler [claimRead] (claimRead.run ⟨LeanSVM.Verify.DslMultiWrite.vec3 cfg pool chk, ix, progId⟩)
  let nowSlot ← clock
  let (payout, newMinted) ←
    unroll_handler [claimCompute, claimOpenScalar, scalarMul] (claimCompute r nowSlot).run
  ReceiptCheckpoint.set_hasClaimed (AccountView.dataPtr chk) 1
  (claimPoolWrites newMinted).emit (AccountView.dataPtr pool) (pure ())
  return (payout, r.bump)

/-! ### Op 6 (`CloseReceiptCheckpoint`) -/

/-- Decoded inputs of Op 6. -/
structure CloseChkRead where
  genesis   : UInt64
  epochLen  : UInt64
  lastEpoch : UInt64
  claimed   : UInt8
  score     : UInt64

/-- Op 6 ledger stage. Accounts: `0: cfg`, `1: chk (W)`. Checks that nothing is left to claim and clears the
    score. `forfeit` is the optional second instruction byte. The module then clears the `hasClaimed` byte. -/
@[inline] def closeChkHandler (forfeit : UInt8) : VerifiedHandlerEv (Fin 2) 0 CloseChkRead Unit where
  target  := 1
  specs   := []
  read    := do
    let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
    let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
    let lastEpoch ← Query.word 1 ReceiptCheckpoint.lastEpochOff
    let claimed ← Query.byte 1 ReceiptCheckpoint.hasClaimedOff
    let score ← Query.word 1 ReceiptCheckpoint.epochScoreOff
    return ⟨genesis, epochLen, lastEpoch, claimed, score⟩
  compute := fun r nowSlot => do
    let (_, _, claimOpen) ← claimOpenScalar r.genesis r.epochLen r.lastEpoch
    Scalar.require (nowSlot >= claimOpen) IErr.claimNotOpen
    Scalar.require (r.claimed == 1 || r.score == 0 || forfeit == 1) IErr.nothingToClaim
  fields  := fun _ _ _ => Writes.nil.put ReceiptCheckpoint.epochScoreOff 0
  event   := fun _ _ _ => DeclEvent.silent

/-- `closeChkHandler` on the parsed accounts, flattened to straight-line code. -/
@[inline] def closeChkStage (clock : SolanaM UInt64) (forfeit : UInt8) (cfg chk : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit :=
  unroll_handler [closeChkHandler, claimOpenScalar, scalarMul]
    ((closeChkHandler forfeit).run clock ⟨LeanSVM.Verify.DslBranch.vec2 cfg chk, ix, progId⟩)

/-! ### Op 7 (`CloseAppliedProposal`) -/

/-- Decoded inputs of Op 7. -/
structure CloseAppliedRead where
  proposalId    : UInt64
  appliedId     : UInt64
  votingEndSlot : UInt64
  epochLen      : UInt64
  delay         : UInt64

/-- Op 7 check stage. Accounts: `0: cfg`, `1: prop`, `2: applied (W)`. Checks that the apply deadline of
    this proposal has passed. The module then clears the `applied` byte. -/
@[inline] def closeAppliedHandler : VerifiedHandlerEv (Fin 3) 0 CloseAppliedRead Unit where
  target  := 2
  specs   := []
  read    := do
    let proposalId ← Query.word 1 GovProposal.proposalIdOff
    let appliedId ← Query.word 2 AppliedProposal.proposalIdOff
    let votingEndSlot ← Query.word 1 GovProposal.votingEndSlotOff
    let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
    let delay ← Query.word 0 IncentiveConfig.activationDelayEpochsOff
    return ⟨proposalId, appliedId, votingEndSlot, epochLen, delay⟩
  compute := fun r nowSlot => do
    let deadline ← applyDeadlineScalar r.votingEndSlot r.delay r.epochLen
    Scalar.require (r.appliedId == r.proposalId) IErr.badParams
    Scalar.require (nowSlot >= deadline) IErr.badParams
  fields  := fun _ _ _ => Writes.nil
  event   := fun _ _ _ => DeclEvent.silent

/-- `closeAppliedHandler` on the parsed accounts, flattened to straight-line code. -/
@[inline] def closeAppliedStage (clock : SolanaM UInt64) (cfg prop applied : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit :=
  unroll_handler [closeAppliedHandler, applyDeadlineScalar, scalarMul]
    (closeAppliedHandler.run clock ⟨LeanSVM.Verify.DslMultiWrite.vec3 cfg prop applied, ix, progId⟩)

end Percolator.Incentives.Impl
