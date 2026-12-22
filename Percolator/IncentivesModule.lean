/-
  Percolator.IncentivesModule
  Non-custodial tail-emission distributor with an immutable per-epoch emission cap, timelocked governance
  activation and read-only receipt checkpointing (`incentives_module.so`).

  Zero discretionary treasury: the only token CPI is SPL `MintTo` in `ClaimEpoch`, signed by the program
  address `["incm", cfg.key]`, and strictly bounded per epoch by the birth-frozen schedule
  `baseEpochMint(e) = min(terminalEpochMint, initEpochMint + e * rampStep)`.
  Zero cross-module CPI: `ApplyGovProposal` reads a finalized `GovProposal` account owned by `cfg.govProgram`
  read-only and marks the unique `AppliedProposal` record of `(cfg, proposal)`, so a proposal applies once.
  Strict risk isolation: `SubmitReceipt` reads the live external receipt (vault or insurance layout) read-only,
  so positions never have to be closed or moved to earn.

  Instructions (first instruction byte):
    0 `InitIncentives`    freezes the schedule, delay, governance binding and `maxTargets`
    1 `InitEpochPool`     permissionless, sets `epochMintCap := effectiveEpochMint(e) * targetWeight / 10_000`
                          for the current epoch only
    2 `SubmitReceipt`     owner-signed time-weighted score accrual, open until `claimOpenSlot` of the epoch
    3 `ClaimEpoch`        owner-signed pro-rata mint from `claimOpenSlot` of the epoch onwards
    4 `ApplyGovProposal`  permissionless, CPI-free application of a passed proposal after the delay, never
                          promoting a value into the previous epoch while its submission window is open, and only
                          before the bounded apply deadline
    5 `AllocRecord`       permissionless System-program allocation of a canonical record address
    6 `CloseReceiptCheckpoint`
                          owner-signed rent reclaim after claims open, once nothing remains to claim
    7 `CloseAppliedProposal`
                          permissionless rent reclaim after the bounded governance-apply deadline
    8 `VetoPendingActivation`
                          permissionless instant cancellation of a vetoed pending rate or target change

  Record uniqueness: `EpochPool` lives at the canonical address of `["incp", target.key, epoch]`,
  `IncentiveTarget` at `["inct", cfg.key, targetKey]`, `ReceiptCheckpoint` at `["incc", cfg.key, receipt.key]`
  and `AppliedProposal` at `["inca", cfg.key, proposal.key]`, so no second pool, target, checkpoint or applied
  marker can exist for the same key. A receipt therefore has one checkpoint per distributor, whatever target
  account is presented, and a vault or pool key has one target.

  Freeze before claim: with `submitGraceSlots = epochLenSlots / 2` (`epochLenSlots >= 2`, so the grace window is
  at least one slot and shorter than an epoch) and `claimOpenSlot(e) = epochEnd(e) + submitGraceSlots`,
  `SubmitReceipt(e)` needs `nowSlot < claimOpenSlot(e)` and `ClaimEpoch(e)` needs `nowSlot >= claimOpenSlot(e)`.
  `pool.totalScore` is therefore final before the first claim, and every claimant shares one denominator.
  Counted slots stay clipped to `[epochStart(e), epochEnd(e))`.

  Scoring: `deltaScore = floor(activeShares * dt / epochLenSlots)` within each target, with
  the target weight allocated once in its pool cap and `activeShares = shares - pendingWithdrawShares`
  (zero when the queue covers the receipt),
  so a score never exceeds the receipt's share count and queued shares earn nothing. Once a withdrawal is
  requested, counted slots also stop at `withdrawRequestSlot`. Every submission needs the receipt owner's
  signature. The watermark advances only when the credited delta is positive, preserving uncounted slots
  on zero-delta calls. A submission with `forfeitPrev != 0` discards the unclaimed score of an older epoch.
  Receipt layouts: target kinds `0` (vault receipt) and
  `1`/`2` (insurance and buffer pool receipts) are supported. Kinds `3` and `4` can be registered as targets,
  and `SubmitReceipt` rejects them until a receipt layout exists for them.
-/
import Percolator.Incentives.Impl.IncentivesDsl
import Percolator.Incentives.Impl.ClaimDsl
import Percolator.Incentives.Impl.VetoDsl
import Percolator.Incentives.Impl.ApplyDsl
import Percolator.Incentives.Impl.SubmitDsl
import Percolator.Incentives.Impl.InitDsl
import Percolator.GovernanceModule

namespace Percolator.IncentivesModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator.GovernanceModule (GovProposal GOV_PROP_MAGIC checkRec checkSized checkPdaKey derivePda
  checkSplMint allocPrefix allocTail requireOutlivesTx)

@[inline] def resolveDrainDest (owner dest : AccountView) (ownerIdx : UInt8) (err : UInt64) :
    SolanaM AccountView := do
  let tag ← loadU8 dest 0
  if tag == 0xFF then
    pure dest
  else do
    SolanaM.require (tag == ownerIdx) err
    pure owner

/-- Drain all rent from a closed record into `dest`, then stamp the closed magic. -/
def drainClosedAccount (acc dest : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup dest IErr.badParams
  SolanaM.require (← AccountView.isWritable dest) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr dest))) IErr.badParams
  let accLamports ← AccountView.lamports acc
  let destLamports ← AccountView.lamports dest
  AccountView.setLamports dest (← checkedAdd64 destLamports accLamports)
  AccountView.setLamports acc 0
  storeU32 (AccountView.dataPtr acc) 0 DEAD_MAGIC

/-! ### Handlers -/

/-- Op 0 (`InitIncentives`). Accounts: `cfg` (signer, writable, fresh), `mint`, `tokProg`.
    Data: `[0, initEpochMint, rampStep, terminalEpochMint, epochLenSlots, activationDelayEpochs, maxTargets,
    govProgram : 32, govRealm : 32]` (six `u64` then two keys). The mint must already have
    `mint_authority == Some(["incm", cfg.key])` and `freeze_authority == None` (checked by `checkSplMint`). -/
def handleInitIncentives (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 113) Err.invalidInstructionData
  let mint ← AccountView.nextCursor cfg
  let tokProg ← AccountView.nextCursor mint
  checkRec cfg progId IncentiveConfig.size 0
  unroll_handler [Percolator.Incentives.Impl.initCfgPermQ]
    (Percolator.Incentives.Impl.initCfgPermQ.run
      ⟨LeanSVM.Verify.DslBranch.vec1 cfg, ix, progId⟩)
  requireOutlivesTx cfg
  AccountView.requireNonDup tokProg IErr.badParams
  checkTokenProg tokProg
  checkSplMint mint tokProg
  let a ← unroll_handler [Percolator.Incentives.Impl.initArgsQ]
    (Percolator.Incentives.Impl.initArgsQ.run
      ⟨LeanSVM.Verify.DslBranch.vec2 cfg mint, ix, progId⟩)
  let buf ← derivePda TAG_INC_MINT (AccountView.keyPtr cfg) (AccountView.keyPtr cfg) 0 progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr mint + 4) (buf + 72)) IErr.authMismatch
  let bump ← loadU8 buf 4
  let nowSlot ← getClockSlot
  Percolator.Incentives.Impl.initCfgStage a bump nowSlot cfg mint ix progId

/-- Initialize one genesis target at birth: `activeWeight := weight` (immediately
    in force), `pendingWeight := 0`, `pendingActivateEpoch := 0`. -/
def initGenesisTarget (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64) : SolanaM UInt64 := do
  let initMint ← IncentiveConfig.get_initEpochMint (AccountView.dataPtr cfg)
  let tData := AccountView.dataPtr target
  checkSized target progId IncentiveTarget.size
  SolanaM.require ((← IncentiveTarget.get_magic tData) == 0)
    Err.accountAlreadyInitialized
  let kind ← loadU8 ixEntry 0
  let weight ← loadU64 ixEntry 65
  SolanaM.require (kind <= 4) IErr.badParams
  SolanaM.require (weight > 0 && weight <= BPS_DEN) IErr.badParams
  let newSum ← checkedAdd64 weightSum weight
  SolanaM.require (newSum <= BPS_DEN) IErr.badParams
  checkPdaKey target progId TAG_INC_TARGET
    (AccountView.keyPtr cfg) (ixEntry + 1) 32
  SolanaM.require (idx < maxTargets && maxTargets <= MAX_TARGETS)
    IErr.targetsFull
  let slice0 ← mulDiv64 initMint weight BPS_DEN
  SolanaM.require (slice0 > 0) IErr.badParams
  Percolator.Incentives.Impl.genesisTargetStage kind weight idx cfg target ixEntry progId
  return newSum

/-- Protocol-level cap on genesis targets initialized in a single `InitIncentives` instruction
    (conservative upper bound for top-level Solana transactions: `114 + 15 * 73 = 1209` raw
    instruction bytes before tx headers/keys/signatures, applying to both top-level and CPI calls). -/
abbrev MAX_GENESIS_TARGETS : UInt64 := 15

/-- Publish genesis target count and total reserved weight once all genesis targets are initialized. -/
@[inline] def initGenesisDone (cfg : AccountView) (idx weightSum : UInt64) : SolanaM Unit := do
  IncentiveConfig.set_targetCount (AccountView.dataPtr cfg) idx
  IncentiveConfig.set_weightReserve (AccountView.dataPtr cfg) weightSum

/-- One statically-unrolled genesis target step. Keeps every account cursor at a static account index
    (`accCursor 3 .. accCursor 17`) so `lean-svm`'s `TraceSpillSafe` verifies stack/account disjointness
    without widening across a dynamic cursor loop. -/
@[inline] def initGenesisStep (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (idx count maxTargets weightSum : UInt64)
    (nextStep : AccountView → UInt64 → UInt64 → SolanaM Unit) : SolanaM Unit := do
  if idx < count then
    SolanaM.require (n >= idx + 4) Err.notEnoughAccountKeys
    let entry := ixBase + idx * 73
    let newSum ← initGenesisTarget cfg cur progId entry idx maxTargets weightSum
    if idx + 1 < count then
      let next ← AccountView.nextCursor cur
      nextStep next (idx + 1) newSum
    else
      initGenesisDone cfg (idx + 1) newSum
  else
    initGenesisDone cfg idx weightSum

/-- Bounded straight-line unrolling of up to `MAX_GENESIS_TARGETS` (15) genesis targets. -/
@[inline] def initGenesisBound15 (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (count maxTargets : UInt64) : SolanaM Unit :=
  initGenesisStep n cfg progId ixBase cur 0 count maxTargets 0 fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun _ idx sum =>
  initGenesisDone cfg idx sum

/-- Op 0 with genesis targets. Backward-compatible extension of
    `handleInitIncentives`: when `ix.len > 113`, reads `initCount` at byte
    113 (`1 ≤ initCount ≤ 15`) and `initCount` target entries of `[kind:u8,
    targetKey:32, receiptProgram:32, weight:u64]` (73 bytes each) starting at
    byte 114. Each target must be a fresh writable account at the canonical PDA
    `["inct", cfg.key, targetKey]`, passed after `tokProg`.
    Genesis targets are immediately active (`activeWeight := weight`), and
    the total weight of all genesis targets must not exceed `BPS_DEN`.
    When `ix.len == 113`, this is exactly `handleInitIncentives`. -/
def handleInitWithGenesisTargets (input : Ptr) : SolanaM Unit := do
  handleInitIncentives input
  let (n, cfg, ix, progId) ← parseIxOnly input
  if ix.len > 113 then
    SolanaM.require (ix.len >= 114) IErr.badParams
    let initCount ← loadU8 ix.ptr 113
    let initCount64 : UInt64 := initCount.toUInt64
    SolanaM.require (initCount64 > 0 && initCount64 <= MAX_GENESIS_TARGETS) IErr.badParams
    let entryBytes ← checkedMul64 initCount64 73
    let needed ← checkedAdd64 114 entryBytes
    SolanaM.require (ix.len >= needed) IErr.badParams
    let maxTargets ← loadU64 ix.ptr 41
    SolanaM.require (initCount64 <= maxTargets) IErr.targetsFull
    SolanaM.require (n >= 3 + initCount64) Err.notEnoughAccountKeys
    let mint ← AccountView.nextCursor cfg
    let tokProg ← AccountView.nextCursor mint
    let firstTarget ← AccountView.nextCursor tokProg
    initGenesisBound15 n cfg progId (ix.ptr + 114) firstTarget initCount64 maxTargets

/-- Op 1 (`InitEpochPool`). Accounts: `cfg`, `target`, `pool`
    (writable, canonical address of `["incp", target.key, epoch]`).
    Data: `[1, epoch : u64]`. Permissionless, and only while `epoch` is the current epoch: the cap is the emission
    at the rate in force during that epoch, which no governance write can change while the epoch runs. -/
def handleInitEpochPool (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 9) Err.invalidInstructionData
  let target ← AccountView.nextCursor cfg
  let pool ← AccountView.nextCursor target
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
  checkSized pool progId EpochPool.size
  requireOutlivesTx pool
  let tData := AccountView.dataPtr target
  IncentiveTarget.require_cfg tData (AccountView.keyPtr cfg) IErr.cfgMismatch
  let poolClock : SolanaM UInt64 := do
    checkPdaKey pool progId TAG_INC_POOL (AccountView.keyPtr target) (ix.ptr + 1) 8
    getClockSlot
  Percolator.Incentives.Impl.initEpochPoolStage poolClock cfg target pool ix progId

/-- `forfeitPrev != 0` discards an unclaimed score, so it needs a sixth account: the signing receipt owner
    (whose key is at `ownerKey` in the receipt). `forfeitPrev == 0` needs nothing. -/
def checkForfeit (n : UInt64) (receipt : AccountView) (ownerKey : Ptr) (forfeitPrev : UInt8) : SolanaM Unit := do
  if forfeitPrev != 0 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    let owner ← AccountView.nextCursor receipt
    AccountView.requireNonDup owner IErr.notOwner
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) ownerKey) IErr.notOwner

/-- Op 2 (`SubmitReceipt`). Accounts: `cfg`, `target` (canonical address of `["inct", cfg.key, targetKey]`),
    `pool` (writable), `chk` (writable, canonical address of `["incc", cfg.key, receipt.key]`), `receipt`
    (external, read-only), and `owner` (signer, the receipt owner) on every call.
    Data: `[2, forfeitPrev : u8]`. Open while `nowSlot < claimOpenSlot(pool.epoch)`.
    Rolling into a newer epoch needs the previous score claimed, zero, or forfeited by the receipt owner.
    The last-counted watermark advances only when the credited delta is positive. -/
def handleSubmitReceipt (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 2) Err.invalidInstructionData
  let target ← AccountView.nextCursor cfg
  let pool ← AccountView.nextCursor target
  let chk ← AccountView.nextCursor pool
  let receipt ← AccountView.nextCursor chk
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
  checkRec pool progId EpochPool.size INC_POOL_MAGIC
  checkSized chk progId ReceiptCheckpoint.size
  AccountView.requireNonDup receipt IErr.receiptBad
  let (isVault, r) ← Percolator.Incentives.Impl.submitGuardReadStage cfg target pool chk receipt ix progId
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let owner ← AccountView.nextCursor receipt
  AccountView.requireNonDup owner IErr.notOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let rData := AccountView.dataPtr receipt
  let tData := AccountView.dataPtr target
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (rData + (if isVault then 40 else 48))) IErr.notOwner
  checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg) (tData + IncentiveTarget.targetKeyOff) 32
  checkPdaKey chk progId TAG_INC_CHK (AccountView.keyPtr cfg) (AccountView.keyPtr receipt) 32
  requireOutlivesTx chk
  let nowSlot ← getClockSlot
  Percolator.Incentives.Impl.submitCommitStage r isVault nowSlot cfg target pool chk receipt ix progId

/-- CPI-free part of `ClaimEpoch`: every check, the payout and both ledger updates. Returns the mint
    arguments `(tokProg, mint, destTok, incAuth, payout, cfgKeyPtr, bump)`. -/
@[inline] def claimPrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8) := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  let pool ← AccountView.nextCursor cfg
  let chk ← AccountView.nextCursor pool
  let owner ← AccountView.nextCursor chk
  let mint ← AccountView.nextCursor owner
  let destTok ← AccountView.nextCursor mint
  let incAuth ← AccountView.nextCursor destTok
  let tokProg ← AccountView.nextCursor incAuth
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec pool progId EpochPool.size INC_POOL_MAGIC
  checkRec chk progId ReceiptCheckpoint.size INC_CHK_MAGIC
  AccountView.requireNonDup owner IErr.badParams
  AccountView.requireNonDup mint IErr.badParams
  AccountView.requireNonDup destTok IErr.badParams
  AccountView.requireNonDup incAuth IErr.badParams
  AccountView.requireNonDup tokProg IErr.badParams
  let (payout, bump) ←
    Percolator.Incentives.Impl.claimStage getClockSlot cfg pool chk owner mint tokProg ix progId
  return (tokProg, mint, destTok, incAuth, payout, AccountView.keyPtr cfg, bump)

/-- Op 3 (`ClaimEpoch`). Accounts: `cfg`, `pool` (writable), `chk` (writable), `owner` (signer), `mint`,
    `destTok`, `incAuth`, `tokProg`. Data: `[3]`. Open once `nowSlot >= claimOpenSlot(pool.epoch)`.
    The only CPI is `MintTo` signed by `["incm", cfg.key, bump]`. -/
def handleClaimEpoch (input : Ptr) : SolanaM Unit := do
  let (tokProg, mint, destTok, incAuth, payout, cfgKey, bump) ← claimPrefix input
  tokenMintToSigned tokProg mint destTok incAuth payout TAG_INC_MINT cfgKey bump

/-- `AddTarget`: initialize a fresh target whose weight activates at `activateEpoch`. `ApplyGovProposal` has
    already checked that `target` sits at the canonical address of `["inct", cfg.key, targetKey]`. -/
def applyAddTarget (cfg target : AccountView) (progId pData : Ptr)
    (count maxTargets newValue activateEpoch proposalId : UInt64) (targetKind : UInt8) : SolanaM Unit := do
  checkSized target progId IncentiveTarget.size
  requireOutlivesTx target
  Percolator.Incentives.Impl.addTargetStage count maxTargets newValue activateEpoch proposalId
    targetKind cfg target pData progId

/-- A pending value may be promoted into `active` at `currentEpoch` unless it activated exactly at
    `currentEpoch` while the previous epoch still accepts receipts (`graceOver == false`): that promotion would
    change what the previous epoch reads. -/
@[inline] def promotable (activate currentEpoch : UInt64) (graceOver : Bool) : Bool :=
  activate == 0 || activate != currentEpoch || graceOver

/-- `SetTargetWeight`: promote an activated pending weight, then schedule `newValue` at `activateEpoch`. -/
def applySetWeight (cfg target : AccountView) (progId pData : Ptr)
    (newValue currentEpoch activateEpoch proposalId : UInt64) (graceOver : Bool) : SolanaM Unit := do
  checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
  Percolator.Incentives.Impl.setWeightStage newValue currentEpoch activateEpoch proposalId
    graceOver cfg target pData progId

/-- Op 4 (`ApplyGovProposal`). Accounts: `cfg` (writable), `prop` (read-only, owned by `cfg.govProgram`),
    `applied` (writable, canonical address of `["inca", cfg.key, prop.key]`), `target` (writable for target
    actions, and for `AddTarget` the canonical address of `["inct", cfg.key, prop.targetKey]`). Data: `[4]`.
    Permissionless and CPI-free. A weight or rate action fails with `graceOpen` while the pending value it would
    promote activated at the current epoch and the previous epoch is still inside its submission grace window
    (`(nowSlot - genesisSlot) % epochLenSlots < submitGraceSlots`). It succeeds from `claimOpenSlot` of the
    previous epoch onwards. -/
def handleApplyGovProposal (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let prop ← AccountView.nextCursor cfg
  let applied ← AccountView.nextCursor prop
  let target ← AccountView.nextCursor applied
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  AccountView.requireNonDup prop IErr.notGovernance
  checkSized applied progId AppliedProposal.size
  let r ← Percolator.Incentives.Impl.applyReadStage cfg prop applied ix progId
  checkPdaKey applied progId TAG_INC_APPLIED (AccountView.keyPtr cfg) (AccountView.keyPtr prop) 32
  requireOutlivesTx applied
  let pData := AccountView.dataPtr prop
  if r.actionKind == 0 then
    checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg) (pData + GovProposal.targetKeyOff) 32
  let nowSlot ← getClockSlot
  let (currentEpoch, graceOver, activateEpoch) ←
    unroll_handler [Percolator.Incentives.Impl.applyCompute, Percolator.Incentives.Impl.applyDeadlineScalar,
      Percolator.Incentives.Impl.scalarMul] (Percolator.Incentives.Impl.applyCompute r nowSlot).run
  Percolator.Incentives.Impl.appliedStage r.proposalId cfg prop applied ix progId
  if r.actionKind == 0 then
    applyAddTarget cfg target progId pData r.count r.maxTargets r.newValue activateEpoch r.proposalId
      r.targetKind
  else if r.actionKind == 1 then
    applySetWeight cfg target progId pData r.newValue currentEpoch activateEpoch r.proposalId graceOver
  else if r.actionKind == 2 then
    Percolator.Incentives.Impl.setRateStage r currentEpoch activateEpoch graceOver cfg ix progId
  else
    SolanaM.fail IErr.badParams

/-- Op 5 account prefix: `payer`, `record`, `sysProg` via `parseSlotsFlat`. -/
@[inline] def allocAccounts (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView) :=
  unroll_entry_flat
    (LeanSVM.Verify.DslGenericEntry.parseSlotsFlat 3 (firstAccount input) IErr.badParams
      fun a _ => Pure.pure (a 0, a 1, a 2))

/-- CPI-free part of `AllocRecord`. Returns `(payer, record, sysProg, progId, size, lamports, seedBuf)`. -/
@[inline] def allocRecPrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × Ptr × UInt64 × UInt64 × Ptr) := do
  let (n, _, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 74) Err.invalidInstructionData
  let (payer, record, sysProg) ← allocAccounts input
  let (kind, lamports) ← Percolator.Incentives.Impl.allocArgsQ.run
    ⟨LeanSVM.Verify.DslBranch.vec1 payer, ix, progId⟩
  let tag := if kind == 0 then TAG_INC_POOL else if kind == 1 then TAG_INC_CHK
    else if kind == 2 then TAG_INC_APPLIED else TAG_INC_TARGET
  let size := if kind == 0 then EpochPool.size else if kind == 1 then ReceiptCheckpoint.size
    else if kind == 2 then AppliedProposal.size else IncentiveTarget.size
  let buf ← allocPrefix record sysProg progId tag (ix.ptr + 10) (ix.ptr + 42) (if kind == 0 then 8 else 32)
  return (payer, record, sysProg, progId, size, lamports, buf)

/-- Op 5 (`AllocRecord`). Accounts: `payer` (signer, writable), `record` (writable), `sysProg`.
    Data: `[5, kind, lamports : u64, k1 : 32, k2 : 32]` with `kind`: `0` epoch pool `(target.key, epoch)`,
    `1` checkpoint `(cfg.key, receipt.key)`, `2` applied marker `(cfg.key, proposal.key)`,
    `3` target `(cfg.key, targetKey)`. System-program CPIs only. -/
def handleAllocRecord (input : Ptr) : SolanaM Unit := do
  let (payer, record, sysProg, progId, size, lamports, buf) ← allocRecPrefix input
  allocTail payer record sysProg progId size lamports buf

/-- Op 6 (`CloseReceiptCheckpoint`). Accounts: `cfg`, `chk` (writable), `owner` (signer), `dest` (writable).
    Data: `[6]` or `[6, forfeitPrev]`. -/
def handleCloseReceiptCheckpoint (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let chk ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor chk
  let dest ← AccountView.nextCursor owner
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec chk progId ReceiptCheckpoint.size INC_CHK_MAGIC
  AccountView.requireNonDup owner IErr.badParams
  Percolator.Incentives.Impl.closeChkGuardStage cfg chk owner ix progId
  let forfeit ← if ix.len >= 2 then loadU8 ix.ptr 1 else pure 0
  Percolator.Incentives.Impl.closeChkStage getClockSlot forfeit cfg chk owner ix progId
  let target ← resolveDrainDest owner dest 2 IErr.badParams
  drainClosedAccount chk target

/-- Op 7 (`CloseAppliedProposal`). Accounts: `cfg`, `prop`, `applied` (writable), `dest` (writable).
    Data: `[7]`. -/
def handleCloseAppliedProposal (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let prop ← AccountView.nextCursor cfg
  let applied ← AccountView.nextCursor prop
  let dest ← AccountView.nextCursor applied
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  AccountView.requireNonDup prop IErr.notGovernance
  checkRec applied progId AppliedProposal.size INC_APPLIED_MAGIC
  Percolator.Incentives.Impl.closeAppliedGuardStage cfg prop applied ix progId
  checkPdaKey applied progId TAG_INC_APPLIED (AccountView.keyPtr cfg) (AccountView.keyPtr prop) 32
  Percolator.Incentives.Impl.closeAppliedStage getClockSlot cfg prop applied ix progId
  drainClosedAccount applied dest

/-- Op 8 (`VetoPendingActivation`). Accounts: `cfg` (writable), `origProp` (read-only, owned by
    `cfg.govProgram`), `target` (writable for `actionKind ∈ {0, 1}`, read-only/ignored for
    `actionKind == 2`). Data: `[8]`. Permissionless, CPI-free, instant (zero activation delay).
    Only cancels the exact pending proposal (`pendingPropId == origProp.proposalId`) while it is
    still strictly pending activation (`pendingActivateEpoch > currentEpoch`). For `AddTarget`
    (`actionKind == 0`), also requires `activeWeight == 0` and resets `target.magic := 0` and
    decrements `cfg.targetCount` so the target slot can be cleanly re-proposed. -/
def handleVetoPendingActivation (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let origProp ← AccountView.nextCursor cfg
  let target ← AccountView.nextCursor origProp
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  AccountView.requireNonDup origProp IErr.notGovernance
  let r ← Percolator.Incentives.Impl.vetoGateStage cfg origProp ix progId
  let nowSlot ← getClockSlot
  let currentEpoch ←
    unroll_handler [Percolator.Incentives.Impl.vetoEpoch] (Percolator.Incentives.Impl.vetoEpoch r nowSlot).run
  if r.actionKind == 2 then
    Percolator.Incentives.Impl.vetoRateStage currentEpoch r.proposalId cfg ix progId
  else if r.actionKind == 0 || r.actionKind == 1 then
    checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
    Percolator.Incentives.Impl.vetoTargetGuardStage cfg target ix progId
    let pData := AccountView.dataPtr origProp
    if r.actionKind == 0 then
      checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg)
        (pData + GovProposal.targetKeyOff) 32
      Percolator.Incentives.Impl.vetoAddStage currentEpoch r.proposalId cfg target ix progId
    else
      SolanaM.require (← pubkeyEq (AccountView.keyPtr target)
        (pData + GovProposal.targetKeyOff)) IErr.cfgMismatch
      Percolator.Incentives.Impl.vetoWeightStage currentEpoch r.proposalId cfg target ix progId
  else
    SolanaM.fail IErr.badParams

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitWithGenesisTargets input
  else if op == 1 then handleInitEpochPool input
  else if op == 2 then handleSubmitReceipt input
  else if op == 3 then handleClaimEpoch input
  else if op == 4 then handleApplyGovProposal input
  else if op == 5 then handleAllocRecord input
  else if op == 6 then handleCloseReceiptCheckpoint input
  else if op == 7 then handleCloseAppliedProposal input
  else if op == 8 then handleVetoPendingActivation input
  else SolanaM.fail IErr.badOp

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.IncentivesModule
