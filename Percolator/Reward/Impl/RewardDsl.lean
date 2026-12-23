import Percolator.Reward.Impl.Layout
import LeanSVM.Svm.Decl
import LeanSVM.Svm.DeclExt
import LeanSVM.Svm.DeclStage

/-!
# Percolator.Reward.Impl.RewardDsl

Declarative `LeanSVM.Svm` DSL parts of `Percolator.RewardModule`: every item below is compiled into
the handler that `RewardModule.dispatch` runs.

* `Query` guard and read phases, in the exact order (and with the exact error code) of each check.
* `initCommit`, `startCommit`: the `VerifiedPostStage` final `RewardCfg` words of Ops 0 and 1.
* `submitBidCommit`: the `VerifiedPostStageN 2` post-CPI stage of Op 2 (`SubmitBid`).
* `settleCommit`: the `VerifiedPostStage` final `RewardCfg` commit of Op 3 (`SettleEpoch`).
* `claimCloseWrites`, `claimQuoteStage`, `claimPendStage`, `claimDustCommit`, `claimCommit`:
  the declarative close, ledger, dust-sweep (`VerifiedPostStageN 2`) and final log
  (`VerifiedPostStage`) stages of Op 4 (`ClaimQuote`).

Slot indices are `Fin` numbers into the `slot5` / `slot8` tables of `lean-svm` (`startCursor` for the
ten accounts of Op 1). Account loading, CPIs, syscalls and the remaining writes stay in
`Percolator.RewardModule`.
-/
namespace Percolator.RewardModule.Dsl

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslPostStage
open Percolator

/-! ### 1. Shared record guards -/

/-- `cfg` is a program-owned `RewardCfg`: owner, exact size, magic. -/
@[inline] def rewardCfgQ {ι : Type} {l : Nat} (cfg : ι) : Query ι l Unit := do
  Query.check (← Query.same (.owner cfg) .program) Err.illegalOwner
  Query.check ((← Query.size cfg) == RewOff.size) Err.invalidAccountData
  Query.check ((← Query.tag cfg RewOff.magic) == MAGIC_REWARD) PErr.invalidMagic

/-- `ep` is a program-owned `EpochState` of `cfg`: owner, exact size, magic, back-pointer. -/
@[inline] def epochAccQ {ι : Type} {l : Nat} (ep cfg : ι) : Query ι l Unit := do
  Query.check (← Query.same (.owner ep) .program) Err.illegalOwner
  Query.check ((← Query.size ep) == EpochOff.size) Err.invalidAccountData
  Query.check ((← Query.tag ep EpochOff.magic) == MAGIC_EPOCH) PErr.invalidMagic
  Query.check (← Query.same (.field ep EpochOff.cfg) (.account cfg)) RErr.epochMismatch

/-! ### 2. Op 0 (`InitReward`) -/

/-- Op 0 accounts read by the guard phases, in `slot5` order. -/
abbrev InitSlot := Fin 5

namespace InitSlot
abbrev cfg : Fin 5 := 0
abbrev percProg : Fin 5 := 1
abbrev dex : Fin 5 := 2
abbrev mkt : Fin 5 := 3
abbrev quoteMint : Fin 5 := 4
end InitSlot

/-- `cfg` is a signing, writable, program-owned and still blank `RewardCfg`. -/
@[inline] def initCfgQ : Query InitSlot 28 Unit := do
  Query.check (← Query.signer .cfg) Err.missingRequiredSignature
  Query.check (← Query.writable .cfg) Err.invalidAccountData
  Query.check (← Query.same (.owner .cfg) .program) Err.illegalOwner
  Query.check ((← Query.lamports .cfg) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size .cfg) == RewOff.size) Err.invalidAccountData
  Query.check ((← Query.tag .cfg 0) == 0) Err.accountAlreadyInitialized

/-- `dex` and `mkt` are genuine `percProg` records, bound to each other and to `quoteMint`. -/
@[inline] def initMarketQ : Query InitSlot 28 Unit := do
  Query.check (← Query.same (.owner .dex) (.account .percProg)) Err.illegalOwner
  Query.check ((← Query.size .dex) == DexOff.size) Err.invalidAccountData
  Query.check ((← Query.tag .dex DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  Query.check (← Query.same (.owner .mkt) (.account .percProg)) Err.illegalOwner
  Query.check ((← Query.size .mkt) == MktOff.size) Err.invalidAccountData
  Query.check ((← Query.tag .mkt MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  Query.check (← Query.same (.account .dex) (.field .mkt MktOff.dex)) RErr.dexMismatch
  Query.check (← Query.same (.account .quoteMint) (.field .dex DexOff.quoteMint)) RErr.mintMismatch

/-- Decoded instruction arguments of Op 0 (`InitReward`). -/
structure InitIxArgs where
  bump              : UInt8
  burnMode          : UInt8
  epochSlots        : UInt64
  minBatchQuote     : UInt64
  initReserveRateE6 : UInt64

/-- Read Op 0 instruction arguments: `(bump, burnMode, epochSlots, minBatchQuote, initReserveRateE6)`. -/
@[inline] def initIxArgsQ : Query InitSlot 28 InitIxArgs := do
  let bump ← Query.argByteAt 1
  let burnMode ← Query.argByteAt 2
  let epochSlots ← Query.arg 4
  let minBatchQuote ← Query.arg 12
  let initReserveRateE6 ← Query.arg 20
  return ⟨bump, burnMode, epochSlots, minBatchQuote, initReserveRateE6⟩

/-- Validate Op 0 batch-configuration parameters. -/
@[inline] def initParamChecksScalar (a : InitIxArgs) : Query.Scalar Unit := do
  Query.Scalar.require (a.epochSlots >= MIN_EPOCH_SLOTS && a.epochSlots <= MAX_EPOCH_SLOTS)
    PErr.invalidParams
  Query.Scalar.require (a.minBatchQuote >= 1) PErr.invalidParams
  Query.Scalar.require (a.minBatchQuote <= 4_611_686_018_427) PErr.invalidParams
  Query.Scalar.require (a.initReserveRateE6 >= MIN_RATE_E6 && a.initReserveRateE6 <= MAX_RATE_E6)
    PErr.invalidParams

/-- The three batch parameters Op 0 commits last. -/
structure InitParams where
  epochSlots        : UInt64
  minBatchQuote     : UInt64
  initReserveRateE6 : UInt64

/-- Op 0 final stage. `prefixStage` performs every guard and all other `RewardCfg` writes.
    The stage then writes the three batch parameters (no event). -/
@[inline] def initCommit (prefixStage : Query.Cursor InitSlot → SolanaM InitParams) :
    VerifiedPostStage InitSlot 0 InitParams Unit Unit :=
  VerifiedPostStageN.mk1 (prefixStage := prefixStage) (target := .cfg)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun d _ _ _ =>
      LeanSVM.Writes.nil.put RewOff.reserveRateE6 d.initReserveRateE6
        |>.put RewOff.minBatchQuote d.minBatchQuote
        |>.put RewOff.epochSlots d.epochSlots)

/-! ### 3. Op 1 (`StartEpoch`) -/

/-- Accounts of Op 1, in instruction order. -/
inductive StartSlot where
  | cfg | epoch | dex | mkt | rewAuth | quoteMint | dexVault | quoteVault | quoteTokProg | percProg

@[inline] def startCursor (cfg epoch dex mkt rewAuth quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Query.Cursor StartSlot where
  slot
    | .cfg => cfg
    | .epoch => epoch
    | .dex => dex
    | .mkt => mkt
    | .rewAuth => rewAuth
    | .quoteMint => quoteMint
    | .dexVault => dexVault
    | .quoteVault => quoteVault
    | .quoteTokProg => quoteTokProg
    | .percProg => percProg
  ix := ix
  pid := progId

/-- Writable records, a blank epoch, no active epoch, and every pinned key. -/
@[inline] def startGuardQ : Query StartSlot 0 Unit := do
  Query.check (← Query.writable .cfg) Err.invalidAccountData
  Query.check (← Query.writable .epoch) Err.invalidAccountData
  rewardCfgQ .cfg
  Query.check (← Query.same (.owner .epoch) .program) Err.illegalOwner
  Query.check ((← Query.lamports .epoch) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size .epoch) == EpochOff.size) Err.invalidAccountData
  Query.check ((← Query.tag .epoch 0) == 0) Err.accountAlreadyInitialized
  Query.check ((← Query.word .cfg RewOff.activeQuote) == 0) RErr.epochActive
  Query.check (← Query.same (.account .percProg) (.field .cfg RewOff.percProg)) RErr.progMismatch
  Query.check (← Query.same (.account .dex) (.field .cfg RewOff.dex)) RErr.dexMismatch
  Query.check (← Query.same (.account .mkt) (.field .cfg RewOff.market)) RErr.mktMismatch
  Query.check (← Query.same (.account .quoteMint) (.field .cfg RewOff.quoteMint)) RErr.mintMismatch
  Query.check (← Query.same (.account .quoteVault) (.field .cfg RewOff.quoteVault)) RErr.vaultMismatch

/-- `quoteMint` and `quoteVault` belong to the token program and the vault to `rewAuthPda`. -/
@[inline] def startVaultQ : Query StartSlot 0 Unit := do
  Query.check (← Query.same (.owner .quoteMint) (.account .quoteTokProg)) PErr.invalidTokenProg
  Query.check (← Query.same (.owner .quoteVault) (.account .quoteTokProg)) PErr.invalidTokenProg
  Query.check ((← Query.size .quoteVault) >= 165) RErr.vaultMismatch
  Query.check (← Query.same (.field .quoteVault 32) (.account .rewAuth)) RErr.recipientBad

/-- Read `cfg` pot parameters, add `pulled` to `rolloverQuote`, and check minimum batch funding. -/
@[inline] def startPotQ (mktTerminal : Bool) (pulled : UInt64) :
    Query StartSlot 0 (UInt64 × UInt64 × UInt64) := do
  let roll ← Query.word .cfg RewOff.rolloverQuote
  let totalPot ← Query.add roll pulled
  let minBatch ← Query.word .cfg RewOff.minBatchQuote
  let resRate ← Query.word .cfg RewOff.reserveRateE6
  Query.check (totalPot >= minBatch || (mktTerminal && totalPot > 0)) RErr.belowMinBatch
  return (totalPot, minBatch, resRate)

/-- Five aligned `u64` fields written when initialising a fresh `EpochState`. -/
@[inline] def startEpochFieldsWrites (newId epochPot virtBids curSlot endSlot : UInt64) :
    LeanSVM.Writes :=
  LeanSVM.Writes.nil
    |>.put EpochOff.endSlot endSlot
    |>.put EpochOff.startSlot curSlot
    |>.put EpochOff.virtBids virtBids
    |>.put EpochOff.quotePot epochPot
    |>.put EpochOff.epochId newId

/-- Values fixed by `StartEpoch` before the final `RewardCfg` commit. -/
structure StartDone where
  newId      : UInt64
  epochPot   : UInt64
  excessRoll : UInt64
  virtBids   : UInt64
  endSlot    : UInt64

/-- Op 1 final stage. `prefixStage` initialises the `EpochState` and stores the active epoch key.
    The stage then writes the three `RewardCfg` words and logs the new epoch. -/
@[inline] def startCommit (prefixStage : Query.Cursor StartSlot → SolanaM StartDone) :
    VerifiedPostStage StartSlot 0 StartDone Unit Unit :=
  VerifiedPostStageN.mk1 (prefixStage := prefixStage) (target := .cfg)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun d _ _ _ =>
      LeanSVM.Writes.nil.put RewOff.rolloverQuote d.excessRoll
        |>.put RewOff.activeQuote d.epochPot
        |>.put RewOff.activeEpochId d.newId)
    (event := fun d _ _ _ => DeclEvent.of EVT_EPOCH_START d.newId d.epochPot d.virtBids d.endSlot)

/-! ### 4. Op 2 (`SubmitBid`) -/

/-- Accounts of Op 2, in instruction order (`slot8`). -/
abbrev BidSlot := Fin 8

namespace BidSlot
abbrev cfg : Fin 8 := 0
abbrev epoch : Fin 8 := 1
abbrev receipt : Fin 8 := 2
abbrev bidder : Fin 8 := 3
abbrev bidderTok : Fin 8 := 4
abbrev escrow : Fin 8 := 5
abbrev mint : Fin 8 := 6
abbrev tokProg : Fin 8 := 7
end BidSlot

/-- Guards before the clock read: signer, writability, records, and an open active epoch. -/
@[inline] def bidOpenQ : Query BidSlot 9 Unit := do
  Query.check (← Query.signer .bidder) Err.missingRequiredSignature
  Query.check (← Query.writable .epoch) Err.invalidAccountData
  Query.check (← Query.writable .receipt) Err.invalidAccountData
  rewardCfgQ .cfg
  epochAccQ .epoch .cfg
  Query.check ((← Query.word .cfg RewOff.activeQuote) > 0) RErr.epochClosed
  Query.check (← Query.same (.account .epoch) (.field .cfg RewOff.activeEpochAcc)) RErr.epochMismatch
  Query.check ((← Query.byte .epoch EpochOff.settled) == 0) RErr.epochClosed

/-- Decoded Op 2 arguments: bid amount, epoch id and the receipt's magic word. -/
structure BidArgs where
  amount : UInt64
  epId   : UInt64
  rMagic : UInt32

/-- Guards after the clock read: deadline, pinned token accounts, amount and receipt record. -/
@[inline] def bidArgsQ (curSlot : UInt64) : Query BidSlot 9 BidArgs := do
  let endSlot ← Query.word .epoch EpochOff.endSlot
  Query.check (curSlot < endSlot) RErr.epochClosed
  Query.check (← Query.same (.account .escrow) (.field .cfg RewOff.targetEscrow)) RErr.vaultMismatch
  Query.check ((← Query.size .escrow) >= 165) RErr.vaultMismatch
  Query.check (← Query.same (.account .mint) (.field .cfg RewOff.targetMint)) RErr.mintMismatch
  Query.check (← Query.same (.account .tokProg) (.field .cfg RewOff.targetTokProg)) Err.incorrectProgramId
  Query.check (!(← Query.same (.account .bidderTok) (.account .escrow))) PErr.aliasedAccounts
  let amount ← Query.arg 1
  Query.check (amount > 0) PErr.invalidParams
  Query.check (← Query.same (.owner .receipt) .program) Err.illegalOwner
  Query.check ((← Query.lamports .receipt) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size .receipt) == BidOff.size) Err.invalidAccountData
  let epId ← Query.word .epoch EpochOff.epochId
  let rMagic ← Query.tag .receipt BidOff.magic
  return ⟨amount, epId, rMagic⟩

/-- A fresh `BidReceipt` must sign its own initialisation. -/
@[inline] def bidReceiptSignerQ : Query BidSlot 9 Unit := do
  Query.check (← Query.signer .receipt) Err.missingRequiredSignature

/-- Read pre-transfer escrow balance and `cfg.targetDecimals`. -/
@[inline] def bidPreTransferQ : Query BidSlot 9 (UInt64 × UInt8) := do
  let preBal ← Query.word .escrow 64
  let tDec ← Query.byte .cfg RewOff.targetDecimals
  return (preBal, tDec)

/-- An existing receipt must be this bidder's receipt for this epoch. -/
@[inline] def bidReceiptQ (rMagic : UInt32) (epId : UInt64) : Query BidSlot 9 Unit := do
  Query.check (rMagic == MAGIC_BID) PErr.invalidMagic
  Query.check (← Query.same (.field .receipt BidOff.cfg) (.account .cfg)) RErr.epochMismatch
  Query.check (← Query.same (.field .receipt BidOff.epochAcc) (.account .epoch)) RErr.epochMismatch
  Query.check (← Query.same (.field .receipt BidOff.bidder) (.account .bidder)) PErr.unauthorized
  Query.check ((← Query.word .receipt BidOff.epochId) == epId) RErr.epochMismatch

/-- Post-transfer values: the measured escrow delta and the two new totals. -/
structure BidTotals where
  received   : UInt64
  newTotBids : UInt64
  newRecAmt  : UInt64

/-- Measure the escrow delta against `preBal` and add it to the epoch and receipt totals.
    `totalBids + received + virtBids` must not overflow. -/
@[inline] def bidTotalsQ (preBal : UInt64) : Query BidSlot 0 BidTotals := do
  let postBal ← Query.word .escrow 64
  let received ← Query.sub postBal preBal
  Query.check (received > 0) PErr.invalidParams
  let totBids ← Query.word .epoch EpochOff.totalBids
  let newTotBids ← Query.add totBids received
  let virtBids ← Query.word .epoch EpochOff.virtBids
  let _ ← Query.add newTotBids virtBids
  let recAmt ← Query.word .receipt BidOff.amount
  let newRecAmt ← Query.add recAmt received
  return ⟨received, newTotBids, newRecAmt⟩

/-- Op 2 post-CPI stage. `prefixStage` performs the guards, receipt set-up and token transfer and
    returns `(epochId, escrow balance before the transfer)`. The stage then writes
    `epoch.totalBids` and `receipt.amount` and logs the bid. -/
@[inline] def submitBidCommit (prefixStage : Query.Cursor BidSlot → SolanaM (UInt64 × UInt64)) :
    VerifiedPostStageN 2 BidSlot 0 (UInt64 × UInt64) BidTotals BidTotals :=
  VerifiedPostStageN.mk2 (prefixStage := prefixStage) (t₁ := .epoch) (t₂ := .receipt)
    (read := fun g => bidTotalsQ g.2)
    (compute := fun _ totals _ => pure totals)
    (f₁ := fun _ _ _ totals => LeanSVM.Writes.nil.put EpochOff.totalBids totals.newTotBids)
    (f₂ := fun _ _ _ totals => LeanSVM.Writes.nil.put BidOff.amount totals.newRecAmt)
    (event := fun g _ _ totals =>
      DeclEvent.of EVT_SUBMIT_BID g.1 totals.received totals.newRecAmt totals.newTotBids)

/-! ### 5. Op 3 (`SettleEpoch`) -/

/-- Op 3 accounts read by the guard phases, in `slot5` order. -/
abbrev SettleSlot := Fin 5

namespace SettleSlot
abbrev cfg : Fin 5 := 0
abbrev epoch : Fin 5 := 1
abbrev escrow : Fin 5 := 2
abbrev mint : Fin 5 := 3
abbrev tokProg : Fin 5 := 4
end SettleSlot

/-- Guards before the clock read: writability, records, and an unsettled active epoch. -/
@[inline] def settleOpenQ : Query SettleSlot 0 Unit := do
  Query.check (← Query.writable .cfg) Err.invalidAccountData
  Query.check (← Query.writable .epoch) Err.invalidAccountData
  rewardCfgQ .cfg
  epochAccQ .epoch .cfg
  Query.check ((← Query.word .cfg RewOff.activeQuote) > 0) RErr.epochClosed
  Query.check (← Query.same (.account .epoch) (.field .cfg RewOff.activeEpochAcc)) RErr.epochMismatch
  Query.check ((← Query.byte .epoch EpochOff.settled) == 0) RErr.epochClosed

/-- Decoded epoch and config values used by settlement. -/
structure SettleArgs where
  qPot     : UInt64
  virtBids : UInt64
  totBids  : UInt64
  epId     : UInt64
  bump     : UInt8
  burnMode : UInt8

/-- Guards after the clock read (epoch over, pinned token accounts), then the settlement inputs. -/
@[inline] def settleArgsQ (curSlot : UInt64) : Query SettleSlot 0 SettleArgs := do
  let endSlot ← Query.word .epoch EpochOff.endSlot
  Query.check (curSlot >= endSlot) RErr.epochNotEnded
  Query.check (← Query.same (.account .escrow) (.field .cfg RewOff.targetEscrow)) RErr.vaultMismatch
  Query.check (← Query.same (.account .mint) (.field .cfg RewOff.targetMint)) RErr.mintMismatch
  Query.check (← Query.same (.account .tokProg) (.field .cfg RewOff.targetTokProg)) Err.incorrectProgramId
  let qPot ← Query.word .epoch EpochOff.quotePot
  let virtBids ← Query.word .epoch EpochOff.virtBids
  let totBids ← Query.word .epoch EpochOff.totalBids
  let epId ← Query.word .epoch EpochOff.epochId
  let bump ← Query.byte .cfg RewOff.pdaBump
  let burnMode ← Query.byte .cfg RewOff.burnMode
  return ⟨qPot, virtBids, totBids, epId, bump, burnMode⟩

/-- Exact `xy = k` clearing payout `floor(Q_e * B_e / (B_e + B_virt))` when `totBids > 0`. -/
@[inline] def settleQuotePaidScalar (qPot totBids virtBids : UInt64) : Query.Scalar UInt64 := do
  let denom ← Query.Scalar.add totBids virtBids
  Query.Scalar.mulDiv qPot totBids denom

/-- Dead-sink account validation for `burnMode = 1` (`0: cfg`, `1: targetEscrow`, `2: burnSinkTok`).
    Returns `cfg.targetDecimals`. -/
@[inline] def settleSinkQ : Query (Fin 3) 0 UInt8 := do
  Query.check (← Query.same (.account 2) (.field 0 RewOff.burnSinkTok)) RErr.sinkMismatch
  Query.check (!(← Query.same (.account 1) (.account 2))) PErr.aliasedAccounts
  Query.byte 0 RewOff.targetDecimals

/-- Compute `rollover = qPot - quotePaid` and read `cfg.reserveRateE6`. -/
@[inline] def settlePostQ (qPot quotePaid : UInt64) : Query SettleSlot 0 (UInt64 × UInt64) := do
  let rollover ← Query.sub qPot quotePaid
  let prevRate ← Query.word .cfg RewOff.reserveRateE6
  return (rollover, prevRate)

/-- Values fixed by settlement before the final `RewardCfg` commit. -/
structure SettleDone where
  epId      : UInt64
  quotePaid : UInt64
  totBids   : UInt64
  rollover  : UInt64
  nextRate  : UInt64

/-- The new `RewardCfg` buckets and counters. -/
structure SettleTotals where
  newRoll : UInt64
  newPend : UInt64
  newTotQ : UInt64
  newTotB : UInt64

/-- Read `cfg` and add this settlement to it. The two lifetime counters saturate, so analytics
    can never block `SettleEpoch`. -/
@[inline] def settleTotalsQ (d : SettleDone) : Query SettleSlot 0 SettleTotals := do
  let roll ← Query.word .cfg RewOff.rolloverQuote
  let newRoll ← Query.add roll d.rollover
  let pend ← Query.word .cfg RewOff.pendingClaims
  let newPend ← Query.add pend d.quotePaid
  let totQ ← Query.word .cfg RewOff.totalQuoteSpent
  let newTotQ := satAdd64 totQ d.quotePaid
  let totB ← Query.word .cfg RewOff.totalTargetBurned
  let newTotB := satAdd64 totB d.totBids
  return ⟨newRoll, newPend, newTotQ, newTotB⟩

/-- Op 3 final stage. `prefixStage` performs the guards, the burn or sink CPI and the epoch writes.
    The stage then writes the five `RewardCfg` words and logs the settlement. -/
@[inline] def settleCommit (prefixStage : Query.Cursor SettleSlot → SolanaM SettleDone) :
    VerifiedPostStage SettleSlot 0 SettleDone SettleTotals SettleTotals :=
  VerifiedPostStageN.mk1 (prefixStage := prefixStage) (target := .cfg)
    (read := settleTotalsQ)
    (compute := fun _ totals _ => pure totals)
    (fields := fun d _ _ totals =>
      LeanSVM.Writes.nil.put RewOff.reserveRateE6 d.nextRate
        |>.put RewOff.totalTargetBurned totals.newTotB
        |>.put RewOff.totalQuoteSpent totals.newTotQ
        |>.put RewOff.pendingClaims totals.newPend
        |>.put RewOff.rolloverQuote totals.newRoll)
    (event := fun d _ _ _ => DeclEvent.of EVT_SETTLE_EPOCH d.epId d.quotePaid d.totBids d.nextRate)

/-! ### 6. Op 4 (`ClaimQuote`) -/

/-- Op 4 accounts read by the guard phases, in `slot8` order. -/
abbrev ClaimSlot := Fin 8

namespace ClaimSlot
abbrev cfg : Fin 8 := 0
abbrev epoch : Fin 8 := 1
abbrev receipt : Fin 8 := 2
abbrev bidder : Fin 8 := 3
abbrev quoteVault : Fin 8 := 4
abbrev bidderTok : Fin 8 := 5
abbrev quoteMint : Fin 8 := 6
abbrev quoteTokProg : Fin 8 := 7
end ClaimSlot

/-- Signer, writability, a settled epoch, this bidder's receipt and the pinned quote accounts.
    Returns the epoch id. -/
@[inline] def claimGuardQ : Query ClaimSlot 0 UInt64 := do
  Query.check (← Query.signer .bidder) Err.missingRequiredSignature
  Query.check (← Query.writable .cfg) Err.invalidAccountData
  Query.check (← Query.writable .epoch) Err.invalidAccountData
  Query.check (← Query.writable .receipt) Err.invalidAccountData
  Query.check (← Query.writable .bidder) Err.invalidAccountData
  Query.check (!(← Query.same (.account .receipt) (.account .bidder))) PErr.aliasedAccounts
  rewardCfgQ .cfg
  epochAccQ .epoch .cfg
  Query.check ((← Query.byte .epoch EpochOff.settled) == 1) RErr.epochNotEnded
  Query.check (← Query.same (.owner .receipt) .program) Err.illegalOwner
  Query.check ((← Query.size .receipt) == BidOff.size) Err.invalidAccountData
  Query.check ((← Query.tag .receipt BidOff.magic) == MAGIC_BID) PErr.invalidMagic
  Query.check (← Query.same (.field .receipt BidOff.cfg) (.account .cfg)) RErr.epochMismatch
  Query.check (← Query.same (.field .receipt BidOff.epochAcc) (.account .epoch)) RErr.epochMismatch
  Query.check (← Query.same (.field .receipt BidOff.bidder) (.account .bidder)) PErr.unauthorized
  let epId ← Query.word .epoch EpochOff.epochId
  Query.check ((← Query.word .receipt BidOff.epochId) == epId) RErr.epochMismatch
  Query.check (← Query.same (.account .quoteVault) (.field .cfg RewOff.quoteVault)) RErr.vaultMismatch
  Query.check (← Query.same (.account .quoteMint) (.field .cfg RewOff.quoteMint)) RErr.mintMismatch
  Query.check (!(← Query.same (.account .quoteVault) (.account .bidderTok))) PErr.aliasedAccounts
  return epId

/-- Decoded epoch and receipt values used by a claim. -/
structure ClaimArgs where
  qPot     : UInt64
  virtBids : UInt64
  totBids  : UInt64
  bidAmt   : UInt64

/-- Token-program ownership of the quote accounts, then the payout inputs. -/
@[inline] def claimArgsQ : Query ClaimSlot 0 ClaimArgs := do
  Query.check (← Query.same (.owner .quoteMint) (.account .quoteTokProg)) PErr.invalidTokenProg
  Query.check (← Query.same (.owner .quoteVault) (.account .quoteTokProg)) PErr.invalidTokenProg
  let qPot ← Query.word .epoch EpochOff.quotePot
  let virtBids ← Query.word .epoch EpochOff.virtBids
  let totBids ← Query.word .epoch EpochOff.totalBids
  let bidAmt ← Query.word .receipt BidOff.amount
  return ⟨qPot, virtBids, totBids, bidAmt⟩

/-- Exact uniform `xy = k` payout: `floor(Q_e * b_i / (B_e + B_virt))`. -/
@[inline] def claimPayoutScalar (a : ClaimArgs) : Query.Scalar UInt64 := do
  let denom ← Query.Scalar.add a.totBids a.virtBids
  Query.Scalar.mulDiv a.qPot a.bidAmt denom

/-- Clear all 120 bytes of `BidReceipt` and stamp `MAGIC_CLOSED` at offset 0. -/
@[inline] def claimCloseWrites : LeanSVM.Writes :=
  LeanSVM.Svm.DeclExt.zeroFillWrites 8 14
    (LeanSVM.Writes.nil.put BidOff.magic MAGIC_CLOSED.toUInt64)

/-- Add `bidAmt` to `epoch.claimedBids`, checking `<= totBids`. -/
@[inline] def claimBidsQ (bidAmt totBids : UInt64) : Query ClaimSlot 0 UInt64 := do
  let cur ← Query.word .epoch EpochOff.claimedBids
  let newClaimedBids ← Query.add cur bidAmt
  Query.check (newClaimedBids <= totBids) Err.arithmeticOverflow
  return newClaimedBids

/-- Increment `epoch.claimedQuote` by `payout`, checking `<= quotePaid`. -/
@[inline] def claimQuoteStage (payout : UInt64) :
    VerifiedPostStage ClaimSlot 0 Unit UInt64 UInt64 :=
  VerifiedPostStageN.mk1 (prefixStage := fun _ => Pure.pure ()) (target := .epoch)
    (read := fun _ => do
      let cur ← Query.word .epoch EpochOff.claimedQuote
      let newClaimed ← Query.add cur payout
      let quotePaid ← Query.word .epoch EpochOff.quotePaid
      Query.check (newClaimed <= quotePaid) Err.arithmeticOverflow
      return newClaimed)
    (compute := fun _ v _ => Pure.pure v)
    (fields := fun _ _ _ newClaimed => LeanSVM.Writes.nil.put EpochOff.claimedQuote newClaimed)

/-- Decrement `cfg.pendingClaims` by `payout`. -/
@[inline] def claimPendStage (payout : UInt64) :
    VerifiedPostStage ClaimSlot 0 Unit UInt64 UInt64 :=
  VerifiedPostStageN.mk1 (prefixStage := fun _ => Pure.pure ()) (target := .cfg)
    (read := fun _ => do
      let pend ← Query.word .cfg RewOff.pendingClaims
      Query.sub pend payout)
    (compute := fun _ v _ => Pure.pure v)
    (fields := fun _ _ _ newPend => LeanSVM.Writes.nil.put RewOff.pendingClaims newPend)

/-- Compute final-receipt rounding dust: `(quotePaid, quotePaid - claimedQuote)`. -/
@[inline] def claimDustQ : Query ClaimSlot 0 (UInt64 × UInt64) := do
  let curClaimedQ ← Query.word .epoch EpochOff.claimedQuote
  let quotePaid ← Query.word .epoch EpochOff.quotePaid
  let dust ← Query.sub quotePaid curClaimedQ
  return (quotePaid, dust)

/-- Sweep final-receipt rounding `dust` from `cfg.pendingClaims` into `cfg.rolloverQuote`
    and set `epoch.claimedQuote := quotePaid`. -/
@[inline] def claimDustCommit (quotePaid dust : UInt64) :
    VerifiedPostStageN 2 ClaimSlot 0 Unit (UInt64 × UInt64) (UInt64 × UInt64) :=
  VerifiedPostStageN.mk2 (prefixStage := fun _ => Pure.pure ()) (t₁ := .cfg) (t₂ := .epoch)
    (read := fun _ => do
      let pend ← Query.word .cfg RewOff.pendingClaims
      let newPend ← Query.sub pend dust
      let roll ← Query.word .cfg RewOff.rolloverQuote
      let newRoll ← Query.add roll dust
      return (newPend, newRoll))
    (compute := fun _ v _ => Pure.pure v)
    (f₁ := fun _ _ _ v =>
      LeanSVM.Writes.nil.put RewOff.rolloverQuote v.2 |>.put RewOff.pendingClaims v.1)
    (f₂ := fun _ _ _ _ => LeanSVM.Writes.nil.put EpochOff.claimedQuote quotePaid)

/-- Read `(quoteDecimals, pdaBump)` from `cfg` for the quote payout CPI. -/
@[inline] def claimCpiMetaQ : Query ClaimSlot 0 (UInt8 × UInt8) := do
  let qDec ← Query.byte .cfg RewOff.quoteDecimals
  let bump ← Query.byte .cfg RewOff.pdaBump
  return (qDec, bump)

/-- Values fixed by `ClaimQuote` before the final event log. -/
structure ClaimDone where
  epId   : UInt64
  bidAmt : UInt64
  payout : UInt64

/-- Op 4 final stage. `prefixStage` performs the guards, close, ledger updates, dust sweep and
    quote transfer CPI. The stage then reads `epoch.claimedQuote` and logs the claim event. -/
@[inline] def claimCommit (prefixStage : Query.Cursor ClaimSlot → SolanaM ClaimDone) :
    VerifiedPostStage ClaimSlot 0 ClaimDone UInt64 UInt64 :=
  VerifiedPostStageN.mk1 (prefixStage := prefixStage) (target := .epoch)
    (read := fun _ => Query.word .epoch EpochOff.claimedQuote)
    (compute := fun _ claimedQ _ => Pure.pure claimedQ)
    (fields := fun _ _ _ _ => LeanSVM.Writes.nil)
    (event := fun d _ _ claimedQ => DeclEvent.of EVT_CLAIM_QUOTE d.epId d.bidAmt d.payout claimedQ)

end Percolator.RewardModule.Dsl
