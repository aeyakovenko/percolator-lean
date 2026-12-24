import Percolator.EwmaOracle
import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Audit.EwmaCrankProgram
import Percolator.Oracles.Audit.EwmaSettle
import Percolator.Oracles.Audit.EwmaLatch
import Percolator.Oracles.Audit.EwmaInit

/-!
# Percolator.Oracles.Audit.EwmaOracle

User-facing audit promises over the compiled `Percolator.EwmaOracle.dispatch` under
`AgaveTxBounds`, with `*NV` witnesses of runs that happen:
- Op 0 (`Init`): `EwmaInit`.
- Op 1 (`Crank`, `[1, kind]`): `EwmaCrankProgram` (what one crank did) and `EwmaCrank` (the price).
- Op 2 (`TriggerSettle`, `[2, kind]`): `EwmaSettle`.
- A settle price is final: `EwmaLatch`.
- Unknown (`op ≥ 3`) or empty opcodes are refused before any call (here).

## Named Trust Assumptions
- **`ClockSysvar`:** Runtime Clock sysvar supplies `c.slot` and `unixTimestamp`.
- **`CoreOracleCpi`:** Op 1 invokes `UpdateOracle` via PDA `["ewma", cfg, bump]`.
-/
namespace Percolator.Oracles.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle

/-! ### Direct Execution Wrappers on REAL `Percolator.EwmaOracle.dispatch` -/

abbrev runEwma (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.EwmaOracle.dispatch ms sg ix

abbrev ewmaOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev ewmaDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.EwmaOracle.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH }

abbrev EwmaLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Decoded View & Canonical Builders -/

/-- Decoded Pyth Pull Oracle `PriceUpdateV2` record (`PythOff`, `≥ 133` bytes). -/
structure PythV2View where
  disc        : UInt64
  verLevel    : UInt8
  feedId      : Pubkey
  rawPrice    : UInt64
  rawConf     : UInt64
  rawExpo     : UInt32
  publishTime : UInt64
  postedSlot  : UInt64
  deriving DecidableEq, Repr

def readPythV2 (b : ByteArray) : PythV2View where
  disc        := byteArrayReadU64 b 0
  verLevel    := byteArrayRead b PythOff.verLevel.toNat
  feedId      := byteArrayReadPubkey b PythOff.feedId.toNat
  rawPrice    := byteArrayReadU64 b PythOff.price.toNat
  rawConf     := byteArrayReadU64 b PythOff.conf.toNat
  rawExpo     := byteArrayReadU32 b PythOff.expo.toNat
  publishTime := byteArrayReadU64 b PythOff.publishTime.toNat
  postedSlot  := byteArrayReadU64 b PythOff.postedSlot.toNat

/-- Pure Pyth V2 freshness check: non-negative timestamps, `publishTime` within `maxAge`
    behind or `≤ 30s` ahead of `curTs`, and `postedSlot ≤ curSlot`. -/
def pythFreshOk (p : PythV2View) (curSlot curTs maxAge : UInt64) : Prop :=
  (p.publishTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
  ((p.publishTime ≤ curTs ∧ curTs - p.publishTime ≤ maxAge) ∨
   (curTs < p.publishTime ∧ p.publishTime - curTs ≤ 30)) ∧
  p.postedSlot ≤ curSlot

/-- Decoded core fields of an `EwmaOracleCfg` account (`EwoOff`, 376 bytes, all 29 fields). -/
structure EwmaView where
  magic            : UInt32
  state            : UInt8
  pdaBump          : UInt8
  feedKind         : UInt8
  settleFeedKind   : UInt8
  flags            : UInt8
  mode             : UInt8
  ahBandBps        : UInt16
  percProg         : Pubkey
  market           : Pubkey
  liveFeed         : Pubkey
  liveFeedOwner    : Pubkey
  liveFeedId       : Pubkey
  settleFeed       : Pubkey
  settleFeedOwner  : Pubkey
  settleFeedId     : Pubkey
  maxFeedAge       : UInt64
  maxConfBps       : UInt64
  markHorizonSlots : UInt64
  expirySlot       : UInt64
  minSettlePrice   : UInt64
  maxSettlePrice   : UInt64
  settleMaxAge     : UInt64
  settleMaxConfBps : UInt64
  ewmaPrice        : UInt64
  settledPrice     : UInt64
  lastCrankSlot    : UInt64
  decaySlots       : UInt64
  lastLivePrice    : UInt64
  deriving DecidableEq, Repr

/-- Little-endian `UInt16` read from a `ByteArray`. -/
def byteArrayReadU16 (data : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead data off).toUInt16 ||| ((byteArrayRead data (off + 1)).toUInt16 <<< 8)

def readEwma (data : ByteArray) : EwmaView :=
  { magic            := byteArrayReadU32 data EwoOff.magic.toNat
  , state            := byteArrayRead data EwoOff.state.toNat
  , pdaBump          := byteArrayRead data EwoOff.pdaBump.toNat
  , feedKind         := byteArrayRead data EwoOff.feedKind.toNat
  , settleFeedKind   := byteArrayRead data EwoOff.settleFeedKind.toNat
  , flags            := byteArrayRead data EwoOff.flags.toNat
  , mode             := byteArrayRead data EwoOff.mode.toNat
  , ahBandBps        := byteArrayReadU16 data EwoOff.ahBandBps.toNat
  , percProg         := byteArrayReadPubkey data EwoOff.percProg.toNat
  , market           := byteArrayReadPubkey data EwoOff.market.toNat
  , liveFeed         := byteArrayReadPubkey data EwoOff.liveFeed.toNat
  , liveFeedOwner    := byteArrayReadPubkey data EwoOff.liveFeedOwner.toNat
  , liveFeedId       := byteArrayReadPubkey data EwoOff.liveFeedId.toNat
  , settleFeed       := byteArrayReadPubkey data EwoOff.settleFeed.toNat
  , settleFeedOwner  := byteArrayReadPubkey data EwoOff.settleFeedOwner.toNat
  , settleFeedId     := byteArrayReadPubkey data EwoOff.settleFeedId.toNat
  , maxFeedAge       := byteArrayReadU64 data EwoOff.maxFeedAge.toNat
  , maxConfBps       := byteArrayReadU64 data EwoOff.maxConfBps.toNat
  , markHorizonSlots := byteArrayReadU64 data EwoOff.markHorizonSlots.toNat
  , expirySlot       := byteArrayReadU64 data EwoOff.expirySlot.toNat
  , minSettlePrice   := byteArrayReadU64 data EwoOff.minSettlePrice.toNat
  , maxSettlePrice   := byteArrayReadU64 data EwoOff.maxSettlePrice.toNat
  , settleMaxAge     := byteArrayReadU64 data EwoOff.settleMaxAge.toNat
  , settleMaxConfBps := byteArrayReadU64 data EwoOff.settleMaxConfBps.toNat
  , ewmaPrice        := byteArrayReadU64 data EwoOff.ewmaPrice.toNat
  , settledPrice     := byteArrayReadU64 data EwoOff.settledPrice.toNat
  , lastCrankSlot    := byteArrayReadU64 data EwoOff.lastCrankSlot.toNat
  , decaySlots       := byteArrayReadU64 data EwoOff.decaySlots.toNat
  , lastLivePrice    := byteArrayReadU64 data EwoOff.lastLivePrice.toNat }

/-- All 24 birth-immutable `EwmaOracleCfg` fields match between two views. -/
def EwmaImmutableEq (v1 v0 : EwmaView) : Prop :=
  v1.magic = v0.magic ∧ v1.pdaBump = v0.pdaBump ∧ v1.feedKind = v0.feedKind ∧
  v1.settleFeedKind = v0.settleFeedKind ∧ v1.flags = v0.flags ∧ v1.mode = v0.mode ∧
  v1.ahBandBps = v0.ahBandBps ∧ v1.percProg = v0.percProg ∧ v1.market = v0.market ∧
  v1.liveFeed = v0.liveFeed ∧ v1.liveFeedOwner = v0.liveFeedOwner ∧
  v1.liveFeedId = v0.liveFeedId ∧
  v1.settleFeed = v0.settleFeed ∧ v1.settleFeedOwner = v0.settleFeedOwner ∧
  v1.settleFeedId = v0.settleFeedId ∧
  v1.maxFeedAge = v0.maxFeedAge ∧ v1.maxConfBps = v0.maxConfBps ∧
  v1.markHorizonSlots = v0.markHorizonSlots ∧ v1.expirySlot = v0.expirySlot ∧
  v1.minSettlePrice = v0.minSettlePrice ∧ v1.maxSettlePrice = v0.maxSettlePrice ∧
  v1.settleMaxAge = v0.settleMaxAge ∧ v1.settleMaxConfBps = v0.settleMaxConfBps ∧
  v1.decaySlots = v0.decaySlots

abbrev crankEwmaMetas (cfg mkt liveFeed ewoPda percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, true⟩, ⟨liveFeed, false⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩ ]

abbrev triggerSettleMetas (cfg mkt settleFeed percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, false⟩, ⟨settleFeed, false⟩, ⟨percProg, false⟩ ]

/-! ### Universal Security Promises over `EwmaOracle.dispatch` -/

/-- **Promise 7 (`EwmaUnknownOpRejects`):** Empty instruction data or any opcode `≥ 3`
    fails pre-CPI with zero account state change. -/
def EwmaUnknownOpRejects : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler),
    AgaveTxBounds c ms sg ix →
    (ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0) →
    (∃ e t, ewmaDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-! ### 1-to-1 Concrete Non-Vacuity Witnesses (`*NV`) -/

def EwmaCrankGuardAndBoundsNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1, 0]⟩
    AgaveTxBounds c ms [] ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_LIVE ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post

def EwmaCrankRejectsTerminatedOrSpoofedNV : Prop :=
  ∃ (cTerm cLive : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (e : UInt64) (t post : SvmState),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1, 0]⟩
    AgaveTxBounds cTerm ms [] ix ∧ AgaveTxBounds cLive ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readEwma (cTerm.acctOrEmpty cfg).data).state = STATE_TERMINATED ∧
    (readEwma (cLive.acctOrEmpty cfg).data).state = STATE_LIVE ∧
    ewmaDispatchWith cTerm pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    ewmaOk cTerm pid ms [] ix = false ∧ (runEwma cTerm pid ms [] ix).accts = cTerm.accts ∧
    ewmaDispatchWith cLive pid ms [] ix cpiH = .ok () post

def EwmaTriggerSettleMonotonicAndFrameNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt settleFeed percProg : Pubkey) (a' : ChainAcct),
    let ms := triggerSettleMetas cfg mkt settleFeed percProg
    let ix : ByteArray := ⟨#[2, 0]⟩
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    (readEwma (c.acctOrEmpty cfg).data).mode = MODE_TERMINAL ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_LIVE ∧
    ewmaOk c pid ms [] ix = true ∧ (runEwma c pid ms [] ix).accts cfg = some a' ∧
    EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg).data) ∧
    (readEwma a'.data).state = STATE_SETTLING

def EwmaTriggerSettleRejectsAfterHoursOrPrematureNV : Prop :=
  ∃ (cAh cTerm : Chain) (pid cfg mkt settleFeed percProg : Pubkey),
    let ms := triggerSettleMetas cfg mkt settleFeed percProg
    let ix : ByteArray := ⟨#[2, 0]⟩
    AgaveTxBounds cAh ms [] ix ∧ AgaveTxBounds cTerm ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    (readEwma (cAh.acctOrEmpty cfg).data).mode = MODE_AFTER_HOURS ∧
    (readEwma (cTerm.acctOrEmpty cfg).data).mode = MODE_TERMINAL ∧
    ewmaOk cAh pid ms [] ix = false ∧ (runEwma cAh pid ms [] ix).accts = cAh.accts ∧
    ewmaOk cTerm pid ms [] ix = true

def EwmaCrankPythLoadedNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1, 1]⟩
    let e0 := readEwma (c.acctOrEmpty cfg).data
    let mData := (c.acctOrEmpty mkt).data
    let p0 := readPythV2 (c.acctOrEmpty liveFeed).data
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    e0.state = STATE_LIVE ∧ e0.feedKind = FEED_PYTH_V2 ∧
    (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 ∧
    p0.feedId = e0.liveFeedId ∧
    p0.rawExpo = (0 - 8 : UInt32) ∧
    byteArrayReadU64 mData Percolator.Rec.Market.oiLongOff.toNat ≠ 0 ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData Percolator.Rec.Market.markPriceOff.toNat

def EwmaCrankSettlingNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation) (a' : ChainAcct),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1, 4]⟩
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_SETTLING ∧
    byteArrayReadU64 (c.acctOrEmpty mkt).data Percolator.Rec.Market.oiLongOff.toNat ≠ 0 ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    (commitTx c ms [] post).accts cfg = some a' ∧
    EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg).data) ∧
    (readEwma a'.data).settledPrice = (readEwma (c.acctOrEmpty cfg).data).settledPrice ∧
    (readEwma a'.data).state = STATE_SETTLING

def EwmaCrankAfterHoursNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1, 1]⟩
    let e0 := readEwma (c.acctOrEmpty cfg).data
    let mData := (c.acctOrEmpty mkt).data
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    e0.mode = MODE_AFTER_HOURS ∧ e0.state = STATE_LIVE ∧ e0.feedKind = FEED_PYTH_V2 ∧
    ¬ pythFreshOk (readPythV2 (c.acctOrEmpty liveFeed).data) c.slot c.unixTimestamp e0.maxFeedAge ∧
    byteArrayReadU64 mData Percolator.Rec.Market.oiLongOff.toNat ≠ 0 ∧
    byteArrayReadU64 mData Percolator.Rec.Market.premiumEwmaOff.toNat ≠ PREM_ZERO ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData Percolator.Rec.Market.markPriceOff.toNat

def EwmaTriggerSettlePythNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt settleFeed percProg : Pubkey) (a' : ChainAcct),
    let ms := triggerSettleMetas cfg mkt settleFeed percProg
    let ix : ByteArray := ⟨#[2, 1]⟩
    let e0 := readEwma (c.acctOrEmpty cfg).data
    let p0 := readPythV2 (c.acctOrEmpty settleFeed).data
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    e0.mode = MODE_TERMINAL ∧ e0.state = STATE_LIVE ∧ e0.settleFeedKind = FEED_PYTH_V2 ∧
    (e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 ∧ p0.rawExpo = (0 - 8 : UInt32) ∧
    ewmaOk c pid ms [] ix = true ∧
    (runEwma c pid ms [] ix).accts cfg = some a' ∧
    EwmaImmutableEq (readEwma a'.data) e0 ∧
    (readEwma a'.data).state = STATE_SETTLING

def EwmaUnknownOpRejectsNV : Prop :=
  ∃ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (ixBad ixGood : ByteArray)
    (cpiH : VerifyCpiHandler) (e : UInt64) (t post : SvmState),
    AgaveTxBounds c ms [] ixBad ∧
    AgaveTxBounds c ms [] ixGood ∧
    3 ≤ byteArrayRead ixBad 0 ∧
    0 < ixGood.size ∧
    ewmaDispatchWith c pid ms [] ixBad cpiH = .err e t ∧
    t.cpiTrace = [] ∧
    ewmaOk c pid ms [] ixBad = false ∧
    (runEwma c pid ms [] ixBad).accts = c.accts ∧
    ewmaDispatchWith c pid ms [] ixGood cpiH = .ok () post

/-! ### Master `EwmaOracle` Audit Promise Bundle -/

@[irreducible] def EwmaOraclePromises : Prop :=
  EwmaInit.InitPromises ∧
  EwmaCrankProgram.CrankProgram ∧
  EwmaCrank.CrankPromises ∧
  EwmaSettle.SettlePromises ∧
  EwmaLatch.SettlePriceIsFinal ∧ EwmaLatch.SettingsFixed ∧
  EwmaUnknownOpRejects ∧
  EwmaCrankGuardAndBoundsNV ∧
  EwmaCrankRejectsTerminatedOrSpoofedNV ∧
  EwmaCrankPythLoadedNV ∧
  EwmaCrankSettlingNV ∧
  EwmaCrankAfterHoursNV ∧
  EwmaTriggerSettleMonotonicAndFrameNV ∧
  EwmaTriggerSettlePythNV ∧
  EwmaTriggerSettleRejectsAfterHoursOrPrematureNV ∧
  EwmaUnknownOpRejectsNV

end Percolator.Oracles.Audit
