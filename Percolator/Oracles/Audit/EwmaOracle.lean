import Percolator.EwmaOracle
import Percolator.Oracles.Audit.OracleAdapter
import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Audit.EwmaCrankProgram
import Percolator.Oracles.Audit.EwmaSettle
import Percolator.Oracles.Audit.EwmaLatch

/-!
# Percolator.Oracles.Audit.EwmaOracle

User-facing audit promises over the compiled `Percolator.EwmaOracle.dispatch` under
`AgaveTxBounds`, with `*NV` witnesses of runs that happen:
- Op 0 (`InitEwmaOracle`): signer auth, SHA-256 PDA, active market, `evBudgetOkU64`, frame (here).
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

abbrev initEwmaMetas (cfg ewoPda percProg mkt liveFeed : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩, ⟨mkt, false⟩, ⟨liveFeed, false⟩ ]

abbrev crankEwmaMetas (cfg mkt liveFeed ewoPda percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, true⟩, ⟨liveFeed, false⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩ ]

abbrev triggerSettleMetas (cfg mkt settleFeed percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, false⟩, ⟨settleFeed, false⟩, ⟨percProg, false⟩ ]

/-! ### Universal Security Promises over `EwmaOracle.dispatch` -/

/-- **Promise 1 (`EwmaInitAuthAndBudget`):** Op 0 enforces signer, SHA-256 PDA, active market,
    staleness/band/mode/horizon caps, `evBudgetOkU64`, commits all 29 `EwoOff` fields, and frame. -/
def EwmaInitAuthAndBudget : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    AgaveTxBounds c ms sg ix → EwmaLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 → ewmaOk c pid ms sg ix = true →
    ∃ cfg ewoPda percProg mkt liveFeed rest a',
      ms = cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest ∧ 72 ≤ ix.size ∧
      cfg.key ∈ sg ∧ metaIsWritable ms cfg.key = true ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      (readEwma (c.acctOrEmpty cfg.key).data).magic = 0 ∧
      (c.acctOrEmpty percProg.key).executable = true ∧ percProg.key ≠ pid ∧ ewoPda.key ∉ sg ∧
      Sha256.hash ([0x65, 0x77, 0x6D, 0x61] ++ pubkeyToBytes cfg.key ++ [byteArrayRead ix 1] ++
        pubkeyToBytes pid ++ pdaMarkerBytes) = pubkeyToBytes ewoPda.key ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat = ewoPda.key ∧
      (byteArrayRead ix 2 = MODE_AFTER_HOURS ∨ byteArrayRead ix 2 = MODE_TERMINAL) ∧
      byteArrayRead ix 3 ≤ FEED_SWITCHBOARD ∧
      (byteArrayReadU16 ix 5).toUInt64 ≤ BPS_DEN ∧
      1 ≤ byteArrayReadU64 ix 8 ∧ byteArrayReadU64 ix 8 ≤ 9000 ∧
      byteArrayReadU64 ix 56 ≤ 9000 ∧
      1 ≤ byteArrayReadU64 ix 24 ∧ byteArrayReadU64 ix 24 ≤ MAX_MARK_HORIZON_SLOTS ∧
      let mData := (c.acctOrEmpty mkt.key).data
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let tradeFeeBps := byteArrayReadU64 mData MktOff.tradeFeeBps.toNat
      let fCfg := byteArrayReadU64 mData MktOff.fundingCfg.toNat
      let maxFundBps := (fCfg >>> 32) &&& 0xFFFF
      let decaySlots := (fCfg >>> 48) &&& 0xFFFF
      evBudgetOkU64 rawMaxMove maxFundBps decaySlots tradeFeeBps (byteArrayReadU64 ix 24) = true ∧
      (runEwma c pid ms sg ix).accts cfg.key = some a' ∧
      let e' := readEwma a'.data
      let sfKey := match rest with | sf :: _ => sf.key | [] => liveFeed.key
      let pinLive : Bool := decide (104 ≤ ix.size) && (byteArrayReadPubkey ix 72 != Pubkey.zero)
      let pinSettle : Bool := decide (136 ≤ ix.size) && (byteArrayReadPubkey ix 104 != Pubkey.zero)
      e'.magic = MAGIC_EWMA_ORACLE ∧ e'.state = STATE_LIVE ∧
      e'.pdaBump = byteArrayRead ix 1 ∧ e'.mode = byteArrayRead ix 2 ∧
      e'.feedKind = byteArrayRead ix 3 ∧ e'.settleFeedKind = byteArrayRead ix 4 ∧
      e'.flags = ((if pinLive then FLAG_PIN_LIVE_FID else 0) |||
        (if pinSettle then FLAG_PIN_SETTLE_FID else 0)) ∧
      e'.ahBandBps = byteArrayReadU16 ix 5 ∧
      e'.percProg = percProg.key ∧ e'.market = mkt.key ∧
      e'.liveFeed = liveFeed.key ∧ e'.liveFeedOwner = (c.acctOrEmpty liveFeed.key).owner ∧
      e'.liveFeedId = (if pinLive then byteArrayReadPubkey ix 72 else Pubkey.zero) ∧
      e'.settleFeed = sfKey ∧ e'.settleFeedOwner = (c.acctOrEmpty sfKey).owner ∧
      e'.settleFeedId = (if pinSettle then byteArrayReadPubkey ix 104 else Pubkey.zero) ∧
      e'.maxFeedAge = byteArrayReadU64 ix 8 ∧ e'.maxConfBps = byteArrayReadU64 ix 16 ∧
      e'.markHorizonSlots = byteArrayReadU64 ix 24 ∧ e'.expirySlot = byteArrayReadU64 ix 32 ∧
      e'.minSettlePrice = byteArrayReadU64 ix 40 ∧ e'.maxSettlePrice = byteArrayReadU64 ix 48 ∧
      e'.settleMaxAge = byteArrayReadU64 ix 56 ∧ e'.settleMaxConfBps = byteArrayReadU64 ix 64 ∧
      e'.settledPrice = 0 ∧
      e'.ewmaPrice = byteArrayReadU64 mData MktOff.markPrice.toNat ∧
      e'.lastLivePrice = byteArrayReadU64 mData MktOff.markPrice.toNat ∧
      e'.lastCrankSlot = c.slot ∧ e'.decaySlots = decaySlots ∧
      (∀ k, k ≠ cfg.key → (runEwma c pid ms sg ix).accts k = c.accts k)

/-- **Promise 2 (`EwmaInitRejectsBadAuthOrBudget`):** Op 0 unconditionally rejects with zero
    state mutation whenever `cfg` is unsigned, already initialized, `maxFeedAge > 9000`,
    `mode ≥ 2`, or the EV<=0 fee-budget check `evBudgetOkU64` fails. -/
def EwmaInitRejectsBadAuthOrBudget : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (cfg ewoPda percProg mkt liveFeed : TxAccMeta)
    (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    let ms := cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest
    AgaveTxBounds c ms sg ix →
    72 ≤ ix.size →
    byteArrayRead ix 0 = 0 →
    (cfg.key ∉ sg ∨
     (readEwma (c.acctOrEmpty cfg.key).data).magic ≠ 0 ∨
     9000 < byteArrayReadU64 ix 8 ∨
     (byteArrayRead ix 2 ≠ MODE_AFTER_HOURS ∧ byteArrayRead ix 2 ≠ MODE_TERMINAL) ∨
     let mData := (c.acctOrEmpty mkt.key).data
     let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
     let tradeFeeBps := byteArrayReadU64 mData MktOff.tradeFeeBps.toNat
     let fCfg := byteArrayReadU64 mData MktOff.fundingCfg.toNat
     evBudgetOkU64 rawMaxMove ((fCfg >>> 32) &&& 0xFFFF) ((fCfg >>> 48) &&& 0xFFFF)
       tradeFeeBps (byteArrayReadU64 ix 24) = false) →
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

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

def EwmaInitAuthAndBudgetNV : Prop :=
  ∃ (c : Chain) (pid cfg ewoPda percProg mkt liveFeed : Pubkey) (ix : ByteArray) (a' : ChainAcct),
    let ms := initEwmaMetas cfg ewoPda percProg mkt liveFeed
    AgaveTxBounds c ms [cfg] ix ∧ EwmaLive c ms ∧ 136 ≤ ix.size ∧ byteArrayRead ix 0 = 0 ∧
    (readEwma (c.acctOrEmpty cfg).data).magic = 0 ∧ ewmaOk c pid ms [cfg] ix = true ∧
    (runEwma c pid ms [cfg] ix).accts cfg = some a' ∧
    (readEwma a'.data).magic = MAGIC_EWMA_ORACLE ∧
    (readEwma a'.data).state = STATE_LIVE ∧ (readEwma a'.data).market = mkt ∧
    (readEwma a'.data).flags = (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) ∧
    (readEwma a'.data).liveFeedId ≠ Pubkey.zero ∧
    (readEwma a'.data).settleFeedId ≠ Pubkey.zero

def EwmaInitRejectsBadAuthOrBudgetNV : Prop :=
  ∃ (c : Chain) (pid cfg ewoPda percProg mkt liveFeed : Pubkey) (ix : ByteArray),
    let ms := initEwmaMetas cfg ewoPda percProg mkt liveFeed
    AgaveTxBounds c ms [] ix ∧ AgaveTxBounds c ms [cfg] ix ∧
    72 ≤ ix.size ∧ byteArrayRead ix 0 = 0 ∧
    ewmaOk c pid ms [] ix = false ∧ (runEwma c pid ms [] ix).accts = c.accts ∧
    ewmaOk c pid ms [cfg] ix = true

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
    byteArrayReadU64 mData MktOff.oiLong.toNat ≠ 0 ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData MktOff.markPrice.toNat

def EwmaCrankSettlingNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation) (a' : ChainAcct),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1, 4]⟩
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_SETTLING ∧
    byteArrayReadU64 (c.acctOrEmpty mkt).data MktOff.oiLong.toNat ≠ 0 ∧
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
    byteArrayReadU64 mData MktOff.oiLong.toNat ≠ 0 ∧
    byteArrayReadU64 mData MktOff.premiumEwma.toNat ≠ PREM_ZERO ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData MktOff.markPrice.toNat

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
  EwmaInitAuthAndBudget ∧
  EwmaInitRejectsBadAuthOrBudget ∧
  EwmaCrankProgram.CrankProgram ∧
  EwmaCrank.CrankPromises ∧
  EwmaSettle.SettlePromises ∧
  EwmaLatch.SettlePriceIsFinal ∧
  EwmaUnknownOpRejects ∧
  EwmaInitAuthAndBudgetNV ∧
  EwmaInitRejectsBadAuthOrBudgetNV ∧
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
