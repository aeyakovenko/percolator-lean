import Percolator.OracleAdapter
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Oracles.Audit.OracleAdapter

User-facing audit promises stated directly over REAL compiled
`Percolator.OracleAdapter.dispatch` under `AgaveTxBounds`, paired 1-to-1 with
concrete outer-existential non-vacuity witnesses (`*NV`):
- Op 0 (`handleInitAdapter`): signer auth, market/feed/program pinning, staleness
  and bps caps, and exact state-frame preservation on all non-adapter accounts.
- Op 1 (`handleCrank`): program/market/feed/owner/Pyth-feedId pinning, Custom feed
  freshness, confidence and price bounds, EWMA convexity/no-overflow and crank-step
  clamp guarantees, plus pre-CPI rejection on spoofed/stale/wide-conf feeds.
- Dispatch surface: unknown or empty instruction opcodes reject unconditionally.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies `c.slot` and `unixTimestamp`.
- **`CoreOracleCpi`:** Op 1 (`handleCrank`) invokes `percolator::UpdateOracle` via PDA
  `["orac", adp, bump]` after all adapter-side checks pass. Op 1 promises quantify over
  an arbitrary `cpiH : VerifyCpiHandler`, so all adapter guards and pre-CPI rejections
  hold regardless of callee behavior.
-/
namespace Percolator.Oracles.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter

/-! ### Direct Execution Wrappers on REAL `Percolator.OracleAdapter.dispatch` -/

abbrev runAdapter (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.OracleAdapter.dispatch ms sg ix

abbrev adapterOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.OracleAdapter.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev adapterDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.OracleAdapter.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH }

abbrev AdapterLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Decoded Views & Canonical Builders -/

/-- Decoded core fields of an `OracleAdapter` account (`AdpOff`, 312 or 328 bytes). -/
structure AdapterView where
  magic             : UInt32
  pdaBump           : UInt8
  feedType          : UInt8
  quoteFeedType     : UInt8
  flags             : UInt8
  percProg          : Pubkey
  market            : Pubkey
  feedAccount       : Pubkey
  maxFeedAge        : UInt64
  maxConfBps        : UInt64
  fundingBpsPerStep : UInt64
  feedOwner         : Pubkey
  feedId            : Pubkey
  ewmaAlphaBps      : UInt64
  ewmaPrice         : UInt64
  ewmaMaxDevBps     : UInt64
  lastValidBaseSlot : UInt64
  lastBaseId        : UInt64
  deriving DecidableEq, Repr

def readAdapter (b : ByteArray) : AdapterView where
  magic             := byteArrayReadU32 b AdpOff.magic.toNat
  pdaBump           := byteArrayRead b AdpOff.pdaBump.toNat
  feedType          := byteArrayRead b AdpOff.feedType.toNat
  quoteFeedType     := byteArrayRead b AdpOff.quoteFeedType.toNat
  flags             := byteArrayRead b AdpOff.flags.toNat
  percProg          := byteArrayReadPubkey b AdpOff.percProg.toNat
  market            := byteArrayReadPubkey b AdpOff.market.toNat
  feedAccount       := byteArrayReadPubkey b AdpOff.feedAccount.toNat
  maxFeedAge        := byteArrayReadU64 b AdpOff.maxFeedAge.toNat
  maxConfBps        := byteArrayReadU64 b AdpOff.maxConfBps.toNat
  fundingBpsPerStep := byteArrayReadU64 b AdpOff.fundingBpsPerStep.toNat
  feedOwner         := byteArrayReadPubkey b AdpOff.feedOwner.toNat
  feedId            := byteArrayReadPubkey b AdpOff.feedId.toNat
  ewmaAlphaBps      := byteArrayReadU64 b AdpOff.ewmaAlphaBps.toNat
  ewmaPrice         := byteArrayReadU64 b AdpOff.ewmaPrice.toNat
  ewmaMaxDevBps     := byteArrayReadU64 b AdpOff.ewmaMaxDevBps.toNat
  lastValidBaseSlot := byteArrayReadU64 b AdpOff.lastValidBaseSlot.toNat
  lastBaseId        := byteArrayReadU64 b AdpOff.lastBaseId.toNat

/-- Decoded `FEED` custom oracle record (`FeedOff`, 32 bytes). -/
structure CustomFeedView where
  magic       : UInt32
  price       : UInt64
  conf        : UInt64
  publishSlot : UInt64
  deriving DecidableEq, Repr

def readCustomFeed (b : ByteArray) : CustomFeedView where
  magic       := byteArrayReadU32 b FeedOff.magic.toNat
  price       := byteArrayReadU64 b FeedOff.price.toNat
  conf        := byteArrayReadU64 b FeedOff.conf.toNat
  publishSlot := byteArrayReadU64 b FeedOff.publishSlot.toNat

def initAdapterMetas (adp admin percProg mkt feed : Pubkey) : List TxAccMeta :=
  [⟨adp, true⟩, ⟨admin, false⟩, ⟨percProg, false⟩, ⟨mkt, false⟩, ⟨feed, false⟩]

def initAdapterIx (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep : UInt64) : ByteArray :=
  ⟨⟨[0, pdaBump, feedType, qFeedType] ++
    LeanSVM.Svm.Decl.u64ToLeBytes maxFeedAge ++
    LeanSVM.Svm.Decl.u64ToLeBytes maxConfBps ++
    LeanSVM.Svm.Decl.u64ToLeBytes fundBpsStep⟩⟩

def crankAdapterMetas (adp mkt feed oracPda percProg : Pubkey) : List TxAccMeta :=
  [⟨adp, true⟩, ⟨mkt, true⟩, ⟨feed, false⟩, ⟨oracPda, false⟩, ⟨percProg, false⟩]

def crankAdapterIx : ByteArray := ⟨#[1]⟩

/-! ### Universal Security Promises over `AgaveTxBounds` -/

/-- Promise 1 (Op 0 `InitAdapter` Auth, Pinning & Frame):
    Any passing Op 0 under `AgaveTxBounds` enforces adapter signature (anti-frontrun, zero
    persistent admin), writable program-owned fresh adapter, active/winddown market with
    nonzero `oracleAuth`, bounded `feedType`/`maxFeedAge`/`maxConfBps`/`fundingBpsPerStep`,
    nonzero PythV2 `feedId` when pinned, commits exact pinned fields, and leaves every
    other account bit-for-bit untouched. -/
def AdapterInitAuthAndPin : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → AdapterLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    adapterOk c pid ms sg ix = true →
    ∃ adp admin percProg mkt feed rest a',
      ms = adp :: admin :: percProg :: mkt :: feed :: rest ∧
      28 ≤ ix.size ∧
      adp.key ∈ sg ∧ metaIsWritable ms adp.key = true ∧
      (c.acctOrEmpty adp.key).owner = pid ∧
      validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true ∧
      (readAdapter (c.acctOrEmpty adp.key).data).magic = 0 ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat ≠ Pubkey.zero ∧
      let feedType    := byteArrayRead ix 2
      let maxFeedAge  := byteArrayReadU64 ix 4
      let maxConfBps  := byteArrayReadU64 ix 12
      let fundBpsStep := byteArrayReadU64 ix 20
      feedType ≤ FEED_SWITCHBOARD ∧
      1 ≤ maxFeedAge ∧ maxFeedAge ≤ MAX_ORACLE_STALENESS ∧
      maxConfBps ≤ BPS_DEN ∧ fundBpsStep ≤ BPS_DEN ∧
      (60 ≤ ix.size → feedType = FEED_PYTH_V2 → byteArrayReadPubkey ix 28 ≠ Pubkey.zero) ∧
      (runAdapter c pid ms sg ix).accts adp.key = some a' ∧
      let v' := readAdapter a'.data
      v'.magic = MAGIC_ADAPTER ∧
      v'.feedType = feedType ∧
      v'.percProg = percProg.key ∧
      v'.market = mkt.key ∧
      v'.feedAccount = feed.key ∧
      v'.feedOwner = (c.acctOrEmpty feed.key).owner ∧
      v'.maxFeedAge = maxFeedAge ∧
      v'.maxConfBps = maxConfBps ∧
      v'.fundingBpsPerStep = fundBpsStep ∧
      (∀ k, k ≠ adp.key → (runAdapter c pid ms sg ix).accts k = c.accts k)

/-- Promise 2 (Op 0 `InitAdapter` Rejection):
    Op 0 rejects with zero state change whenever the adapter is unsigned, already
    initialized, has an out-of-range `maxFeedAge` (`0` or `> MAX_ORACLE_STALENESS`),
    or specifies an invalid `feedType > FEED_SWITCHBOARD`. -/
def AdapterInitRejectsBadAuthOrParams : Prop :=
  ∀ c pid adp admin percProg mkt feed rest sg ix,
    let ms := adp :: admin :: percProg :: mkt :: feed :: rest
    AgaveTxBounds c ms sg ix →
    28 ≤ ix.size → byteArrayRead ix 0 = 0 →
    (adp.key ∉ sg ∨
     (readAdapter (c.acctOrEmpty adp.key).data).magic ≠ 0 ∨
     byteArrayReadU64 ix 4 = 0 ∨
     MAX_ORACLE_STALENESS < byteArrayReadU64 ix 4 ∨
     FEED_SWITCHBOARD < byteArrayRead ix 2) →
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts

/-- Promise 3 (Op 1 `Crank` Feed/Auth/Hybrid Guards & Actual CPI Clamp/EWMA Safety):
    For any `cpiH`, any passing Op 1 under `AgaveTxBounds` verified program-owned
    initialized adapter, pinned `percProg`/`market`/`feed`/`feedOwner` (and PythV2
    `feedId` when `FLAG_PIN_FID` is set), valid `MAGIC_MARKET` market owned by `percProg`,
    valid Custom feed freshness/price/confidence when non-hybrid, Hybrid After-Hours
    328B publication-monotonicity or `maxStaleness` carry-horizon enforcement when
    `FLAG_HYBRID_AH` is set, AND emits a single `UpdateOracle` CPI payload `(cpiNewP, cpiFundE6)`
    that directly satisfies the loaded-market step+funding clamp, empty-market zero-funding
    snap, and single-leg Custom EWMA convexity! -/
def AdapterCrankGuardAndClamp : Prop :=
  ∀ c pid ms sg ix cpiH post,
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    adapterDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ adp mkt feed oracPda percProg rest inv,
      ms = adp :: mkt :: feed :: oracPda :: percProg :: rest ∧
      let a0 := readAdapter (c.acctOrEmpty adp.key).data
      let mData := (c.acctOrEmpty mkt.key).data
      let f0 := readCustomFeed (c.acctOrEmpty feed.key).data
      (c.acctOrEmpty adp.key).owner = pid ∧
      validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true ∧
      a0.magic = MAGIC_ADAPTER ∧
      percProg.key = a0.percProg ∧
      mkt.key = a0.market ∧
      feed.key = a0.feedAccount ∧
      (c.acctOrEmpty feed.key).owner = a0.feedOwner ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      mData.size = MktOff.size.toNat ∧
      byteArrayReadU32 mData MktOff.magic.toNat = MAGIC_MARKET ∧
      (a0.feedType = FEED_PYTH_V2 → (a0.flags &&& FLAG_PIN_FID) ≠ 0 →
        byteArrayReadPubkey (c.acctOrEmpty feed.key).data PythOff.feedId.toNat = a0.feedId) ∧
      (a0.feedType = FEED_CUSTOM → (a0.flags &&& FLAG_HYBRID_AH) = 0 →
        FeedOff.size.toNat ≤ (c.acctOrEmpty feed.key).data.size ∧
        f0.magic = MAGIC_FEED ∧
        f0.publishSlot ≤ c.slot ∧
        (c.slot - f0.publishSlot) ≤ a0.maxFeedAge ∧
        0 < f0.price ∧ f0.price ≤ MAX_PRICE ∧
        f0.conf.toNat ≤ f0.price.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat) ∧
      ((a0.flags &&& FLAG_HYBRID_AH) ≠ 0 →
        (c.acctOrEmpty adp.key).data.size = AdpOff.hybridSize.toNat ∧
        (((a0.feedType = FEED_CUSTOM →
            FeedOff.size.toNat ≤ (c.acctOrEmpty feed.key).data.size ∧
            f0.magic = MAGIC_FEED ∧
            f0.publishSlot ≠ 0xffffffffffffffff ∧
            a0.lastBaseId < f0.publishSlot + 1 ∧
            f0.publishSlot ≤ c.slot ∧ (c.slot - f0.publishSlot) ≤ a0.maxFeedAge ∧
            0 < f0.price ∧ f0.price ≤ MAX_PRICE ∧
            f0.conf.toNat ≤ f0.price.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat) ∧
          (a0.feedType ≠ FEED_CUSTOM →
            ∃ pubId : UInt64, pubId ≠ 0xffffffffffffffff ∧ a0.lastBaseId < pubId + 1)) ∨
          (a0.lastBaseId ≠ 0 ∧ a0.lastValidBaseSlot ≤ c.slot ∧
           c.slot - a0.lastValidBaseSlot ≤ byteArrayReadU64 mData MktOff.maxStaleness.toNat ∧
           0 < a0.ewmaPrice))) ∧
      post.cpiTrace = [inv] ∧
      inv.dataLen = 18 ∧ inv.metasLen = 2 ∧
      post.readU8 inv.dataPtr = IxOp.updateOracle ∧
      let cpiNewP := post.readU64 (inv.dataPtr + 1)
      let cpiFundE6 := post.readU64 (inv.dataPtr + 10)
      let oldP := byteArrayReadU64 mData MktOff.markPrice.toNat
      let lastSlot := byteArrayReadU64 mData MktOff.lastOracleSlot.toNat
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let effMaxMove :=
        if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
      let isEmpty :=
        byteArrayReadU64 mData MktOff.oiLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.oiShort.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisShort.toNat == 0
      (isEmpty = true → cpiFundE6 = 0) ∧
      (isEmpty = false → 1 ≤ oldP →
        oldP.toNat + oldP.toNat * effMaxMove.toNat / BPS_DEN.toNat < 2 ^ 64 →
        let diff := if cpiNewP ≥ oldP then cpiNewP.toNat - oldP.toNat else oldP.toNat - cpiNewP.toNat
        diff + cpiFundE6.toNat ≤ oldP.toNat * effMaxMove.toNat / BPS_DEN.toNat) ∧
      (isEmpty = true → a0.feedType = FEED_CUSTOM →
        (a0.flags &&& FLAG_HYBRID_AH) = 0 → (a0.flags &&& FLAG_HAS_QUOTE) = 0 →
        0 < a0.ewmaAlphaBps → a0.ewmaMaxDevBps = 0 →
        0 < a0.ewmaPrice → a0.ewmaPrice ≤ MAX_PRICE →
        min a0.ewmaPrice.toNat f0.price.toNat ≤ cpiNewP.toNat ∧
        cpiNewP.toNat ≤ max a0.ewmaPrice.toNat f0.price.toNat)

/-- Promise 4 (Op 1 `Crank` Pre-CPI Rejection on Bad Auth/Feed/Stale/WideConf):
    For any `cpiH`, Op 1 rejects BEFORE any CPI (leaving state and chain untouched)
    whenever `percProg`, `market`, `feed`, or `feed.owner` mismatches the pinned adapter
    fields, OR a non-hybrid Custom feed is stale or exceeds `maxConfBps`. -/
def AdapterCrankRejectsStaleOrBadFeed : Prop :=
  ∀ c pid adp mkt feed oracPda percProg rest sg ix cpiH,
    let ms := adp :: mkt :: feed :: oracPda :: percProg :: rest
    let a0 := readAdapter (c.acctOrEmpty adp.key).data
    let f0 := readCustomFeed (c.acctOrEmpty feed.key).data
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    (percProg.key ≠ a0.percProg ∨
     mkt.key ≠ a0.market ∨
     feed.key ≠ a0.feedAccount ∨
     (c.acctOrEmpty feed.key).owner ≠ a0.feedOwner ∨
     (a0.feedType = FEED_CUSTOM ∧ (a0.flags &&& FLAG_HYBRID_AH) = 0 ∧
       (c.slot < f0.publishSlot ∨
        a0.maxFeedAge < c.slot - f0.publishSlot ∨
        f0.price.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat < f0.conf.toNat))) →
    (∃ e t, adapterDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts

/-- Promise 5 (Dispatch Surface):
    Empty instruction data or any opcode `≥ 2` unconditionally rejects for any `cpiH`
    with zero CPI calls and unchanged chain state. -/
def AdapterUnknownOpRejects : Prop :=
  ∀ c pid ms sg ix cpiH,
    AgaveTxBounds c ms sg ix →
    (ix.size = 0 ∨ 2 ≤ byteArrayRead ix 0) →
    (∃ e t, adapterDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts

/-! ### 1-to-1 Concrete Non-Vacuity Witnesses (`*NV`) -/

def AdapterInitAuthAndPinNV : Prop :=
  ∃ c pid adpKey adminKey percKey mktKey feedKey a',
    let ms := initAdapterMetas adpKey adminKey percKey mktKey feedKey
    let ix := initAdapterIx 252 FEED_CUSTOM 0 100 500 50
    AgaveTxBounds c ms [adpKey] ix ∧ AdapterLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    (readAdapter (c.acctOrEmpty adpKey).data).magic = 0 ∧
    adapterOk c pid ms [adpKey] ix = true ∧
    (runAdapter c pid ms [adpKey] ix).accts adpKey = some a' ∧
    (readAdapter a'.data).magic = MAGIC_ADAPTER ∧
    (readAdapter a'.data).market = mktKey ∧
    (readAdapter a'.data).feedAccount = feedKey

def AdapterInitRejectsBadAuthOrParamsNV : Prop :=
  ∃ c pid adpKey adminKey percKey mktKey feedKey,
    let ms := initAdapterMetas adpKey adminKey percKey mktKey feedKey
    let ix := initAdapterIx 252 FEED_CUSTOM 0 100 500 50
    AgaveTxBounds c ms [] ix ∧ AgaveTxBounds c ms [adpKey] ix ∧
    28 ≤ ix.size ∧ byteArrayRead ix 0 = 0 ∧
    adapterOk c pid ms [] ix = false ∧
    (runAdapter c pid ms [] ix).accts = c.accts ∧
    adapterOk c pid ms [adpKey] ix = true

def AdapterCrankGuardAndClampNV : Prop :=
  ∃ c pid adpKey mktKey feedKey oracKey percKey cpiH post,
    let ms := crankAdapterMetas adpKey mktKey feedKey oracKey percKey
    let ix := crankAdapterIx
    AgaveTxBounds c ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readAdapter (c.acctOrEmpty adpKey).data).magic = MAGIC_ADAPTER ∧
    (readCustomFeed (c.acctOrEmpty feedKey).data).magic = MAGIC_FEED ∧
    adapterDispatchWith c pid ms [] ix cpiH = .ok () post

def AdapterCrankRejectsStaleOrBadFeedNV : Prop :=
  ∃ cBad cGood pid adpKey mktKey feedKey oracKey percKey cpiH e t post,
    let ms := crankAdapterMetas adpKey mktKey feedKey oracKey percKey
    let ix := crankAdapterIx
    AgaveTxBounds cBad ms [] ix ∧ AgaveTxBounds cGood ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readAdapter (cBad.acctOrEmpty adpKey).data).feedType = FEED_CUSTOM ∧
    ((readAdapter (cBad.acctOrEmpty adpKey).data).flags &&& FLAG_HYBRID_AH) = 0 ∧
    (readAdapter (cBad.acctOrEmpty adpKey).data).maxFeedAge <
      cBad.slot - (readCustomFeed (cBad.acctOrEmpty feedKey).data).publishSlot ∧
    cGood.slot - (readCustomFeed (cGood.acctOrEmpty feedKey).data).publishSlot ≤
      (readAdapter (cGood.acctOrEmpty adpKey).data).maxFeedAge ∧
    adapterDispatchWith cBad pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    adapterOk cBad pid ms [] ix = false ∧ (runAdapter cBad pid ms [] ix).accts = cBad.accts ∧
    adapterDispatchWith cGood pid ms [] ix cpiH = .ok () post

def AdapterUnknownOpRejectsNV : Prop :=
  ∃ c pid ms ixBad ixGood cpiH e t post,
    AgaveTxBounds c ms [] ixBad ∧ AgaveTxBounds c ms [] ixGood ∧
    0 < ixBad.size ∧ 2 ≤ byteArrayRead ixBad 0 ∧
    adapterDispatchWith c pid ms [] ixBad cpiH = .err e t ∧ t.cpiTrace = [] ∧
    adapterOk c pid ms [] ixBad = false ∧ (runAdapter c pid ms [] ixBad).accts = c.accts ∧
    adapterDispatchWith c pid ms [] ixGood cpiH = .ok () post

/-! ### Master Bundle (`OracleAdapter`) -/

@[irreducible] def OracleAdapterPromises : Prop :=
  AdapterInitAuthAndPin ∧ AdapterInitRejectsBadAuthOrParams ∧
  AdapterCrankGuardAndClamp ∧ AdapterCrankRejectsStaleOrBadFeed ∧
  AdapterUnknownOpRejects ∧
  AdapterInitAuthAndPinNV ∧ AdapterInitRejectsBadAuthOrParamsNV ∧
  AdapterCrankGuardAndClampNV ∧ AdapterCrankRejectsStaleOrBadFeedNV ∧
  AdapterUnknownOpRejectsNV

end Percolator.Oracles.Audit
