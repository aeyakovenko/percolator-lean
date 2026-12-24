import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.CalleeModel
import LeanSVM.Verify.WitnessAuto
import Percolator.HistoryKit
import Percolator.Oracles.Abi.EwmaOracle
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.EwmaCrankPromises
import Percolator.Oracles.Proofs.EwmaSettlePromises

/-!
# Percolator.Oracles.Proofs.EwmaRuns

Cranks and settlements of the EWMA oracle that work. That they succeed follows from the pages (`works`), so the kernel
only reads the accounts, and does not run the program. The Core that the cranks call is a stand-in that accepts every
call.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaRuns
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.DslPdaExt
open Percolator.EwmaOracle Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.EwmaSettle (Settle)
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.Oracles.Abi Percolator.HistoryKit

deriving instance DecidableEq for Except
deriving instance DecidableEq for Oracle.Seen
deriving instance DecidableEq for CrankOut

/-! ### The chains -/

abbrev ewoPythFid : Pubkey := ⟨0xB1C2D3E4F5061728, 0x8877665544332211, 3, 4⟩

def mkEwoPythFeedAcct (feedId : Pubkey) (rawPrice rawConf : UInt64) (rawExpo : UInt32)
    (pubTime postSlot : UInt64) : ChainAcct :=
  let data := patchFieldList PythOff.minSize.toNat
    [ (0,                         u64ToLeBytes DISC_PYTH_V2)
    , (PythOff.verLevel.toNat,    [1])
    , (PythOff.feedId.toNat,      pubkeyToBytes feedId)
    , (PythOff.price.toNat,       u64ToLeBytes rawPrice)
    , (PythOff.conf.toNat,        u64ToLeBytes rawConf)
    , (PythOff.expo.toNat,        u32ToLeBytes rawExpo)
    , (PythOff.publishTime.toNat, u64ToLeBytes pubTime)
    , (PythOff.postedSlot.toNat,  u64ToLeBytes postSlot) ]
  ⟨ewoLiveKey, ewoFeedOwn, 1, data, false⟩

def mkEwoPythCfgAcct (state mode : UInt8) (flags : UInt8) (expirySlot settledPrice : UInt64)
    (markHorizon : UInt64 := 1_000) (ewmaPrice : UInt64 := 100_000_000) : ChainAcct :=
  let data := patchFieldList Rec.Oracle.size.toNat
    [ ((0 : UInt64).toNat,            u32ToLeBytes MAGIC_EWMA_ORACLE)
    , (Rec.Oracle.stateOff.toNat,            [state])
    , (Rec.Oracle.pdaBumpOff.toNat,          [ewoPdaBump])
    , (Rec.Oracle.feedKindOff.toNat,         [FEED_PYTH_V2])
    , (Rec.Oracle.settleFeedKindOff.toNat,   [FEED_PYTH_V2])
    , (Rec.Oracle.flagsOff.toNat,            [flags])
    , (Rec.Oracle.modeOff.toNat,             [mode])
    , (Rec.Oracle.ahBandBpsOff.toNat,        Abi.u16ToLeBytes 500)
    , (Rec.Oracle.percProgOff.toNat,         pubkeyToBytes ewoPercKey)
    , (Rec.Oracle.marketOff.toNat,           pubkeyToBytes ewoMktKey)
    , (Rec.Oracle.liveFeedOff.toNat,         pubkeyToBytes ewoLiveKey)
    , (Rec.Oracle.liveFeedOwnerOff.toNat,    pubkeyToBytes ewoFeedOwn)
    , (Rec.Oracle.liveFeedIdOff.toNat,       pubkeyToBytes ewoPythFid)
    , (Rec.Oracle.settleFeedOff.toNat,       pubkeyToBytes ewoLiveKey)
    , (Rec.Oracle.settleFeedOwnerOff.toNat,  pubkeyToBytes ewoFeedOwn)
    , (Rec.Oracle.settleFeedIdOff.toNat,     pubkeyToBytes ewoPythFid)
    , (Rec.Oracle.maxFeedAgeOff.toNat,       u64ToLeBytes 100)
    , (Rec.Oracle.maxConfBpsOff.toNat,       u64ToLeBytes 500)
    , (Rec.Oracle.markHorizonSlotsOff.toNat, u64ToLeBytes markHorizon)
    , (Rec.Oracle.expirySlotOff.toNat,       u64ToLeBytes expirySlot)
    , (Rec.Oracle.minSettlePriceOff.toNat,   u64ToLeBytes 50_000_000)
    , (Rec.Oracle.maxSettlePriceOff.toNat,   u64ToLeBytes 200_000_000)
    , (Rec.Oracle.settleMaxAgeOff.toNat,     u64ToLeBytes 100)
    , (Rec.Oracle.settleMaxConfBpsOff.toNat, u64ToLeBytes 500)
    , (Rec.Oracle.ewmaPriceOff.toNat,        u64ToLeBytes ewmaPrice)
    , (Rec.Oracle.settledPriceOff.toNat,     u64ToLeBytes settledPrice)
    , (Rec.Oracle.lastCrankSlotOff.toNat,    u64ToLeBytes 100)
    , (Rec.Oracle.decaySlotsOff.toNat,       u64ToLeBytes 200)
    , (Rec.Oracle.lastLivePriceOff.toNat,    u64ToLeBytes ewmaPrice) ]
  ⟨ewoCfgKey, ewoPid, 1, data, false⟩

def mkEwoLoadedMarketAcct (markPrice lastSlot oiLong premEwma : UInt64) : ChainAcct :=
  let data := patchFieldList Percolator.Rec.Market.size.toNat
    [ (0,          u32ToLeBytes MAGIC_MARKET)
    , (Percolator.Rec.Market.statusOff.toNat,         [STATUS_ACTIVE])
    , (Percolator.Rec.Market.oracleAuthOff.toNat,     pubkeyToBytes ewoPdaKey)
    , (Percolator.Rec.Market.markPriceOff.toNat,      u64ToLeBytes markPrice)
    , (Percolator.Rec.Market.lastOracleSlotOff.toNat, u64ToLeBytes lastSlot)
    , (Percolator.Rec.Market.maxMoveBpsOff.toNat,     u64ToLeBytes 500)
    , (Percolator.Rec.Market.maxStalenessOff.toNat,   u64ToLeBytes 500)
    , (Percolator.Rec.Market.oiLongOff.toNat,         u64ToLeBytes oiLong)
    , (Percolator.Rec.Market.premiumEwmaOff.toNat,    u64ToLeBytes premEwma)
    , (Percolator.Rec.Market.fundingCfgOff.toNat,     u64ToLeBytes ewoFundingCfg) ]
  ⟨ewoMktKey, ewoPercKey, 1, data, false⟩

/-- A live Pyth oracle at slot 200, its feed saying `raw` at exponent -8, posted at slot `posted`; the market
    has the premium `premium`. -/
def ewoPythChain (raw posted premium : UInt64) : Chain :=
  { WitnessAuto.mkChain 200
      [ mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 500 0
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 premium
      , mkEwoPythFeedAcct ewoPythFid raw 10_000_000 (0 - 8 : UInt32) 1_700_000_090 posted
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

def ewoPythLoadedChain : Chain := ewoPythChain 10_200_000_000 190 PREM_ZERO

def ewoSettlingChain : Chain :=
  { WitnessAuto.mkChain 600
      [ mkEwoPythCfgAcct STATE_SETTLING MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID)
          500 110_000_000
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 590
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

def ewoSettlePythChain : Chain :=
  { WitnessAuto.mkChain 230
      [ mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 200 0
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 11_000_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_095 210
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

def customChain : Chain := ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500

/-! ### Cranks -/

/-- One crank of `c` with the data `[1, kind]`. -/
def crankOn (c : Chain) (kind : UInt8) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (policy : CpiPolicyNested ewoPid cpi) (unlinked : PinnedUnlinked linked)
    (fits : AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩) : Crank where
  c := c
  pid := ewoPid
  sg := []
  ix := ⟨#[1, kind]⟩
  metas := ewoCrankMetas
  cpi := cpi
  linked := linked
  returns := fun _ _ => none
  enough := Nat.le_refl 5
  fits := fits
  opcode := ⟨Nat.succ_pos _, rfl⟩
  policy := policy
  unlinked := unlinked

/-- An oracle and a market that belong together, in the state `state`. -/
structure Ready (c : Chain) (state : UInt8) : Prop where
  oracle : IsRecord (c.acctOrEmpty ewoCfgKey) ewoPid Rec.Oracle.size Rec.Oracle.marker
  market : IsRecord (c.acctOrEmpty ewoMktKey) ewoPercKey Percolator.Rec.Market.size Percolator.Rec.Market.marker
  same   : let o := Rec.Oracle.readBytes (c.acctOrEmpty ewoCfgKey).data
    let m := Percolator.Rec.Market.readBytes (c.acctOrEmpty ewoMktKey).data
    (o.percProg, o.market, o.dex, o.marketId) = (ewoPercKey, ewoMktKey, m.dex, m.marketId)
  state  : (Rec.Oracle.readBytes (c.acctOrEmpty ewoCfgKey).data).state = state

/-- What the kernel reads off for `Ready`. -/
macro "ready!" : tactic => `(tactic| (
  constructor
  all_goals
    try unfold IsRecord
    decide +kernel))

theorem ownAddress {c : Chain} {kind : UInt8} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {policy : CpiPolicyNested ewoPid cpi} {unlinked : PinnedUnlinked linked}
    {fits : AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩}
    (bump : (Rec.Oracle.readBytes (c.acctOrEmpty ewoCfgKey).data).pdaBump = ewoPdaBump) :
    let d := crankOn c kind cpi linked policy unlinked fits
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump := by
  intro d
  change CanonicalBump (EwmaInit.seeds ewoCfgKey) ewoPid ewoPdaKey
    (Rec.Oracle.readBytes (c.acctOrEmpty ewoCfgKey).data).pdaBump
  rw [bump]
  unfold CanonicalBump
  decide +kernel

theorem crank_allowed {c : Chain} {kind : UInt8} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {policy : CpiPolicyNested ewoPid cpi} {unlinked : PinnedUnlinked linked}
    {fits : AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩} (less : kind ≤ KIND_SETTLING)
    (ready : Ready c (if kind = KIND_SETTLING then STATE_SETTLING else STATE_LIVE)) {o : CrankOut}
    (decides : (crankOn c kind cpi linked policy unlinked fits).Decides o) :
    (crankOn c kind cpi linked policy unlinked fits).Allowed := by
  refine ⟨Nat.le_refl 2, less, ?_, ready.oracle, ?_, ready.market, ready.same, ready.state, o, decides⟩
  · change ([ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey] : List Pubkey).Nodup
    decide +kernel
  · change metaIsWritable ewoCrankMetas ewoCfgKey = true
    decide +kernel

/-- The stand-in for Core: it takes every call and changes nothing. -/
def core : VerifyCpiHandler := calleeModel ewoPercKey fun mem _ => some mem

theorem core_kept : OnlyOwnData ewoPercKey fun mem _ => some mem := by
  intro mem _ mem' is _ _
  cases is
  rfl

theorem core_policy : CpiPolicyNested ewoPid core := calleeModel_policy core_kept (by decide) (by decide) _

/-- A crank of the stand-in's market. -/
abbrev crankCall (c : Chain) (kind : UInt8) (fits : AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩) : Crank :=
  crankOn c kind core [] core_policy unlinked_nil fits

/-- An allowed crank of the stand-in's market works. -/
theorem cranks {c : Chain} {kind : UInt8} (fits : AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩)
    (less : kind ≤ KIND_SETTLING)
    (ready : Ready c (if kind = KIND_SETTLING then STATE_SETTLING else STATE_LIVE))
    (bump : (Rec.Oracle.readBytes (c.acctOrEmpty ewoCfgKey).data).pdaBump = ewoPdaBump)
    (open_ : (c.acctOrEmpty ewoMktKey).executable = false)
    (small : ∀ k ∈ [ewoMktKey, ewoPdaKey], (c.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    {q : Quote} {o : CrankOut} (reads : (crankCall c kind fits).Reads q)
    (decides : ((crankCall c kind fits).facts q).decides = .ok o) :
    ∃ (d : Crank) (q' : Quote), d.ok ∧
      CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
      d.kind = kind ∧ d.Reads q' ∧ q'.fresh = q.fresh := by
  have own := ownAddress (kind := kind) (policy := core_policy) (unlinked := unlinked_nil) (fits := fits) bump
  refine ⟨crankCall c kind fits, q, ?_, own, rfl, reads, rfl⟩
  refine EwmaCrankPromises.works _ (crank_allowed less ready ⟨q, reads, decides⟩)
    (AdapterCrankPromises.of_canonical own) ⟨?_, open_, fun o' _ => ?_⟩
  · change metaIsWritable ewoCrankMetas ewoMktKey = true
    decide +kernel
  · refine calleeModel_accepts core_kept (fun a listed => ?_) fun mem _ _ => ⟨mem, rfl⟩
    exact small a.1 (List.mem_map_of_mem (f := Prod.fst) listed)

/-- What the feed gives, once it is known what the reader finds in it. -/
macro "feeds! " s:term : tactic => `(tactic| (
  unfold Crank.Reads
  rw [ite_eq_right (by decide +kernel)]
  refine ⟨by decide +kernel, $s, by decide +kernel, ?_⟩
  unfold Judged Young
  decide +kernel))

theorem custom : ∃ (d : Crank) (q : Quote), d.ok ∧
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
    d.kind = FEED_CUSTOM ∧ d.Reads q ∧ q.fresh = true :=
  cranks (c := customChain) (q := ⟨true, 100_500, 10⟩) (o := ⟨100_500, true, 100_500, false⟩)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide) (by ready!) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by feeds! ⟨true, true, 190, 190, 100_500, 10⟩) (by decide +kernel)

theorem pyth : ∃ (d : Crank) (q : Quote), d.ok ∧
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
    d.kind = FEED_PYTH_V2 ∧ d.Reads q ∧ q.fresh = true :=
  cranks (c := ewoPythLoadedChain) (q := ⟨true, 102_000_000, 100_000⟩) (o := ⟨102_000_000, true, 102_000_000, false⟩)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide) (by ready!) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by feeds! ⟨true, true, 1_700_000_090, 1_700_000_090, 102_000_000, 100_000⟩)
    (by decide +kernel)

/-- The feed is posted later than the chain's slot, so it counts as down, and the crank works all the same. -/
theorem afterHours : ∃ (d : Crank) (q : Quote), d.ok ∧
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
    d.kind = FEED_PYTH_V2 ∧ d.Reads q ∧ q.fresh = false :=
  cranks (c := ewoPythChain 10_200_000_000 210 (PREM_ZERO + 10_000_000_000)) (q := ⟨false, 102_000_000, 100_000⟩)
    (o := ⟨100_100_000, false, 100_000_000, false⟩) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide)
    (by ready!) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by feeds! ⟨true, false, 1_700_000_090, 1_700_000_090, 102_000_000, 100_000⟩) (by decide +kernel)

theorem settling : ∃ (d : Crank) (q : Quote), d.ok ∧
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
    d.kind = KIND_SETTLING ∧ d.Reads q ∧ q.fresh = false :=
  cranks (c := ewoSettlingChain) (kind := KIND_SETTLING) (q := ⟨false, 0, 0⟩)
    (o := ⟨105_000_000, false, 100_000_000, false⟩)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide) (by ready!) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by
      unfold Crank.Reads
      rw [ite_eq_left (by decide +kernel)])
    (by decide +kernel)

/-- A fresh price of 10^14 in E6, above `MAX_PRICE`. -/
def refusedCall : Crank :=
  crankCall (ewoPythChain 10_000_000_000_000_000 190 PREM_ZERO) 1 ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- **A feed that is refused:** the same crank with a fresh price that does not fit fails. -/
theorem refused_fails :
    HandlerContract.Contract.succeeded (EwmaOracle.dispatch ACC_MEM_LO refusedCall.start) = false := by
  decide +kernel

/-- **A market drifts down too:** the feed is down, the premium is below zero, and the mark falls. -/
theorem feedDownBelow : ∃ (x : Facts) (o : CrankOut), ¬ x.Settling ∧ ¬ x.Good ∧ x.mkt.premium < PREM_ZERO ∧
    x.decides = .ok o ∧ o.mark < x.mkt.mark := by
  refine ⟨⟨STATE_LIVE, ⟨0, 100_000_000, 200, 1_000, 500, 100, 500, FEED_PYTH_V2, 0, 255⟩,
    ⟨100_000_000, 100, 500, false, PREM_ZERO - 10_000_000_000⟩, 200, ⟨false, 0, 0⟩⟩, ⟨99_900_000, false, 100_000_000, false⟩,
    ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Facts.Settling
    decide +kernel
  · unfold Facts.Good
    decide +kernel

/-! ### Settlements -/

/-- One settlement on `c` with the data `[2, format]`. -/
def settleOn (c : Chain) (format : UInt8) (fits : AgaveTxBounds c ewoSettleMetas [] ⟨#[2, format]⟩) : Settle where
  c := c
  pid := ewoPid
  sg := []
  ix := ⟨#[2, format]⟩
  metas := ewoSettleMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := fits
  opcode := ⟨Nat.succ_pos _, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem settles {c : Chain} {format : UInt8} (fits : AgaveTxBounds c ewoSettleMetas [] ⟨#[2, format]⟩)
    (less : format < 4) (ready : Ready c STATE_LIVE)
    (now : let o := Rec.Oracle.readBytes (c.acctOrEmpty ewoCfgKey).data
      o.mode = MODE_TERMINAL ∧ o.expirySlot ≤ c.slot ∧
      (Percolator.Rec.Market.readBytes (c.acctOrEmpty ewoMktKey).data).status = STATUS_ACTIVE)
    {s : Seen} (reads : (settleOn c format fits).Reads s) (fine : (settleOn c format fits).Settles s) :
    (settleOn c format fits).ok := by
  refine EwmaSettlePromises.works _ (s := s) ⟨Nat.le_refl 2, less, ?_, ready.oracle, ?_, ready.market, ready.same,
    now.1, ready.state, now.2.1, now.2.2, reads, fine⟩
  · change ([ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPercKey] : List Pubkey).Nodup
    decide +kernel
  · change metaIsWritable ewoSettleMetas ewoCfgKey = true
    decide +kernel

/-- What the publication is, and that it can settle. -/
macro "settles!" : tactic => `(tactic| (
  first
    | unfold Settle.Reads
      exact ⟨by decide +kernel, by decide +kernel⟩
    | unfold Settle.Settles Settle.AfterExpiry Young
      decide +kernel))

theorem customSettles : ∃ d : Settle, d.format = FEED_CUSTOM ∧ d.ok :=
  ⟨settleOn (ewoSettleChain 220 STATE_LIVE MODE_TERMINAL 200 110_000 210) FEED_CUSTOM
    ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl,
    settles _ (by decide) (by ready!) (by decide +kernel) (s := ⟨true, true, 210, 210, 110_000, 10⟩) (by settles!)
      (by settles!)⟩

theorem pythSettles : ∃ d : Settle, d.format = FEED_PYTH_V2 ∧ d.ok :=
  ⟨settleOn ewoSettlePythChain FEED_PYTH_V2 ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl,
    settles _ (by decide) (by ready!) (by decide +kernel)
      (s := ⟨true, true, 1_700_000_095, 1_700_000_095, 110_000_000, 100_000⟩) (by settles!) (by settles!)⟩

theorem settlePromises : Audit.EwmaSettle.Promises := by
  refine ⟨EwmaSettlePromises.whoCan, EwmaSettlePromises.storesThePrice, EwmaSettlePromises.nothingElse,
    fun format listed => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact customSettles
  · exact pythSettles

end Percolator.Oracles.Proofs.EwmaRuns
