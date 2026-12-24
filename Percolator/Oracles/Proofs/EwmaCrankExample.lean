import Percolator.HistoryKit
import Percolator.Oracles.Abi.EwmaOracle
import Percolator.Oracles.Proofs.AdapterExample
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaExample
import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaLatch
import Percolator.Oracles.Proofs.EwmaOracleCrank
import Percolator.Oracles.Proofs.EwmaSettleWorks
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Oracles.Proofs.EwmaCrankExample

Named examples for the sentences of the `EwmaOracle` pages: their premises hold together.

- `CrankProgram`: a successful crank of a custom feed, of a Pyth feed and of a settling oracle.
- `CrankPromises`: a usable quote, a feed that is down, a settling oracle, a market without a price.
- The three outcomes of a feed (`EwmaCrankProgram.Quoted`): used `pyth_ran`, after hours
  `afterHours_ran`, refused `refused_fails`.
- `SettlePromises`: a successful settlement from a Pyth feed (a custom one is in `EwmaExample`).
- `EwmaUnknownOpRejects`: an opcode of 3 in a transaction within the bounds.

Then the bundle of the pages.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankExample
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.EwmaOracle Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Abi Percolator.Oracles.Proofs.AdapterExample Percolator.HistoryKit

private abbrev ewoPythFid : Pubkey := ⟨0xB1C2D3E4F5061728, 0x8877665544332211, 3, 4⟩

private def mkEwoPythFeedAcct (feedId : Pubkey) (rawPrice rawConf : UInt64) (rawExpo : UInt32)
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

private def mkEwoPythCfgAcct (state mode : UInt8) (flags : UInt8) (expirySlot settledPrice : UInt64)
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

private def mkEwoLoadedMarketAcct (markPrice lastSlot oiLong premEwma : UInt64) : ChainAcct :=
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
private def ewoPythChain (raw posted premium : UInt64) : Chain :=
  { WitnessAuto.mkChain 200
      [ mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 500 0
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 premium
      , mkEwoPythFeedAcct ewoPythFid raw 10_000_000 (0 - 8 : UInt32) 1_700_000_090 posted
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private def ewoPythLoadedChain : Chain := ewoPythChain 10_200_000_000 190 PREM_ZERO

private def ewoSettlingChain : Chain :=
  { WitnessAuto.mkChain 600
      [ mkEwoPythCfgAcct STATE_SETTLING MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID)
          500 110_000_000
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 590
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private def ewoSettlePythChain : Chain :=
  { WitnessAuto.mkChain 230
      [ mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 200 0
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 11_000_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_095 210
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private def customChain : Chain := ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500

/-- One crank of `c` with the instruction bytes `[1, kind]`; the market's program accepts the call. -/
private def crankCall (c : Chain) (kind : UInt8)
    (fits : AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩)
    (opcode : 0 < (⟨#[1, kind]⟩ : ByteArray).size ∧
        byteArrayRead ⟨#[1, kind]⟩ 0 = 1) : Attempt EwmaOracle.dispatch 1 5 :=
  { c := c, pid := ewoPid, sg := [], ix := ⟨#[1, kind]⟩, metas := ewoCrankMetas, cpi := accept,
    linked := [], returns := fun _ _ => none, enough := by decide, fits := fits, opcode := opcode,
    policy := accept_policy _, unlinked := unlinked_nil }

private def customCall : Attempt EwmaOracle.dispatch 1 5 :=
  crankCall customChain 0 ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

private theorem boundsOf (c : Chain) (kind : UInt8)
    (small : ∀ k ∈ [ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey],
      (c.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (total : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ewoCrankMetas []) + 8 + 2 + 32 < 2 ^ 64) :
    AgaveTxBounds c ewoCrankMetas [] ⟨#[1, kind]⟩ := by
  refine ⟨by decide, fun m hm => small m.key ?_, total⟩
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp

private def pythCall : Attempt EwmaOracle.dispatch 1 5 :=
  crankCall ewoPythLoadedChain 1 (boundsOf _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)

private def settlingCall : Attempt EwmaOracle.dispatch 1 5 :=
  crankCall ewoSettlingChain 4 (boundsOf _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The premise of `CrankProgram` for one kind of crank. -/
def Ran (kind : UInt8) : Prop :=
  ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall),
    AgaveTxBounds c ms sg ix ∧ RanCalling EwmaOracle.dispatch c ms sg ix pid c' calls ∧
    byteArrayRead ix 0 = 1 ∧ byteArrayRead ix 1 = kind

theorem custom_ran : Ran FEED_CUSTOM :=
  ⟨_, _, _, _, _, _, _, customCall.fits, ran customCall (succeeded_ok _ (by decide +kernel)),
    customCall.opcode.2, by decide +kernel⟩

theorem pyth_ran : Ran FEED_PYTH_V2 :=
  ⟨_, _, _, _, _, _, _, pythCall.fits, ran pythCall (succeeded_ok _ (by decide +kernel)),
    pythCall.opcode.2, by decide +kernel⟩

theorem settling_ran : Ran KIND_SETTLING :=
  ⟨_, _, _, _, _, _, _, settlingCall.fits, ran settlingCall (succeeded_ok _ (by decide +kernel)),
    settlingCall.opcode.2, by decide +kernel⟩

private def afterHoursCall : Attempt EwmaOracle.dispatch 1 5 :=
  crankCall (ewoPythChain 10_200_000_000 210 (PREM_ZERO + 10_000)) 1
    (boundsOf _ _ (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-- **A feed that goes after hours:** it is posted later than the chain's slot, and the crank
succeeds all the same. (A feed that is used: `pyth_ran`.) -/
theorem afterHours_ran : ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix ∧ RanCalling EwmaOracle.dispatch c ms sg ix pid c' calls ∧
    c.slot < byteArrayReadU64 (c.acctOrEmpty ewoLiveKey).data PythOff.postedSlot.toNat :=
  ⟨_, _, _, _, _, _, _, afterHoursCall.fits, ran afterHoursCall (succeeded_ok _ (by decide +kernel)),
    by decide +kernel⟩

/-- A fresh price of 10^14 in E6, above `MAX_PRICE`. -/
private def refusedCall : Attempt EwmaOracle.dispatch 1 5 :=
  crankCall (ewoPythChain 10_000_000_000_000_000 190 PREM_ZERO) 1
    (boundsOf _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- **A feed that is refused:** the same crank with a fresh price that does not fit fails. -/
theorem refused_fails :
    HandlerContract.Contract.succeeded (EwmaOracle.dispatch ACC_MEM_LO refusedCall.start) = false := by
  decide +kernel

private def cfg (settled : UInt64) : CrankCfg :=
  ⟨settled, 100_000_000, 200, 1_000, 500, 100, 500, FEED_PYTH_V2, 0, 255⟩

private def market (mark : UInt64) (empty : Bool) (premium : UInt64) : CrankMkt :=
  ⟨mark, 100, 500, empty, premium⟩

/-- A live oracle with a usable quote of 102: the premise of `UsableQuoteStepsToFeed`. -/
theorem usable : ∃ i o, i.state = STATE_LIVE ∧ Usable i ∧ (crankPlan i).eval = .ok o :=
  ⟨⟨STATE_LIVE, cfg 0, market 100_000_000 false PREM_ZERO, 200, ⟨true, 102_000_000, 100_000⟩⟩, _, rfl,
    by unfold Usable; decide +kernel, rfl⟩

/-- The feed is down and the premium is positive: the premise of `FeedDownDriftsWithPremium` and of
`FeedDownNeverRepeatsThePrice`. -/
theorem feedDown : ∃ i o, FeedDown i ∧ (crankPlan i).eval = .ok o :=
  ⟨⟨STATE_LIVE, cfg 0, market 100_000_000 false (PREM_ZERO + 10_000), 200, ⟨false, 0, 0⟩⟩, _,
    by unfold FeedDown Usable; decide +kernel, rfl⟩

/-- A settling oracle: the premise of `SettlingStepsToSettledPrice`. -/
theorem settling : ∃ i o, i.state = STATE_SETTLING ∧ (crankPlan i).eval = .ok o :=
  ⟨⟨STATE_SETTLING, cfg 110_000_000, market 100_000_000 false PREM_ZERO, 200, ⟨false, 0, 0⟩⟩, _, rfl, rfl⟩

/-- A market without a price yet: the premise of `FirstPrice`. -/
theorem firstPrice : ∃ i o, i.mkt.mark = 0 ∧ (crankPlan i).eval = .ok o :=
  ⟨⟨STATE_LIVE, cfg 0, market 0 true PREM_ZERO, 200, ⟨true, 102_000_000, 100_000⟩⟩, _, rfl, rfl⟩

theorem pyth_quoted : EwmaSettle.PythQuoted (EwmaExample.seen ewoSettlePythChain FEED_PYTH_V2)
    ⟨ewoSettlePythChain.slot, ewoSettlePythChain.unixTimestamp⟩ ⟨true, 110_000_000, 100_000⟩ := by
  refine ⟨?_,
    ⟨⟨true, true, 1_700_000_095, 1_700_000_095, 110_000_000, 100_000⟩, by decide +kernel, ?_⟩, by decide +kernel⟩
  · unfold EwmaSettle.Pinned
    decide +kernel
  · unfold EwmaCrankProgram.Quoted
    decide +kernel

/-- A successful settlement from a Pyth feed. -/
theorem pyth_settled : ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix ∧ RanCalling EwmaOracle.dispatch c ms sg ix pid c' calls ∧
    byteArrayRead ix 0 = 2 ∧ byteArrayRead ix 1 = FEED_PYTH_V2 := by
  obtain ⟨settled, step⟩ := EwmaExample.settles EwmaSettle.pythWorks
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (fun _ => pyth_quoted)
    (by constructor <;> first | exact True.intro | decide +kernel)
  exact ⟨_, settled, _, _, _, _, _, step.ranCalling.1, step.ranCalling.2, rfl, rfl⟩

/-- The premise of `EwmaUnknownOpRejects`. -/
theorem unknownOp : ∃ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    AgaveTxBounds c ms sg ix ∧ 3 ≤ byteArrayRead ix 0 :=
  ⟨customChain, ewoCrankMetas, [], ⟨#[3]⟩, ⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

#print axioms custom_ran
#print axioms pyth_ran
#print axioms settling_ran
#print axioms pyth_settled

end Percolator.Oracles.Proofs.EwmaCrankExample

namespace Percolator.Oracles.Proofs
open Percolator.Oracles.Audit

/-- The bundle of the `EwmaOracle` pages. -/
theorem ewmaOracle_complete : EwmaOraclePromises := by
  unfold EwmaOraclePromises
  exact ⟨EwmaInit.initPromises, EwmaCrankProgram.crankProgram, EwmaCrankPlan.crankPromises,
    EwmaSettle.settlePromises, EwmaLatch.settlePriceIsFinal, EwmaLatch.settingsFixed, ewmaUnknownOpRejects_proved⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.")

end Percolator.Oracles.Proofs
