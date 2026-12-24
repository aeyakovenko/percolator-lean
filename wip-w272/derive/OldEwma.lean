import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandlerSeeds
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Core.Audit.PriceAnswers
import Percolator.Oracles.Audit.EwmaOracle

/-! The old pages of the EWMA oracle, with their old text, in the namespace `OldEwma`. The first half of `EwmaInit` (the
accounts, the instruction data, the seeds) is not copied: it is still there with the same words. -/
set_option autoImplicit false

namespace OldEwma.EwmaCrank

open LeanSVM Percolator Percolator.EwmaOracle

/-- The live quote is current and its confidence is within the configured limit. -/
def Usable (i : CrankIn) : Prop :=
  i.feed.fresh = true ∧ 0 < i.feed.price ∧
    i.feed.conf.toNat ≤ i.feed.price.toNat * i.cfg.maxConf.toNat / 10000

/-- The feed is down: the market is live and there is no usable quote. -/
def FeedDown (i : CrankIn) : Prop := i.state = STATE_LIVE ∧ ¬ Usable i

def allowedNat (i : CrankIn) : Nat :=
  i.mkt.mark.toNat *
    (if i.slot = i.mkt.lastSlot + 1 then i.mkt.maxMove.toNat / 2 else i.mkt.maxMove.toNat) / 10000

/-- One step from `mark` towards `target`: at most `a`, never past it. -/
def toward (mark target a : Nat) : Nat :=
  if mark ≤ target then mark + min a (target - mark) else mark - min a (mark - target)

/-- A step to `target`: straight there in an empty market, otherwise one step towards it. -/
def Steps (i : CrankIn) (target next : UInt64) : Prop :=
  next.toNat = if i.mkt.empty then target.toNat
    else toward i.mkt.mark.toNat target.toNat (allowedNat i)

/-- How far the premium may push the mark with the feed down: at most `allowed`, and at most
`mark * premium * min(age, decay) / horizon`, where the premium counts for at most `maxMove`
percent. -/
def nudge (i : CrankIn) : Nat :=
  min (allowedNat i)
    (i.mkt.mark.toNat *
      min ((i.mkt.premium.toNat - PREM_ZERO.toNat) + (PREM_ZERO.toNat - i.mkt.premium.toNat))
        (i.mkt.maxMove.toNat * 100) / 1000000 *
      min (i.slot.toNat - i.mkt.lastSlot.toNat) i.cfg.decay.toNat / i.cfg.horizon.toNat)

/-- Half the width of the band around the last live price. -/
def halfBand (i : CrankIn) : Nat := i.cfg.lastLive.toNat * i.cfg.band.toNat / 10000

/-- **Only one step per slot, and only from a sane market.** The crank is refused if the mark is
between 0 (no price yet) and $0.01 or above the largest price, if `maxMove` is outside 2 to 10000, or if the market's
price was already updated in this slot, and also if it has open positions and no price. -/
def Refusals : Prop :=
  ∀ i o, (crankPlan i).eval = .ok o →
    (i.mkt.mark = 0 ∧ i.mkt.empty = true ∨ BPS_DEN ≤ i.mkt.mark) ∧ i.mkt.mark ≤ MAX_PRICE ∧
    2 ≤ i.mkt.maxMove ∧ i.mkt.maxMove ≤ BPS_DEN ∧ i.mkt.lastSlot < i.slot

/-- While settling, the feed and the premium are ignored: the mark steps to the settled price, and
the oracle terminates exactly when it gets there. -/
def SettlingStepsToSettledPrice : Prop :=
  ∀ i o, i.state = STATE_SETTLING → (crankPlan i).eval = .ok o →
    Steps i i.cfg.settled o.mark ∧ (o.done = true ↔ o.mark = i.cfg.settled) ∧
    o.fresh = false ∧ o.lastLive = i.cfg.lastLive

/-- With a usable quote the mark steps towards it, and that price is recorded as the last live price.
Below $0.01 the target is $0.01: the mark then stays there and is not the feed's price. -/
def UsableQuoteStepsToFeed : Prop :=
  ∀ i o, i.state = STATE_LIVE → Usable i → (crankPlan i).eval = .ok o →
    o.lastLive = max i.feed.price BPS_DEN ∧ o.fresh = true ∧ o.done = false ∧
    Steps i o.lastLive o.mark

/-- **The mark does not stand still short of its target.** In a market with open positions, a mark
that is not yet at the settled price or at the usable quote moves. -/
def NeverStuck : Prop :=
  ∀ i o, (crankPlan i).eval = .ok o → i.mkt.empty = false →
    (i.state = STATE_SETTLING → i.mkt.mark ≠ i.cfg.settled → o.mark ≠ i.mkt.mark) ∧
    (i.state = STATE_LIVE → Usable i → i.mkt.mark ≠ max i.feed.price BPS_DEN →
      o.mark ≠ i.mkt.mark)

/-- With the feed down the crank is refused in an empty market, refused before any live price was
ever recorded, and refused if it would push the price the market already has. The last live price
stays. -/
def FeedDownNeverRepeatsThePrice : Prop :=
  ∀ i o, FeedDown i → (crankPlan i).eval = .ok o →
    i.mkt.empty = false ∧ i.cfg.lastLive ≠ 0 ∧ o.mark ≠ i.mkt.mark ∧
    o.lastLive = i.cfg.lastLive ∧ o.fresh = false ∧ o.done = false

/-- **The price with the feed down.** The premium decides the direction; without one the crank is
refused. The mark moves by `nudge`, but not past `lastLive ± halfBand`, not past the largest price
and not below $0.01. A mark that is already outside stays on that side. -/
def FeedDownDriftsWithPremium : Prop :=
  ∀ i o, FeedDown i → (crankPlan i).eval = .ok o →
    i.mkt.premium ≠ 0 ∧ i.mkt.premium ≠ PREM_ZERO ∧
    (PREM_ZERO < i.mkt.premium →
      o.mark.toNat = max i.mkt.mark.toNat
        (min (i.mkt.mark.toNat + nudge i)
          (min (i.cfg.lastLive.toNat + halfBand i) MAX_PRICE.toNat))) ∧
    (i.mkt.premium < PREM_ZERO →
      o.mark.toNat = min i.mkt.mark.toNat
        (max (i.mkt.mark.toNat - nudge i)
          (max (i.cfg.lastLive.toNat - halfBand i) BPS_DEN.toNat)))

/-- **The oracle never takes the price out of range.** An accepted crank leaves the mark between
$0.01 and the largest price. It takes two facts from outside this step: a settled price in that
range (Init bounds it) and a feed reading of at most the largest price (every reader refuses a
larger one). -/
def MarkStaysInRange : Prop :=
  ∀ i o, i.state = STATE_LIVE ∨ i.state = STATE_SETTLING →
    (i.state = STATE_SETTLING → BPS_DEN ≤ i.cfg.settled ∧ i.cfg.settled ≤ MAX_PRICE) →
    (i.feed.fresh = true → i.feed.price ≤ MAX_PRICE) →
    (crankPlan i).eval = .ok o → BPS_DEN ≤ o.mark ∧ o.mark ≤ MAX_PRICE

/-- **The first price of a market is exactly the feed's price**, without the move limit. A feed
below $0.01 gives no first price: the crank is refused. A settling market takes the settled price.
With the feed down there is no first price. -/
def FirstPrice : Prop :=
  ∀ i o, i.mkt.mark = 0 → (crankPlan i).eval = .ok o →
    (i.state = STATE_SETTLING ∧ o.mark = i.cfg.settled) ∨
    (i.state ≠ STATE_SETTLING ∧ Usable i ∧ BPS_DEN ≤ i.feed.price ∧ o.mark = i.feed.price)

structure CrankPromises : Prop where
  refusals   : Refusals
  settling   : SettlingStepsToSettledPrice
  usable     : UsableQuoteStepsToFeed
  neverStuck : NeverStuck
  noRepeat   : FeedDownNeverRepeatsThePrice
  drift      : FeedDownDriftsWithPremium
  inRange    : MarkStaysInRange
  firstPrice : FirstPrice

end OldEwma.EwmaCrank

namespace OldEwma.EwmaInit
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.EwmaInit (Init seeds)

/-- What an Init asks. -/
structure Allowed (d : Init) : Prop where
  /-- Five accounts, six with a settle feed of its own, all different. -/
  accounts  : d.metas.length = 5 + (if d.hasSettle = 1 then 1 else 0) ∧ d.Distinct
  length    : d.ix.size = 141
  settleByte : d.hasSettle ≤ 1
  /-- The band is at most 100%. -/
  band      : byteArrayReadU64 d.ix 5 ≤ BPS_DEN
  /-- The choices suit the market: mode, feeds, ages, settle prices, band, fee budget. -/
  plan      : ∃ decay, (initPlan d.args d.mkt).eval = .ok decay
  /-- The oracle signs, and is an account of this program of the record's size that was never
  written: its marker is 0. So an oracle is set up once. -/
  signed    : d.oracle.signed ∧ d.oracle.writable
  fresh     : IsRecord d.oracle.old d.pid Percolator.EwmaOracle.Rec.Oracle.size 0
  /-- `authority` is the canonical program address of `["ewma", oracle]`. -/
  authority : AtCanonical (seeds d.oracle.key) d.pid d.authority.key
  /-- A Pyth feed is pinned by its id, not only by its account: the account can be rewritten to hold
  another feed. -/
  pinned    : d.args.feedKind = FEED_PYTH_V2 → d.feedId ≠ default
  settlePinned : d.args.mode = MODE_TERMINAL → d.args.settleKind = FEED_PYTH_V2 →
                  d.settleFeedId ≠ default
  /-- `core` is another program than this one, and `market` an active market of it that takes its
  prices from `authority`. It is not asked to be executable: an account that `core` owns and that
  carries the market marker was written by a program at that address. -/
  core      : d.core.key ≠ d.pid
  market    : IsRecord d.market.old d.core.key Percolator.Rec.Market.size
                Percolator.MAGIC_MARKET
  active    : d.market.before.status = STATUS_ACTIVE
  named     : d.market.before.oracleAuth = d.authority.key
  feeds     : d.feed.old.lamports ≠ 0 ∧ d.settle.old.lamports ≠ 0

/-! ### The new record -/

def flagsOf (d : Init) : UInt8 :=
  (if d.feedId ≠ default then FLAG_PIN_LIVE_FID else 0) |||
  (if d.settleFeedId ≠ default then FLAG_PIN_SETTLE_FID else 0)

/-- The oracle's record after a successful Init: live, its price the market's mark (0 for a market
without a price yet), nothing settled, cranked now. `decay` is the market's funding decay. -/
def record (d : Init) (bump : UInt8) (decay : UInt64) : Percolator.EwmaOracle.Rec.Oracle :=
  let a := d.args
  { state := STATE_LIVE, pdaBump := bump, feedKind := a.feedKind, settleFeedKind := a.settleKind,
    flags := flagsOf d, mode := a.mode, ahBandBps := a.band, reserved := 0,
    percProg := d.core.key, market := d.market.key, dex := d.market.before.dex, marketId := d.market.before.marketId,
    liveFeed := d.feed.key,
    liveFeedOwner := d.feed.old.owner, liveFeedId := d.feedId, settleFeed := d.settle.key,
    settleFeedOwner := d.settle.old.owner, settleFeedId := d.settleFeedId,
    maxFeedAge := a.maxAge, maxConfBps := a.maxConf, markHorizonSlots := a.horizon,
    expirySlot := a.expiry, minSettlePrice := a.minSettle, maxSettlePrice := a.maxSettle,
    settleMaxAge := a.settleAge, settleMaxConfBps := a.settleConf, ewmaPrice := d.mkt.mark,
    settledPrice := 0, lastCrankSlot := d.c.slot, decaySlots := decay,
    lastLivePrice := d.mkt.mark }

/-! ### The sentences about a call -/

/-- An Init succeeds exactly when it is allowed. -/
def WhoCan : Prop := ∀ d : Init, d.ok ↔ Allowed d

/-- A successful Init writes the whole record, with the canonical bump of the authority and the
market's funding decay. The account keeps its owner, lamports and length, no other account changes
and nothing is called. -/
def Effect : Prop := ∀ d : Init, d.ok →
  (∃ bump decay, CanonicalBump (seeds d.oracle.key) d.pid d.authority.key bump ∧
    (initPlan d.args d.mkt).eval = .ok decay ∧ d.oracle.after = record d bump decay) ∧
  byteArrayReadU32 d.oracle.new.data 0 = Percolator.EwmaOracle.Rec.Oracle.marker ∧
  d.oracle.OnlyDataChanges ∧ d.OnlyChanges [d.oracle.key] ∧ d.calls = []

/-! ### Which choices are accepted -/

/-- **Every market that is accepted can be cranked and settled.** The price is between $0.01 and the
largest price, one step can move it, the feed formats have handlers, and in a terminal market the
settle prices are in the same range. A market without a price (mark 0) takes its first one from the
feed, and a feed below $0.01 gives it none. -/
def Crankable : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    (m.mark = 0 ∨ BPS_DEN ≤ m.mark) ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN ∧
    hasHandler a.feedKind = true ∧ 1 ≤ a.horizon ∧ 1 ≤ d ∧
    (a.mode = MODE_AFTER_HOURS ∨ a.mode = MODE_TERMINAL) ∧
    (a.mode = MODE_TERMINAL → hasHandler a.settleKind = true ∧
      BPS_DEN ≤ a.minSettle ∧ a.minSettle ≤ a.maxSettle ∧ a.maxSettle ≤ MAX_PRICE)

/-- **The after-hours band** is not zero and satisfies
`band * (1 + maintenance) ≤ initial - maintenance`, so that a price move by the band alone does not take a
position opened with full initial margin at the last live price to liquidation.
Not covered: a mark that was already outside the band when the feed stopped, positions opened at a mark
other than the last live price, settlement, positions under the market's smallest margin, margin from unpaid
gains, and rounding. -/
def Band : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN ∧ a.band ≠ 0 ∧
    a.band.toNat * (10000 + m.mmBps.toNat) ≤ (m.imBps.toNat - m.mmBps.toNat) * 10000

/-- **Ages are bounded**: no limit above 9,000 (slots, or seconds for Pyth). Within that the creator
chooses, and bears the risk of a wide limit: whoever settles may pick among all quotes it admits. -/
def Ages : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d → 1 ≤ a.maxAge ∧ a.maxAge ≤ 9000 ∧ a.settleAge ≤ 9000

/-- **Moving the price while the feed is down must not pay, after fees:** the market has a trade fee
and a funding decay, its funding rate is at most `MAX_FUND_8H_BPS`, and the fee covers what the
larger of funding and the price step can move over the decay (`evBudgetOkU64`). -/
def FeeBudget : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    m.funding ≠ 0 ∧ 0 < m.tradeFee ∧ m.tradeFee ≤ BPS_DEN ∧
    d = (m.funding >>> 48) &&& 0xFFFF ∧ (m.funding >>> 32) &&& 0xFFFF ≤ MAX_FUND_8H_BPS ∧
    evBudgetOkU64 m.maxMove ((m.funding >>> 32) &&& 0xFFFF) d m.tradeFee a.horizon = true

/-- **The other limits:** the confidence limits are at most 100%, the horizon is bounded, and a
terminal market's settle age is not 0. -/
def Limits : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    a.maxConf ≤ BPS_DEN ∧ a.horizon ≤ MAX_MARK_HORIZON_SLOTS ∧
    (a.mode = MODE_TERMINAL → 1 ≤ a.settleAge ∧ a.settleConf ≤ BPS_DEN)

structure InitPromises : Prop where
  feeBudget : FeeBudget
  limits : Limits
  crankable : Crankable
  band : Band
  ages : Ages
  whoCan : WhoCan
  effect : Effect

end OldEwma.EwmaInit

namespace OldEwma.EwmaCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt Percolator Percolator.EwmaOracle
open Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaQuery
open Percolator.Core.Audit.PriceAnswers

/-- The words of the config that the price decision reads. -/
def cfgOf (d : ByteArray) : CrankCfg where
  settled  := byteArrayReadU64 d Rec.Oracle.settledPriceOff.toNat
  lastLive := byteArrayReadU64 d Rec.Oracle.lastLivePriceOff.toNat
  decay    := byteArrayReadU64 d Rec.Oracle.decaySlotsOff.toNat
  horizon  := byteArrayReadU64 d Rec.Oracle.markHorizonSlotsOff.toNat
  maxConf  := byteArrayReadU64 d Rec.Oracle.maxConfBpsOff.toNat
  maxAge   := byteArrayReadU64 d Rec.Oracle.maxFeedAgeOff.toNat
  band     := byteArrayReadU16 d Rec.Oracle.ahBandBpsOff.toNat
  feedKind := byteArrayRead d Rec.Oracle.feedKindOff.toNat
  flags    := byteArrayRead d Rec.Oracle.flagsOff.toNat
  bump     := byteArrayRead d Rec.Oracle.pdaBumpOff.toNat

/-- The words of the market that the price decision reads. -/
def mktOf (d : ByteArray) : CrankMkt :=
  let word := fun (off : UInt64) => byteArrayReadU64 d off.toNat
  { mark := word Percolator.Rec.Market.markPriceOff
    lastSlot := word Percolator.Rec.Market.lastOracleSlotOff
    maxMove := word Percolator.Rec.Market.maxMoveBpsOff
    empty := word Percolator.Rec.Market.oiLongOff == 0 && word Percolator.Rec.Market.oiShortOff == 0 &&
      word Percolator.Rec.Market.rawBasisLongOff == 0 && word Percolator.Rec.Market.rawBasisShortOff == 0
    premium := word Percolator.Rec.Market.premiumEwmaOff }

/-- The live feed is the account fixed at Init, held by the owner fixed at Init. -/
def Pinned (x : Query.Inputs (Fin 5)) (kind : UInt8) : Prop :=
  byteArrayRead (x.acct 0).data Rec.Oracle.feedKindOff.toNat = kind ∧
  x.key 2 = (Key.field 0 Rec.Oracle.liveFeedOff).get x ∧
  (x.acct 2).owner = (Key.field 0 Rec.Oracle.liveFeedOwnerOff).get x

/-- **What a feed gives a crank or a settlement.** `s` is what the shared reader finds in the pinned
account, per format as `Percolator.Oracles.Audit.AdapterRead` says. There are three outcomes:
* **Refused:** the account is not a publication of its format, or the price is fresh and is 0 or
  above `MAX_PRICE`.
* **After hours:** a crank goes on without the price if it is not fresh (older than `maxAge` or dated
  in the future, whatever it says), or fresh with a confidence above `maxConfBps` of the price. A
  settlement is refused in both cases.
* **Used:** all the rest.

Here: the refusals, and that fresh means not dated in the future and young enough by the feed's own
time (`young` in `Proofs/AdapterCrank.lean`). The confidence is judged by `crankPlan`
(`Percolator.Oracles.Audit.EwmaCrank`). -/
def Quoted (pyth : Bool) (s : Seen) (now : Now) (maxAge : UInt64) (q : Quote) : Prop :=
  s.formed = true ∧
  (q.fresh = true ↔ s.dated = true ∧ freshAt pyth now s.time maxAge = true) ∧
  (q.fresh = true → 0 < q.price ∧ q.price ≤ MAX_PRICE) ∧
  q.price = s.price ∧ q.conf = s.conf

/-- The reader of format `kind`. `pin` and `fid` are Pyth's: a feed id given at Init must match. -/
def see {n : Nat} (kind : UInt8) (i : Fin n) (pin : Bool) (fid : Key (Fin n)) (now : Now) : Query (Fin n) 2 Seen :=
  if kind = FEED_PYTH_V2 then seePyth i now pin fid
  else if kind = FEED_CHAINLINK then seeChainlink i now
  else if kind = FEED_SWITCHBOARD then seeSwitchboard i now
  else seeCustom i now

/-- What the live feed of format `kind` gave. -/
def FeedQuoted (kind : UInt8) (x : Query.Inputs (Fin 5)) (now : Handler.ClockNow) (cfg : CrankCfg)
    (q : Quote) : Prop :=
  Pinned x kind ∧
  ∃ s, (see kind (2 : Fin 5) ((cfg.flags &&& FLAG_PIN_LIVE_FID) != 0) (.field 0 Rec.Oracle.liveFeedIdOff)
    ⟨now.slot, now.unixTime⟩).eval x = .ok s ∧
    Quoted (kind == FEED_PYTH_V2) s ⟨now.slot, now.unixTime⟩ cfg.maxAge q

/-- A settling crank reads no feed. -/
def NoQuote (_x : Query.Inputs (Fin 5)) (_now : Handler.ClockNow) (_cfg : CrankCfg)
    (q : Quote) : Prop := q = ⟨false, 0, 0⟩

/-- The data of the call to Core: the price, and no funding. -/
def callData (o : CrankOut) : List UInt8 :=
  (IxBytes.u8 IxOp.updateOracle (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil)))).toBytes

/-- What the crank writes to the oracle. -/
def written (x : Inputs (Fin 5)) (slot : UInt64) (state : UInt8) (o : CrankOut) : List (Pubkey × Contract.Words) :=
  [(x.key 0, (Writes.nil
    |>.put Rec.Oracle.lastCrankSlotOff slot
    |>.put Rec.Oracle.ewmaPriceOff o.mark
    |>.put Rec.Oracle.lastLivePriceOff o.lastLive
    |>.put 0 (patchStateWord0 (byteArrayReadU64 (x.acct 0).data 0)
      (if o.done then STATE_TERMINATED else state))).words)]

/-- **One crank.** The accounts were the config of this program in state `state`, the market and the
program that it names, and the market belongs to that program. `crankPlan` decided on what those
accounts held. Then exactly one call was made: to that program, `UpdateOracle` with the decided
price, the market writable and account 3 marked as signer. Four words of the config hold the result,
and no other account that was not passed to the call changed. It does not say whose address account 3
is, or who else could sign for it. -/
def Cranked (state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop)
    (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) : Prop :=
  ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧
    let cfg := (x.acct 0).data
    let mkt := (x.acct 1).data
    (x.acct 0).owner = pid ∧ x.writable 0 = true ∧ UInt64.ofNat cfg.size = Rec.Oracle.size ∧
    byteArrayReadU32 cfg (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead cfg Rec.Oracle.stateOff.toNat = state ∧
    x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x ∧
    x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x ∧
    (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
    byteArrayReadU64 mkt Percolator.Rec.Market.marketIdOff.toNat = byteArrayReadU64 cfg Rec.Oracle.marketIdOff.toNat ∧
    (x.acct 1).owner = x.key 4 ∧ UInt64.ofNat mkt.size = Percolator.Rec.Market.size ∧
    byteArrayReadU32 mkt (0 : UInt64).toNat = MAGIC_MARKET ∧
    ∃ (q : Quote) (o : CrankOut) (made : CpiCall),
      quoted x ⟨c.slot, c.unixTimestamp⟩ (cfgOf cfg) q ∧
      (crankPlan ⟨state, cfgOf cfg, mktOf mkt, c.slot, q⟩).eval = .ok o ∧
      calls = [made] ∧
      made.Is (x.key 4) (asked (x.key 1) (x.key 3)) (callData o) ∧
      WroteBut c c' pid (written x c.slot state o) [x.key 1]

/-- Every successful `[1, kind]` of this `kind` is one crank of the oracle in `state`. -/
def CrankOfKind (kind state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind →
    Cranked state quoted c c' ms sg ix pid calls

/-- **There is no other crank.** A successful instruction with first byte 1 names one of the five
kinds; any other second byte, or none, is refused. -/
def OnlyKinds : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 1 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = FEED_CUSTOM ∨
      byteArrayRead ix 1 = FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = FEED_CHAINLINK ∨
      byteArrayRead ix 1 = FEED_SWITCHBOARD ∨
      byteArrayRead ix 1 = KIND_SETTLING)

/-- **The oracle signs only as itself.** Whoever a successful crank's call to Core names as signer has signed this
transaction, or is the address that this program derives from the `ewma` tag, the config account's key and the bump
stored in the config. Nobody else can be made to sign. `Init` stores the canonical bump (`EwmaInit`); the crank does
not check it. -/
def SignsOnlyAsItself : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 1 →
    ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨
          pdaMatchesBytes (keySeeds TAG_EWMA_AUTH (x.key 0) (cfgOf (x.acct 0).data).bump) pid key = true

structure CrankProgram : Prop where
  custom      : CrankOfKind FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM)
  pyth        : CrankOfKind FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2)
  chainlink   : CrankOfKind FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK)
  switchboard : CrankOfKind FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD)
  settling    : CrankOfKind KIND_SETTLING STATE_SETTLING NoQuote
  onlyKinds   : OnlyKinds
  signsOnlyAsItself : SignsOnlyAsItself

/-- What a crank asks, on the accounts as they are. `state` is the state of the oracle that the kind is for: live
(`STATE_LIVE`, with a feed) or settling (`STATE_SETTLING`, without one). The accounts are the oracle, the market that it
names, the feed, the oracle's signing address and that market's program. `quoted` is what the feed says (`q`). A quote
that is not fresh is not refused here: `crankPlan` then decides without its price, by the after-hours rule. `o` is
what `crankPlan` decides. -/
structure Crankable (state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop)
    (x : Inputs (Fin 5)) (now : Handler.ClockNow) (q : Quote) (o : CrankOut) : Prop where
  writable  : x.writable 0 = true
  funded    : (x.acct 0).lamports ≠ 0
  oracle    : (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = Rec.Oracle.size.toNat ∧
                byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE
  /-- Live or settling, as the kind asks. -/
  inState   : byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = state
  core      : x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x
  named     : x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x
  /-- The market that the oracle was set up for: its DEX and its number, not only its address. -/
  sameMarket : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
                byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat =
                  byteArrayReadU64 (x.acct 0).data Rec.Oracle.marketIdOff.toNat
  market    : (x.acct 1).owner = x.key 4 ∧ (x.acct 1).data.size = Percolator.Rec.Market.size.toNat ∧
                byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET
  held      : (x.acct 1).lamports ≠ 0
  open_     : x.writable 1 = true ∧ (x.acct 1).executable = false
  /-- Account 3 is the canonical `["ewma", oracle]` address. -/
  authority : CanonicalBump (Percolator.Oracles.Audit.EwmaInit.seeds (x.key 0)) x.pid (x.key 3)
                (byteArrayRead (x.acct 0).data Rec.Oracle.pdaBumpOff.toNat)
  feed      : quoted x now (cfgOf (x.acct 0).data) q
  /-- The decision. With a quote that is not usable, or while settling, this is the branch of `crankPlan` that does not
  take the feed's price. -/
  decided   : (crankPlan ⟨state, cfgOf (x.acct 0).data, mktOf (x.acct 1).data, now.slot, q⟩).eval = .ok o

/-- **A crankable oracle can be cranked, if Core accepts.** The instruction `[1, kind]` with five different accounts
that are `Crankable` is a step of the chain, whoever sends it, as long as the called program accepts the call. It makes
exactly one call, `UpdateOracle` with the decision, to the market's program, with the market writable and account 3
signing. It writes the result to the oracle, and no other account outside that call changes. -/
def Works (kind state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind → 2 ≤ ix.size → 5 ≤ ms.length →
    ((ms.take 5).map TxAccMeta.key).Nodup →
  ∀ (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut), Saw x c ms sg ix d.progId →
    Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o →
    (∀ c₁, Wrote c c₁ d.progId (written x c.slot state o) →
      LeanSVM.Verify.Accepts cpi (x.key 4) (callData o) (asked (x.key 1) (x.key 3)) c₁) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 4) (asked (x.key 1) (x.key 3)) (callData o) ∧
      WroteBut c c' d.progId (written x c.slot state o) [x.key 1]

/-- **With the real Core.** If the price that the crank decides is one that Core takes (`CoreWouldTake`: Core's own
`Allowed` of Op 4. This program is not Core itself), the crank succeeds. Nothing is assumed about what Core answers.
ASSUMED about Solana (`CoreAnswers`): a call of the real Core that would succeed does succeed. -/
def SucceedsWithTheRealCore (kind state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind → 2 ≤ ix.size → 5 ≤ ms.length →
    ((ms.take 5).map TxAccMeta.key).Nodup →
  ∀ (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut), Saw x c ms sg ix d.progId →
    Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o →
    CoreWouldTake c d.progId (x.key 4) (x.key 1) (x.key 3) (callData o) →
    CoreAnswers cpi c d.progId (x.key 4) (x.key 1) (x.key 3) (written x c.slot state o) (callData o) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 4) (asked (x.key 1) (x.key 3)) (callData o) ∧
      WroteBut c c' d.progId (written x c.slot state o) [x.key 1]

/-- Every kind of crank succeeds if Core accepts: with each of the four feed formats, and settling. -/
structure EveryKindWorks : Prop where
  custom      : Works FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM)
  pyth        : Works FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2)
  chainlink   : Works FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK)
  switchboard : Works FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD)
  settling    : Works KIND_SETTLING STATE_SETTLING NoQuote

/-- The same with the real Core. -/
structure EveryKindWorksWithTheRealCore : Prop where
  custom      : SucceedsWithTheRealCore FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM)
  pyth        : SucceedsWithTheRealCore FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2)
  chainlink   : SucceedsWithTheRealCore FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK)
  switchboard : SucceedsWithTheRealCore FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD)
  settling    : SucceedsWithTheRealCore KIND_SETTLING STATE_SETTLING NoQuote

/-- There is a chain on which all premises of `SucceedsWithTheRealCore` hold, with Core's program deployed at
account 4. -/
def RealExample (kind state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∃ (d : Deployment) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut),
    d.entrypoint = EwmaOracle.dispatch ∧ Deployed (x.key 4) Percolator.Core.program cpi linked ∧
    CpiPolicyNested d.progId cpi ∧ PinnedUnlinked linked ∧
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg ∧ AgaveTxBounds c ms sg ix ∧
    byteArrayRead ix 0 = 1 ∧ byteArrayRead ix 1 = kind ∧ 2 ≤ ix.size ∧ 5 ≤ ms.length ∧
    ((ms.take 5).map TxAccMeta.key).Nodup ∧ Saw x c ms sg ix d.progId ∧
    Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o ∧
    CoreWouldTake c d.progId (x.key 4) (x.key 1) (x.key 3) (callData o) ∧
    CoreAnswers cpi c d.progId (x.key 4) (x.key 1) (x.key 3) (written x c.slot state o) (callData o)

/-- The premises of `SucceedsWithTheRealCore` hold together, for a crank with a feed and for a settling one. -/
def RealExamples : Prop :=
  RealExample FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) ∧ RealExample KIND_SETTLING STATE_SETTLING NoQuote

end OldEwma.EwmaCrankProgram

namespace OldEwma.EwmaSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open Percolator.Oracle Percolator.OracleAdapter
open OldEwma.EwmaCrankProgram (Quoted see)

/-- A word of the config. -/
def cfgWord (x : Query.Inputs (Fin 4)) (off : UInt64) : UInt64 := byteArrayReadU64 (x.acct 0).data off.toNat

/-- The age limit of the settle feed: `settleMaxAge`, and also `maxFeedAge` when the live feed has
the same format, `kind`. -/
def ageLimit (x : Query.Inputs (Fin 4)) (kind : UInt8) : UInt64 :=
  if kind != byteArrayRead (x.acct 0).data Rec.Oracle.feedKindOff.toNat ||
      cfgWord x Rec.Oracle.settleMaxAgeOff < cfgWord x Rec.Oracle.maxFeedAgeOff
  then cfgWord x Rec.Oracle.settleMaxAgeOff else cfgWord x Rec.Oracle.maxFeedAgeOff

/-- The settle feed is the account fixed at Init, held by the owner fixed at Init. -/
def Pinned (x : Query.Inputs (Fin 4)) (kind : UInt8) : Prop :=
  byteArrayRead (x.acct 0).data Rec.Oracle.settleFeedKindOff.toNat = kind ∧
  x.key 2 = (Key.field 0 Rec.Oracle.settleFeedOff).get x ∧
  (x.acct 2).owner = (Key.field 0 Rec.Oracle.settleFeedOwnerOff).get x

/-- A quote of a format that counts in slots (`kind` is not Pyth) within the age limit, published at
or after expiry. What a feed gives is `EwmaCrankProgram.Quoted`; only a used quote settles. -/
def FeedQuoted (kind : UInt8) (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Quote) : Prop :=
  Pinned x kind ∧
  ∃ s, (see kind (2 : Fin 4) false (.field 0 Rec.Oracle.settleFeedIdOff) ⟨now.slot, now.unixTime⟩).eval x = .ok s ∧
    Quoted false s ⟨now.slot, now.unixTime⟩
      (sinceExpiry (ageLimit x kind) now.slot (cfgWord x Rec.Oracle.expirySlotOff)) q

/-- A Pyth quote within the age limit in seconds, posted at or after expiry. The post slot is chosen
by whoever posts, so the publish time must also be no older than the time since expiry, at three
slots to a second or fewer. -/
def PythQuoted (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Quote) : Prop :=
  let posted := byteArrayReadU64 (x.acct 2).data PythOff.postedSlot.toNat
  let published := byteArrayReadU64 (x.acct 2).data PythOff.publishTime.toNat
  let expiry := cfgWord x Rec.Oracle.expirySlotOff
  Pinned x FEED_PYTH_V2 ∧
  (∃ s, (seePyth (l := 2) (2 : Fin 4) ⟨now.slot, now.unixTime⟩
    ((byteArrayRead (x.acct 0).data Rec.Oracle.flagsOff.toNat &&& FLAG_PIN_SETTLE_FID) != 0)
    (.field 0 Rec.Oracle.settleFeedIdOff)).eval x = .ok s ∧
    Quoted true s ⟨now.slot, now.unixTime⟩ (ageLimit x FEED_PYTH_V2) q) ∧
  expiry ≤ posted ∧
  (now.unixTime < published ∨ now.unixTime - published ≤ (now.slot - expiry) / 3)

/-- **When a settlement is accepted,** in the accounts it is given: the writable config is this
program's, funded, a terminal oracle still live and past its expiry; account 1 and account 3 are the
market and program that it names, the market funded and active. The quote of the settle feed is fresh (`quoted`),
its confidence within `settleMaxConfBps` of the price (with the product in range), and the price
between the lowest and highest settle price. `Settled` says an accepted settlement had all of this,
and `SettleWorks` that with all of this it is accepted. -/
structure Allowed (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop)
    (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow) (q : Quote) : Prop where
  writable : x.writable 0 = true
  owned    : (x.acct 0).owner = x.pid
  funded   : (x.acct 0).lamports ≠ 0
  size     : UInt64.ofNat (x.acct 0).data.size = Rec.Oracle.size
  magic    : byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE
  terminal : byteArrayRead (x.acct 0).data Rec.Oracle.modeOff.toNat = MODE_TERMINAL
  live     : byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = STATE_LIVE
  program  : x.key 3 = (Key.field 0 Rec.Oracle.percProgOff).get x
  market   : x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x
  /-- The market that the oracle was set up for: its DEX and its number, not only its address. -/
  sameMarket : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
    byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat = cfgWord x Rec.Oracle.marketIdOff
  marketOwner  : (x.acct 1).owner = x.key 3
  marketFunded : (x.acct 1).lamports ≠ 0
  marketSize   : UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size
  marketMagic  : byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET
  marketActive : byteArrayRead (x.acct 1).data Percolator.Rec.Market.statusOff.toNat = STATUS_ACTIVE
  expired  : cfgWord x Rec.Oracle.expirySlotOff ≤ now.slot
  feed     : quoted x now q
  fresh    : q.fresh = true
  inRange  : q.price.toNat * (cfgWord x Rec.Oracle.settleMaxConfBpsOff).toNat / 10000 < 2 ^ 64
  narrow   : q.conf.toNat ≤ q.price.toNat * (cfgWord x Rec.Oracle.settleMaxConfBpsOff).toNat / 10000
  low      : cfgWord x Rec.Oracle.minSettlePriceOff ≤ q.price
  high     : q.price ≤ cfgWord x Rec.Oracle.maxSettlePriceOff

/-- **One settlement.** The accounts were `Allowed`. The price is stored,
    and the state becomes terminated if the market is already at it and settling
otherwise. No other account changed and no call was made.

Anybody can send this at any time after expiry, first come first served, with any quote that is from
after expiry and still fresh then. The choice among those is limited only by the age limit of the
config, which the market's creator sets. Nothing is promised about how soon somebody sends it. -/
def Settled (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop)
    (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) : Prop :=
  ∃ (x : Query.Inputs (Fin 4)) (q : Quote), Saw x c ms sg ix pid ∧
    Allowed quoted x ⟨c.slot, c.unixTimestamp⟩ q ∧ calls = [] ∧
    Wrote c c' pid
      [(x.key 0, (Writes.nil
        |>.put Rec.Oracle.settledPriceOff q.price
        |>.put 0 (patchStateWord0 (byteArrayReadU64 (x.acct 0).data 0)
          (if q.price == byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat then STATE_TERMINATED
           else STATE_SETTLING))).words)]

/-- **A settlement that is allowed succeeds.** The instruction `[2, kind]` of the program, with four
different accounts that are `Allowed`, is a step of the chain, and makes no call. So no content of a
feed and no state of the market outside `Allowed` can stop it. -/
def SettleWorks (kind : UInt8)
    (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = kind → 2 ≤ ix.size → 4 ≤ ms.length →
    ((ms.take 4).map TxAccMeta.key).Nodup →
    (∀ x : Query.Inputs (Fin 4), Saw x c ms sg ix d.progId →
      ∃ q, Allowed quoted x ⟨c.slot, c.unixTimestamp⟩ q) →
    ∃ c', EntryStep d c (.ours ms sg ix []) c'

/-- Every successful `[2, kind]` of this `kind` is one settlement. -/
def SettleOfKind (kind : UInt8)
    (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls →
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = kind →
    Settled quoted c c' ms sg ix pid calls

/-- **There is no other settlement.** A successful instruction with first byte 2 names one of the
four kinds; any other second byte, or none, is refused. -/
def OnlyKinds : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = FEED_CUSTOM ∨
      byteArrayRead ix 1 = FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = FEED_CHAINLINK ∨
      byteArrayRead ix 1 = FEED_SWITCHBOARD)

structure SettlePromises : Prop where
  custom      : SettleOfKind FEED_CUSTOM (FeedQuoted FEED_CUSTOM)
  pyth        : SettleOfKind FEED_PYTH_V2 PythQuoted
  chainlink   : SettleOfKind FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK)
  switchboard : SettleOfKind FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD)
  onlyKinds   : OnlyKinds
  customWorks      : SettleWorks FEED_CUSTOM (FeedQuoted FEED_CUSTOM)
  pythWorks        : SettleWorks FEED_PYTH_V2 PythQuoted
  chainlinkWorks   : SettleWorks FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK)
  switchboardWorks : SettleWorks FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD)

end OldEwma.EwmaSettle

namespace OldEwma.EwmaLatch

open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle

/-- The account at `key` is an oracle of the program `pid` that has left the live state, with `price`
as its settle price. -/
def Latched (pid key : Pubkey) (price : UInt64) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead a.data Rec.Oracle.stateOff.toNat ≠ STATE_LIVE ∧
    byteArrayReadU64 a.data Rec.Oracle.settledPriceOff.toNat = price

/-- **A settle price is final.** Once an oracle has left the live state, no history changes its
settle price or makes it live again: not cranks, not further settlements, not other programs, not
the passing of time. -/
def SettlePriceIsFinal : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (price : UInt64),
    HistoryPath (EntryStep d) c history c' →
    Latched d.progId key price c → Latched d.progId key price c'

/-- The account at `key` is an oracle of the program `pid`. -/
def IsOracle (pid key : Pubkey) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE

/-- What Init chose: the oracle's record without the five things that change later. -/
def settings (data : ByteArray) : Percolator.EwmaOracle.Rec.Oracle :=
  { Percolator.EwmaOracle.Rec.Oracle.readBytes data with
    state := 0, ewmaPrice := 0, settledPrice := 0, lastCrankSlot := 0, lastLivePrice := 0 }

/-- **An oracle stays, and its settings never change:** market (address, DEX and number), feeds, limits,
band, mode, bump. -/
def SettingsFixed : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey),
    HistoryPath (EntryStep d) c history c' → IsOracle d.progId key c →
    IsOracle d.progId key c' ∧ settings (c'.acctOrEmpty key).data = settings (c.acctOrEmpty key).data

end OldEwma.EwmaLatch

namespace OldEwma

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle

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

/-- **Unknown instructions are refused.** Empty instruction data or any opcode `≥ 3`
    fails pre-CPI with zero account state change. -/
def EwmaUnknownOpRejects : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler),
    AgaveTxBounds c ms sg ix →
    (ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0) →
    (∃ e t, ewmaDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-- Everything the `EwmaOracle` pages say. -/
@[irreducible] def EwmaOraclePromises : Prop :=
  EwmaInit.InitPromises ∧
  EwmaCrankProgram.CrankProgram ∧
  EwmaCrank.CrankPromises ∧
  EwmaSettle.SettlePromises ∧
  EwmaLatch.SettlePriceIsFinal ∧ EwmaLatch.SettingsFixed ∧
  EwmaUnknownOpRejects

end OldEwma
