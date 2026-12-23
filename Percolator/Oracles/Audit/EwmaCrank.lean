import Percolator.Oracle.Impl.EwmaDsl

/-!
# Percolator.Oracles.Audit.EwmaCrank

What one `EwmaOracle` crank does to the price. `crankPlan` is the price decision the program
runs; `.eval` is its result as a plain function. Each sentence speaks about an accepted result.
A crank that `crankPlan` refuses makes no call into Core and changes nothing.

`mark` is the market's current mark price and `allowed` the largest step of one crank:
`mark * maxMove / 10000`, with `maxMove` halved one slot after the last update.
`slot - lastSlot` and `lastLive - d` stop at zero. All divisions round down.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaCrank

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

/-- A step to `target`: straight there in an empty market and for the first price of a market
(`mark = 0`), otherwise one step towards it. -/
def Steps (i : CrankIn) (target next : UInt64) : Prop :=
  next.toNat = if i.mkt.empty = true ∨ i.mkt.mark = 0 then target.toNat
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
price was already updated in this slot. -/
def Refusals : Prop :=
  ∀ i o, (crankPlan i).eval = .ok o →
    (i.mkt.mark = 0 ∨ BPS_DEN ≤ i.mkt.mark) ∧ i.mkt.mark ≤ MAX_PRICE ∧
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

end Percolator.Oracles.Audit.EwmaCrank
