import Percolator.Records

/-!
# Funding

Core computes funding itself; the price key sends only the price. The **premium** of a market says how far people
trade from the mark: above it longs pay, below it shorts pay. Every trade that opens or hands over contracts moves it
(`Trade` sentence 8), and a price update charges it (`Cranks`, Op 4). A premium of the whole market for 72,000 slots is
charged as such: 1% of premium is 1% of the mark in 72,000 slots, and in proportion for fewer. Example: the premium is
0.1%, as when people keep trading 0.1% above the mark. Then somebody who is long $10,000 pays $10 in 72,000 slots to the
shorts. Funding is counted in slots: how long 72,000 slots are depends on how fast Solana runs.

So who sends price updates, and how often, does not change what is owed: what a premium adds up to is counted from the
slot of its trade, slot by slot, and an update only writes down what it charged.

Two numbers of the market are in the second half of `fundingCfg`: the funding cap, in basis points per 72,000 slots, and
the fade, in slots. The premium loses the same amount in every slot: the largest premium is gone after the fade. With a
fade of 0 it never ends: the last trade sets the rate until the next one.

A market without a funding cap, or without a trading fee, has no funding.

A market that winds down gets no price update any more: what is not charged yet is dropped, for both sides.

The most that funding can cost over any time, with whatever trades and updates: `Headline` 4j,
`FundingUnderTheCap`.

WARNING: funding that is not yet charged is paid by whoever holds when a price update charges it, not by who held while
the premium stood. Who closes before the update pays nothing. If you open now by a trade, you pay at most what the cap
charges in `maxStaleness` slots for the time before you: with a cap of 5 bps and a `maxStaleness` of 9,000 slots, $0.63
on a position of $10,000. The cap here is the funding cap or `maxMoveBps`, whichever is less.

For this a trade is refused that gives contracts, new or handed over, to the side that pays while more than that is
waiting (`TradeText.Fill.Fits`). That takes more than `maxStaleness` slots of premium that found no room: every price
update moved the price as far as it may, or nearly, or none came. The first update that leaves room ends it. While it
lasts, no new contract can be opened. A position of the paying side can be closed only against somebody who closes a
position of the other side, not handed to somebody else.

WARNING: a takeover is not refused. Who takes a position over can pay for up to 720,000 slots more than that.

WARNING: somebody can move the premium by trading with themself. Only the trading fee deters it, and whoever receives
the fees pays nothing. Look at who that is, at the cap and at the fade (`CreateMarket`, "Before you use somebody's
market").
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Funding
open LeanSVM Percolator

/-- A premium and what is owed are stored above `PREM_ZERO`. -/
def premium (m : Rec.Market) : Int := (m.premiumEwma.toNat : Int) - PREM_ZERO.toNat
/-- Owed and not yet charged, in premium-slots: one part of `PREM_FULL` for one slot. Above 0 the longs pay. -/
def owed (m : Rec.Market) : Int := (m.fundingOwed.toNat : Int) - PREM_ZERO.toNat
def capBps (m : Rec.Market) : Nat := ((m.fundingCfg >>> 32) &&& 0xFFFF).toNat
def fadeSlots (m : Rec.Market) : Nat := ((m.fundingCfg >>> 48) &&& 0xFFFF).toNat
/-- The largest premium of a market: its `maxMoveBps` or its funding cap, whichever is less. -/
def top (m : Rec.Market) : Nat := min m.maxMoveBps.toNat (capBps m) * (PREM_FULL.toNat / 10000)
/-- What the premium loses in a slot. -/
def speed (m : Rec.Market) : Nat := if fadeSlots m = 0 then 0 else top m / fadeSlots m
/-- The size of the premium `i` slots after the trade that set it. -/
def size (m : Rec.Market) (i : Nat) : Nat := (premium m).natAbs - speed m * i
/-- The premium as it is at `slot`. -/
def premiumAt (m : Rec.Market) (slot : Nat) : Int := (premium m).sign * size m (slot - m.premiumSlot.toNat)
/-- A price update counts at most ten times 72,000 slots since the last one. -/
def counted (m : Rec.Market) (slot : Nat) : Nat :=
  m.lastOracleSlot.toNat + min (slot - m.lastOracleSlot.toNat) (SLOTS_PER_8H.toNat * 10)
/-- What is owed at `slot`: what was written down, and the premium of every slot since then. "Then" is the later of the
    last price update and the trade that set the premium. -/
def owedAt (m : Rec.Market) (slot : Nat) : Int :=
  let from' := max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat
  let to := counted m slot - m.premiumSlot.toNat
  owed m + (premium m).sign * ((List.range' from' (to - from')).map (size m)).sum

end Percolator.Core.Audit.Funding
