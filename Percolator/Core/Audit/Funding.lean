import Percolator.Records
import Percolator.Core.Audit.Accounts

/-!
# Funding

**You pay funding only for the time you hold the position.** Time is counted from the opening to the closing, in
seconds of Solana's clock.

Core computes funding itself; the price key sends only the price. The **premium** of a market says how far people trade
from the mark: above it longs pay, below it shorts pay. Every trade that opens or hands over contracts moves it (`Trade`
sentence 8). What a premium of the whole market adds up to in eight hours is charged as such: 1% of premium is 1% of the
mark in eight hours, and in proportion for a shorter time. Example: the premium is 0.1%, as when people keep trading
0.1% above the mark. Then somebody who is long $10,000 pays $10 in eight hours to the shorts.

**When it is charged.** Every call that settles or changes a position charges first what has added up so far: a
refresh, a trade, a takeover, closing a broke position, a withdrawal. So does a price update. What a position is opened
after is not its to pay, and what added up before it is closed is. In one transaction only the first such call has
something to charge, so two refreshes and a takeover still go together.

**What is never charged.** One such call charges at most what is left of one price step (`maxMoveBps`): a price update
what its move leaves, another call the whole step. What does not fit is dropped, for both sides, and never charged
later. That happens when a price move used the whole step, or after many hours in which nobody called.

Two numbers of the market are in the second half of `fundingCfg`: the funding cap, in basis points per eight hours, and
the fade, in seconds. The premium loses the same amount in every second: the largest premium is gone after the fade.
With a fade of 0 it never ends: the last trade sets the rate until the next one.

A market without a funding cap, or without a trading fee, has no funding.

A market that winds down gets no price update any more: what is not charged yet is dropped, for both sides.

The most that funding can cost over any time, with whatever trades and updates: `Headline` 4j,
`FundingUnderTheCap`.

**Solana's clock.** It is what validators agree on, in whole seconds. It is near real time and not exact. It can stand
still while blocks go by, and it can jump ahead, for example after the network stopped. Two calls in the same second
have no funding between them. After a jump, one call still charges at most one price step, and the rest is dropped.

WARNING: a remainder is kept that is too small to charge: less than one step of the index, a ten-billionth of a dollar
per coin. Whoever holds the position when it fills up pays it.

WARNING: the premium that stands when you open was set by trades before you. You pay it from your opening on, however
it was set.

WARNING: somebody can move the premium by trading with themself. Only the trading fee deters it, and whoever receives
the fees pays nothing. Look at who that is, at the cap and at the fade (`CreateMarket`, "Before you use somebody's
market").
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Funding
open LeanSVM Percolator

/-- A premium and what is owed are stored above `PREM_ZERO`. -/
def premium (m : Rec.Market) : Int := (m.premiumEwma.toNat : Int) - PREM_ZERO.toNat
/-- Added up and too small to charge yet, in premium-seconds: one part of `PREM_FULL` for one second. Above 0 the longs
    pay. -/
def owed (m : Rec.Market) : Int := (m.fundingOwed.toNat : Int) - PREM_ZERO.toNat
def capBps (m : Rec.Market) : Nat := ((m.fundingCfg >>> 32) &&& 0xFFFF).toNat
def fadeSeconds (m : Rec.Market) : Nat := ((m.fundingCfg >>> 48) &&& 0xFFFF).toNat
/-- The largest premium of a market: its `maxMoveBps` or its funding cap, whichever is less. -/
def top (m : Rec.Market) : Nat := min m.maxMoveBps.toNat (capBps m) * (PREM_FULL.toNat / 10000)
/-- What the premium loses in a second. -/
def speed (m : Rec.Market) : Nat := if fadeSeconds m = 0 then 0 else top m / fadeSeconds m
/-- The size of the premium `i` seconds after `premiumTime`. -/
def size (m : Rec.Market) (i : Nat) : Nat := (premium m).natAbs - speed m * i
/-- The premium as it is at the time `now`. -/
def premiumAt (m : Rec.Market) (now : Nat) : Int := (premium m).sign * size m (now - m.premiumTime.toNat)
/-- The seconds that one call counts: since the last one that charged, and at most ten times eight hours. A clock that
    shows an earlier time counts nothing. -/
def seconds (m : Rec.Market) (now : Nat) : Nat := min (now - m.premiumTime.toNat) (SECONDS_PER_8H.toNat * 10)
/-- What has added up at `now`: the remainder, and the premium of every second since. -/
def owedAt (m : Rec.Market) (now : Nat) : Int :=
  owed m + (premium m).sign * ((List.range (seconds m now)).map (size m)).sum

/-- Nobody holds anything. -/
def empty (m : Rec.Market) : Prop := m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.holdersLong = 0 ∧ m.holdersShort = 0
instance (m : Rec.Market) : Decidable (empty m) := by unfold empty; infer_instance
/-- Premium-seconds for one index unit, times the mark. -/
def perUnit : Nat := PREM_FULL.toNat * SECONDS_PER_8H.toNat / K_SCALE.toNat
/-- One whole price step, in index units: the most that a call other than a price update charges. -/
def step (m : Rec.Market) : Nat := m.markPrice.toNat * m.maxMoveBps.toNat / 10000 * K_SCALE.toNat
/-- **The market `c` is the market `m` with its funding charged at the time `now`.** A trade, a takeover and closing a
broke position do this to every market whose positions they change, before they change them. All they promise about
`before` is meant for `c`. A side moves as at a price update (`Cranks`, `Price.exact`). -/
def Charged (m c : Rec.Market) (now : UInt64) : Prop :=
  let due : Nat := if empty m then 0 else (owedAt m now.toNat).natAbs * m.markPrice.toNat / perUnit
  let funding := min due (step m)
  let longPays : Bool := decide (0 ≤ owedAt m now.toNat)
  let side (pays : Bool) (factor k rem : UInt64) : Int :=
    (FACTOR_ONE * k.toNat + rem.toNat : Nat) + (if pays then -1 else 1) * (factor.toNat * funding : Nat)
  let rest : Int := if empty m ∨ step m < due then 0 else
    (owedAt m now.toNat).sign * ((owedAt m now.toNat).natAbs - (funding * perUnit + m.markPrice.toNat - 1) /
      m.markPrice.toNat : Nat)
  (c.kLong.toNat : Int) = side longPays m.factorLong m.kLong m.remLong / FACTOR_ONE ∧
  (c.remLong.toNat : Int) = side longPays m.factorLong m.kLong m.remLong % FACTOR_ONE ∧
  (c.kShort.toNat : Int) = side (!longPays) m.factorShort m.kShort m.remShort / FACTOR_ONE ∧
  (c.remShort.toNat : Int) = side (!longPays) m.factorShort m.kShort m.remShort % FACTOR_ONE ∧
  owed c = rest ∧ premium c = premiumAt m now.toNat ∧ c.premiumTime = max m.premiumTime now ∧
  c = { m with kLong := c.kLong, kShort := c.kShort, remLong := c.remLong, remShort := c.remShort,
               fundingOwed := c.fundingOwed, premiumEwma := c.premiumEwma, premiumTime := c.premiumTime }

end Percolator.Core.Audit.Funding
