import Percolator.Oracle.Impl.EwmaInitPlan

/-!
# Percolator.Oracles.Audit.EwmaInit

Which choices `InitEwmaOracle` accepts for a market.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaInit

open LeanSVM Percolator Percolator.EwmaOracle Percolator.OracleAdapter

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

/-- **The after-hours band** (#385) is not zero and satisfies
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

structure InitPromises : Prop where
  crankable : Crankable
  band : Band
  ages : Ages

end Percolator.Oracles.Audit.EwmaInit
