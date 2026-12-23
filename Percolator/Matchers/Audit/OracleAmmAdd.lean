import Percolator.Matchers.Impl.OracleAmmAddPlan

/-!
# Percolator.Matchers.Audit.OracleAmmAdd

**A usable context has exactly the number of markets it was created for, each passed the checks,
none ever added, removed or changed.** About `create` and `add`; a context that is not yet usable
quotes nothing.

The handler has to check what is not in these facts: the market and adapter accounts have the right
owner, size and tag, and the adapter's address is the market's oracle authority. That no other
operation writes a slot's `Slot` words is not stated here.
-/

set_option autoImplicit false

namespace Percolator.Matchers.Audit.OracleAmmAdd

open LeanSVM Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher.Plan

/-- The slot holds a market that passed the checks, with the values read from it then. -/
def Checked (c : Build) (s : Slot) : Prop :=
  ∃ a m ad f, limitsOk a = true ∧ marketOk c a m = true ∧ adapterOk c a m ad f = true ∧
    s = slotOf a m ad f

/-- Contexts that `create` and `add` can produce. -/
inductive Reached : Build → Prop
  | created {n p d c} : create n p d = some c → Reached c
  | added {c a m ad f c'} : Reached c → add c a m ad f = some c' → Reached c'

structure AddPromises : Prop where
  /-- A usable context has exactly the declared number of markets, one to eight, ids all
  different. -/
  complete : ∀ c, Reached c → c.usable = true →
    c.markets.length = c.declared.toNat ∧ 1 ≤ c.markets.length ∧ c.markets.length ≤ 8 ∧
      (c.markets.map (·.marketId)).Nodup
  /-- Every market in any context passed the checks. -/
  checked  : ∀ c, Reached c → ∀ s ∈ c.markets, Checked c s
  /-- Not usable yet means markets are missing. -/
  missing  : ∀ c, Reached c → c.usable = false → c.markets.length < c.declared.toNat
  /-- A usable context takes no further market. -/
  closed   : ∀ c a m ad f, c.usable = true → add c a m ad f = none
  /-- An add appends one slot and leaves everything else as it was. -/
  appends  : ∀ c a m ad f c', add c a m ad f = some c' →
    c'.declared = c.declared ∧ c'.percProg = c.percProg ∧ c'.dex = c.dex ∧
      ∃ s, c'.markets = c.markets ++ [s] ∧ s.marketId = a.marketId

/-- **Only plain adapters.** An added market's adapter is this market's, reports the pinned feed
itself (no quote side, no after-hours, no smoothing) and is not on a custom feed. So its price is a
published one, the market's mark moves to the feed and to nothing else. The adapter's account key is
`(slotOf a m ad f).adapter`, so a later reader of the context can require that very account. -/
def PlainOnly : Prop :=
  ∀ c a m ad f c', add c a m ad f = some c' →
    ad.flags &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH) = 0 ∧ ad.alpha = 0 ∧
    ad.feedType = a.feedType ∧ a.feedType ≠ FEED_CUSTOM ∧ ad.market = m.key ∧
    f.key = ad.feedAccount

end Percolator.Matchers.Audit.OracleAmmAdd
