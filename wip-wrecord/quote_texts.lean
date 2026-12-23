/-
wip: sentences and Lean text for the two matchers that quote, for the request without kinds (`MatcherRequest`,
trade_promises_v7). NOT compiled. Handlers are written only after the request record is on main.
-/

/-! ## Limit

One ask per market (Core's text: every market once). Orders belong to one market, so asks do not touch each other.
`now` is Solana's clock: the request no longer carries the time.

L1. Each ask is answered by ONE order: of all that can answer it, the one with the best price for the taker
    (lowest when the taker buys, highest when the taker sells); at equal prices the lowest slot. It fills what it
    has, up to the quantity asked. The rest is not taken from a second order.
    WARNING: a small order at the best price gives a small fill, although a bigger order behind it could have filled
    everything. Ask again for the rest.
L2. An order marked "only reduce" trades only against the owner's position in that market (sells when long, buys
    when short), and at most as much as the position: it never opens and never turns it.
    WARNING: the position is what Core writes in the request. The book cannot check it.
L3. Every price is within the band of the request.
    (Proposed, not yet confirmed: Core writes band 10000 when every fill up to the quantity only closes for both.)
L4. WARNING: a stop works only while the mark is beyond its price at the moment somebody asks. Only the order that
    fills is marked as triggered.
L5. If some order can answer each ask, the call succeeds and the answer is good in Core's sense: it carries the
    number asked for, and every quote has a price that is not 0 and a quantity from 1 to the one asked.

An order that is both all-or-nothing and TWAP follows the stricter rule, all-or-nothing.
The flag `ONLY_NORMAL` (was `NOT_IN_RAMP`): not when the price is old and not after a liquidation cut a side. -/

/-- The position is on the other side of the order. -/
def Closes (r : Order) (a : MatcherAsk) : Prop :=
  a.makerSide = (if r.buys ≠ 0 then SIDE_SHORT else SIDE_LONG) ∧ 0 < a.makerContracts

/-- The most order `r` gives to ask `a`. -/
def capFor (r : Order) (a : MatcherAsk) : UInt64 :=
  if r.flags &&& REDUCE_ONLY ≠ 0 then min (cap r) a.makerContracts else cap r

/-- Order `r` can answer ask `a` at price `p`. L1, L2, L3 and L5 use only this. -/
def CanAnswer (now : UInt64) (r : Order) (a : MatcherAsk) (p : Nat) : Prop :=
  r.active ≠ 0 ∧ r.market = a.marketId ∧ r.remaining ≠ 0 ∧ (r.expiry = 0 ∨ now ≤ r.expiry) ∧
  (r.buys ≠ 0) ≠ a.takerBuys ∧
  (r.flags &&& REDUCE_ONLY ≠ 0 → Closes r a) ∧
  (r.flags &&& ONLY_NORMAL ≠ 0 → a.oldPrice = false ∧ a.cut = false) ∧
  (r.flags &&& POST_ONLY ≠ 0 → r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ a.mark else a.mark ≤ r.limit)) ∧
  -- trigger reached and the price of its kind, as today
  Price now r a.mark a.bandBps p ∧ 0 < p ∧ p ≤ MAX_PRICE.toNat ∧
  (p - a.mark.toNat) + (a.mark.toNat - p) ≤ bps a.mark a.bandBps ∧
  -- all-or-nothing is taken whole, and does not fill if the position is smaller
  (r.flags &&& ALL_OR_NOTHING ≠ 0 → cap r ≤ a.qty ∧ capFor r a = cap r) ∧
  -- a TWAP slice is taken whole; with "only reduce" the slice is min(slice, position)
  (r.kind = TWAP → capFor r a ≤ a.qty)

def Better (takerBuys : Bool) (p q : Nat) : Prop := if takerBuys then p < q else q < p

/-- One ask: the best order answers it, and nothing else does. `filled` is unchanged. -/
def Answer (now : UInt64) (s : Orders) (a : MatcherAsk) (q : Quote) (s' : Orders) : Prop :=
  ∃ i < 8, CanAnswer now (s i) a q.price.toNat ∧
    (∀ k < 8, ∀ p, CanAnswer now (s k) a p → ¬ Better a.takerBuys p q.price.toNat ∧ (p = q.price.toNat → i ≤ k)) ∧
    q.qty = min a.qty (capFor (s i) a) ∧ s' = filled now s i q.qty

/-- L5. `d.Allowed` keeps who may call (as today), and asks for: request well formed, 1 to 8 asks, `0 < qty`,
`0 < mark`, and for every ask some slot and price with `CanAnswer`. -/
def FillWorks : Prop := ∀ d : Fill, d.Allowed → d.ok ∧ GoodAnswer d d.book.new

/-! ## PropAmm: the quote

Q1. The call succeeds exactly when: the context is writable, this program's, set up and not paused; the request is
    well formed with 1 to 8 asks; every ask has quantity > 0, 0 < mark <= MAX_PRICE, a market on the list and a price
    that is not old; no price of the answer would be above MAX_PRICE. The other sums cannot overflow: the settings
    are refused if fill limit times impact plus half-spread does not fit in u64.
    WARNING: a market that winds down or has no young price gets no quote, so this maker cannot get out through this
    matcher there.
Q2. Each quantity is the asked one, cut to your fill limit. Never 0.
Q3. A buyer pays at least the mark, a seller gets at most the mark, within the market's band, never below 1.
    WARNING: the mark is the one in the request. This matcher does not check it; Core sends its own.
Q4. The distance from the mark is your half-spread plus quantity times impact, cut at the band. With asks on both
    sides the half-spread (not the impact) is reduced: by half on the smaller side by value at the mark, and on the
    bigger side in proportion smaller/bigger, rounded down.
    WARNING: the discount is for asks on both sides, also in different markets; you can end up long one and short
    another. A half-spread of 0 gives no discount.
Q5. A success writes the whole answer: the request's number and one quote for every ask. Old quotes in unused slots
    are not part of it (Core reads only as many as it asked, and overwrites them on its next call). Nothing else of the
    context changes, no other account, no calls. Anybody may ask.
Q6. There is a quote that works, and its answer is good in Core's sense (`GoodAnswer`).

Not used from the request: `cut`, the maker's position. The settings' op (`UpdatePropAmm`) is proved already. -/

def quoted (c : Context) (asks : List MatcherAsk) (j : Nat) (a : MatcherAsk) : Quote :=
  let qty := min a.qty c.maxFillQty
  let half := halfFor c.halfSpreadBps asks a.takerBuys
  let bps := min (half.toNat + qty.toNat * c.impactBps.toNat / POS_SCALE.toNat) a.bandBps.toNat
  let delta := a.mark.toNat * bps / 10000
  let price := if a.takerBuys then a.mark.toNat + delta else max 1 (a.mark.toNat - delta)
  ⟨UInt64.ofNat price, qty⟩

/-- `value side` is the sum of `min qty maxFill * mark` over the asks of that side. -/
def halfFor (h : UInt64) (asks : List MatcherAsk) (takerBuys : Bool) : UInt64 :=
  let mine := value asks takerBuys
  let other := value asks (!takerBuys)
  if mine = 0 ∨ other = 0 then h
  else
    let off := h.toNat / 2
    h - UInt64.ofNat (if mine ≤ other then off else off * other / mine)
