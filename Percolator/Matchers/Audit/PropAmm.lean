import LeanSVM.Math
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Svm.AccountsMacro
import Percolator.PropAmm

/-!
# The PropAMM

A liquidity provider's context holds the settings that its quotes are computed from.

`InitPropAmm`, accounts `context, owner`, instruction `[0, paused, n, _, halfSpreadBps, impactBps, maxFillQty,
market_0 .. market_7]`: sets a fresh context up.

`UpdatePropAmm`, accounts `context, owner`, instruction `[1, paused, _, _, halfSpreadBps, impactBps, maxFillQty]`:

1. It succeeds exactly when the context's owner signs, the settings are acceptable and the account is a context.
2. It changes only those four settings. The owner, the market list and the answers never change.

Over any history:

3. A context stays a context with the same owner and the same list of markets, whatever this program and others do.
-/

set_option autoImplicit false

namespace Percolator.PropAmm.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.PropAmm

def view (data : ByteArray) : Context := Context.readBytesAt data 0

/-- The account is a context of this program. -/
def IsContext (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid 272 Context.marker

/-! ## Setting a context up (op 0): the context and the account that becomes its owner sign.

The prices a context quotes are its owner's. Whoever binds a context to their portfolio accepts them, including later
changes: the context itself names no portfolio. -/

accounts InitAcc := context, owner

svm_call Init accounts InitAcc entry entry opcode 0

def Init.paused (d : Init) : UInt8 := byteArrayRead d.ix 1
def Init.count (d : Init) : UInt8 := byteArrayRead d.ix 2
def Init.halfSpread (d : Init) : UInt64 := byteArrayReadU64 d.ix 4
def Init.impact (d : Init) : UInt64 := byteArrayReadU64 d.ix 12
def Init.maxFill (d : Init) : UInt64 := byteArrayReadU64 d.ix 20
/-- Market slot `i` of the instruction. -/
def Init.market (d : Init) (i : Nat) : UInt64 := byteArrayReadU64 d.ix (28 + 8 * i)

def Init.Allowed (d : Init) : Prop :=
  d.metas.length = InitAcc.count ∧ d.Distinct ∧ 92 ≤ d.ix.size ∧
  d.context.signed ∧ d.context.writable ∧ IsRecord d.context.old d.pid 272 0 ∧ d.owner.signed ∧
  d.paused ≤ 1 ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧ d.halfSpread ≤ BPS_DEN ∧ d.impact ≤ BPS_DEN ∧ 0 < d.maxFill ∧
  d.maxFill.toNat * d.impact.toNat + d.halfSpread.toNat < 2 ^ 64 ∧
  -- exactly the first `count` market numbers are not zero
  ∀ i < 8, i < d.count.toNat ↔ d.market i ≠ 0

/-- The whole context: the settings of the instruction, the owner, no quotes. -/
def Init.Effect (d : Init) : Prop :=
  let new := d.context.new.data
  byteArrayReadU32 new 0 = Context.marker ∧
  view new = { status := 0, seq := 0, owner := d.owner.key, halfSpreadBps := d.halfSpread, impactBps := d.impact,
               maxFillQty := d.maxFill, paused := d.paused, allowedCount := d.count, unused1 := 0, unused2 := 0,
               unused3 := 0, market0 := d.market 0, market1 := d.market 1, market2 := d.market 2,
               market3 := d.market 3, market4 := d.market 4, market5 := d.market 5, market6 := d.market 6,
               market7 := d.market 7 } ∧
  ∀ i < 16, byteArrayReadU64 new (16 + 8 * i) = 0

def InitExactlyWhenAllowed : Prop := Init.ExactlyThisManyAccounts ∧ ∀ d : Init, d.ok ↔ d.Allowed

/-- A success writes the context, changes no other account and calls no program. -/
def InitEffect : Prop := ∀ d : Init, d.ok →
  d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- There is a context that can be set up. -/
def SomeInitSucceeds : Prop := ∃ d : Init, d.ok

/-- There are three calls. -/
def OnlyThreeCalls : Prop := ∀ (op : UInt8) (d : Attempt entry op 0), 3 ≤ op.toNat → ¬ d.ok

accounts UpdateAcc := context, owner

svm_call Update accounts UpdateAcc entry entry opcode 1

def Update.paused (d : Update) : UInt8 := byteArrayRead d.ix 1
def Update.halfSpread (d : Update) : UInt64 := byteArrayReadU64 d.ix 4
def Update.impact (d : Update) : UInt64 := byteArrayReadU64 d.ix 12
def Update.maxFill (d : Update) : UInt64 := byteArrayReadU64 d.ix 20

def Update.Allowed (d : Update) : Prop :=
  d.metas.length = UpdateAcc.count ∧ d.Distinct ∧ 28 ≤ d.ix.size ∧
  d.context.writable ∧ IsContext d.context.old d.pid ∧
  d.owner.signed ∧ (view d.context.old.data).owner = d.owner.key ∧
  d.paused ≤ 1 ∧ d.halfSpread ≤ BPS_DEN ∧ d.impact ≤ BPS_DEN ∧ 0 < d.maxFill ∧
  -- a quote can never overflow: the fill limit times the impact, plus the half-spread, fits in 64 bits
  d.maxFill.toNat * d.impact.toNat + d.halfSpread.toNat < 2 ^ 64

def Update.Effect (d : Update) : Prop :=
  let old := d.context.old.data
  let new := d.context.new.data
  byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∧
  view new = { view old with
               paused := d.paused, halfSpreadBps := d.halfSpread, impactBps := d.impact, maxFillQty := d.maxFill } ∧
  (∀ i < 16, byteArrayReadU64 new (16 + 8 * i) = byteArrayReadU64 old (16 + 8 * i))

/-! ### The sentences -/

/-- Success means allowed, and allowed means success. -/
def UpdateExactlyWhenAllowed : Prop := Update.ExactlyThisManyAccounts ∧ ∀ d : Update, d.ok ↔ d.Allowed

/-- A successful update changes the four settings and nothing else, on any account. -/
def UpdateEffect : Prop := ∀ d : Update, d.ok →
  d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- After an update the numbers are ones the quote takes: the fill limit is above 0, the half-spread at most 100%
and no quote can overflow. An update does not change how many markets are listed; the quote also refuses a count above
8, and lists nothing with 0. A paused context refuses; the owner chose that. -/
def UpdateLeavesQuotable : Prop := ∀ d : Update, d.ok →
  let new := view d.context.new.data
  0 < new.maxFillQty ∧ new.halfSpreadBps ≤ BPS_DEN ∧
    new.maxFillQty.toNat * new.impactBps.toNat + new.halfSpreadBps.toNat < 2 ^ 64 ∧
    new.allowedCount = (view d.context.old.data).allowedCount

/-- There is an update that works. -/
def SomeUpdateSucceeds : Prop := ∃ d : Update, d.ok

/-! ## The quote (op 2): anybody may ask. Core passes the context, the maker's portfolio and the instructions
account; the last two are not read. -/

accounts QuoteAcc := context, maker, instructions

svm_call Quote accounts QuoteAcc entry entry opcode 2

/-- The number of asks and the request's number; ask `j` is `MatcherRequest.row`. -/
def Quote.count (d : Quote) : Nat := (byteArrayRead d.ix MatcherHead.count.toNat).toNat
def Quote.number (d : Quote) : UInt64 := byteArrayReadU64 d.ix MatcherHead.number.toNat
def Quote.ask (d : Quote) (j : Nat) : MatcherRow := MatcherRequest.row d.ix j

def Quote.settings (d : Quote) : Context := view d.context.old.data

/-- The market is on the context's list. -/
def Quote.Listed (d : Quote) (market : UInt64) : Prop :=
  ∃ k < d.settings.allowedCount.toNat, byteArrayReadU64 d.context.old.data (208 + 8 * k) = market

/-- What the quote gives of an ask: the asked quantity, cut to the fill limit. -/
def Quote.filled (d : Quote) (a : MatcherRow) : UInt64 := min a.qty d.settings.maxFillQty

/-- The value at the mark of the asks of one side. -/
def Quote.value (d : Quote) (side : UInt8 → Bool) : Nat :=
  (((List.range d.count).map fun j =>
    if side (d.ask j).takerBuys then (d.filled (d.ask j)).toNat * (d.ask j).mark.toNat else 0)).sum

/-- The half-spread for ask `a`. With asks on both sides it is reduced: by half on the smaller side by value, and on
the bigger side in proportion smaller / bigger, rounded down. The sides may be in different markets.
WARNING: the discount is for asks on both sides, also in different markets; you can end up long one and short
another. It never touches the impact, and a half-spread of 0 gives no discount. -/
def Quote.half (d : Quote) (a : MatcherRow) : Nat :=
  let h := d.settings.halfSpreadBps.toNat
  let mine := d.value (· == a.takerBuys)
  let other := d.value (fun s => !(s == a.takerBuys))
  if mine = 0 ∨ other = 0 then h
  else h - (if mine ≤ other then h / 2 else h / 2 * other / mine)

/-- Quantity times impact, in basis points. -/
def Quote.impact (d : Quote) (a : MatcherRow) : Nat := (d.filled a).toNat * d.settings.impactBps.toNat / POS_SCALE.toNat

/-- How far the price is from the mark: half-spread and impact, at most the band of the request. -/
def Quote.distance (d : Quote) (a : MatcherRow) : Nat :=
  a.mark.toNat * min (d.half a + d.impact a) a.bandBps.toNat / BPS_DEN.toNat

/-- A buyer pays the mark and the distance; a seller gets the mark less the distance, never less than 1.
WARNING: the mark is the one in the request. This matcher does not check it; Core sends its own. -/
def Quote.price (d : Quote) (a : MatcherRow) : Nat :=
  if a.takerBuys ≠ 0 then a.mark.toNat + d.distance a else max 1 (a.mark.toNat - d.distance a)

/-- The ask can be answered. -/
def Quote.Answerable (d : Quote) (a : MatcherRow) : Prop :=
  a.oldPrice = 0 ∧ a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.bandBps ≤ BPS_DEN ∧
  d.Listed a.marketId ∧ d.price a ≤ MAX_PRICE.toNat

def Quote.Allowed (d : Quote) : Prop :=
  d.metas.length = QuoteAcc.count ∧ d.Distinct ∧ 64 ≤ d.ix.size ∧ d.context.writable ∧
  IsContext d.context.old d.pid ∧ d.settings.paused = 0 ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧
  0 < d.settings.maxFillQty ∧ d.settings.allowedCount.toNat ≤ 8 ∧ d.settings.halfSpreadBps ≤ BPS_DEN ∧
  -- so a quote can never overflow: `UpdatePropAmm` accepts no other settings
  d.settings.maxFillQty.toNat * d.settings.impactBps.toNat + d.settings.halfSpreadBps.toNat < 2 ^ 64 ∧
  ∀ j < d.count, d.Answerable (d.ask j)

/-- Price and quantity of quote `j` in a context's data. -/
def quotePrice (data : ByteArray) (j : Nat) : UInt64 := byteArrayReadU64 data (16 + 16 * j)
def quoteQty (data : ByteArray) (j : Nat) : UInt64 := byteArrayReadU64 data (24 + 16 * j)

/-- A success writes the request's number and one quote for every ask; the settings and the list stay. Quotes of an
earlier, longer call stay in the other slots; they are not part of this answer. -/
def Quote.Effect (d : Quote) : Prop :=
  let old := d.context.old.data
  let new := d.context.new.data
  byteArrayReadU32 new 0 = Context.marker ∧ (view new).status = 0 ∧ (view new).seq = d.number ∧
  (∀ j < d.count, (quotePrice new j).toNat = d.price (d.ask j) ∧ quoteQty new j = d.filled (d.ask j)) ∧
  (∀ j < 8, d.count ≤ j → quotePrice new j = quotePrice old j ∧ quoteQty new j = quoteQty old j) ∧
  ∀ i < 16, byteArrayReadU64 new (144 + 8 * i) = byteArrayReadU64 old (144 + 8 * i)

/-- The quote succeeds exactly when allowed. Anybody may ask.
WARNING: a market that winds down or has no young price gets no quote, so this maker cannot get out through this
matcher there. -/
def QuoteExactlyWhenAllowed : Prop := Quote.ExactlyThisManyAccounts ∧ ∀ d : Quote, d.ok ↔ d.Allowed

/-- A success writes the whole answer into the context, changes no other account and calls no program. Quotes left
over in unused slots cannot hurt: Core reads only as many as it asked for, and its next call writes them anew. -/
def QuoteEffect : Prop :=
  ∀ d : Quote, d.ok → d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- Every quote of a success is a price that is not 0, at the mark or worse for the taker, within the band of the
request, and a quantity from 1 to the one asked. -/
def QuoteGood : Prop := ∀ d : Quote, d.ok → ∀ j < d.count,
  let a := d.ask j
  let price := quotePrice d.context.new.data j
  let qty := quoteQty d.context.new.data j
  0 < price ∧ price ≤ MAX_PRICE ∧ (a.takerBuys ≠ 0 → a.mark ≤ price) ∧ (a.takerBuys = 0 → price ≤ a.mark) ∧
    (price.toNat - a.mark.toNat) + (a.mark.toNat - price.toNat) ≤ a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat ∧
    0 < qty ∧ qty ≤ a.qty

/-- A success leaves an answer that is good in the request's sense (`MatcherRequest.GoodAnswer`). -/
def QuoteGoodAnswer : Prop := ∀ d : Quote, d.ok →
  MatcherRequest.GoodAnswer d.context.new.data d.number d.count d.ask

/-- There is a quote that works. -/
def SomeQuoteSucceeds : Prop := ∃ d : Quote, d.ok

/-! ## Over any history -/

/-- A context stays a context, of the same owner and with the same list of markets: the count and all eight places. -/
def OwnerStays : Prop := ∀ (dep : Deployment) (c c' : Chain) history, dep.entrypoint = entry →
  HistoryPath (EntryStep dep) c history c' → ∀ k : Pubkey, IsContext (c.acctOrEmpty k) dep.progId →
  let old := (c.acctOrEmpty k).data
  let new := (c'.acctOrEmpty k).data
  IsContext (c'.acctOrEmpty k) dep.progId ∧ (view new).owner = (view old).owner ∧
    (view new).allowedCount = (view old).allowedCount ∧
    ∀ i < 8, byteArrayReadU64 new (208 + 8 * i) = byteArrayReadU64 old (208 + 8 * i)

end Percolator.PropAmm.Audit
