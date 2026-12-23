import LeanSVM.Math
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Svm.AccountsMacro
import Percolator.PropAmm

/-!
# The PropAMM (`percolator-lean#278`)

A liquidity provider's context holds the settings that its quotes are computed from.

`UpdatePropAmm`, accounts `context, owner`, instruction `[1, paused, _, _, halfSpreadBps, impactBps, maxFillQty]`:

1. It succeeds exactly when the context's owner signs, the settings are acceptable and the account is a context.
2. It changes only those four settings. The owner, the market list and the answers never change.
-/

set_option autoImplicit false

namespace Percolator.PropAmm.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.PropAmm

def view (data : ByteArray) : Context := Context.readBytesAt data 0

/-- The account is a context of this program. -/
def IsContext (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid 272 Context.marker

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

/-- There is an update that works. -/
def UpdateWorks : Prop := ∃ d : Update, d.ok

/-! ## The quote (op 2): anybody may ask; the context is the only account -/

accounts QuoteAcc := context

svm_call Quote accounts QuoteAcc entry entry opcode 2

/-- One market of the request (`MatcherRequest`), as the data holds it. -/
structure Ask where
  (takerBuys oldPrice : UInt8)
  (market qty mark band : UInt64)

def Quote.count (d : Quote) : Nat := (byteArrayRead d.ix 1).toNat
def Quote.number (d : Quote) : UInt64 := byteArrayReadU64 d.ix 8
def Quote.ask (d : Quote) (j : Nat) : Ask :=
  ⟨byteArrayRead d.ix (16 + 48 * j), byteArrayRead d.ix (16 + 48 * j + 1), byteArrayReadU64 d.ix (16 + 48 * j + 8),
    byteArrayReadU64 d.ix (16 + 48 * j + 16), byteArrayReadU64 d.ix (16 + 48 * j + 24),
    byteArrayReadU64 d.ix (16 + 48 * j + 32)⟩

def Quote.settings (d : Quote) : Context := view d.context.old.data

/-- The market is on the context's list. -/
def Quote.Listed (d : Quote) (market : UInt64) : Prop :=
  ∃ k < d.settings.allowedCount.toNat, byteArrayReadU64 d.context.old.data (208 + 8 * k) = market

/-- What the quote gives of an ask: the asked quantity, cut to the fill limit. -/
def Quote.filled (d : Quote) (a : Ask) : UInt64 := min a.qty d.settings.maxFillQty

/-- The value at the mark of the asks of one side. -/
def Quote.value (d : Quote) (side : UInt8 → Bool) : Nat :=
  (((List.range d.count).map fun j =>
    if side (d.ask j).takerBuys then (d.filled (d.ask j)).toNat * (d.ask j).mark.toNat else 0)).sum

/-- The half-spread for ask `a`. With asks on both sides it is reduced: by half on the smaller side by value, and on
the bigger side in proportion smaller / bigger, rounded down. The sides may be in different markets. -/
def Quote.half (d : Quote) (a : Ask) : Nat :=
  let h := d.settings.halfSpreadBps.toNat
  let mine := d.value (· == a.takerBuys)
  let other := d.value (fun s => !(s == a.takerBuys))
  if mine = 0 ∨ other = 0 then h
  else h - (if mine ≤ other then h / 2 else h / 2 * other / mine)

/-- Quantity times impact, in basis points. -/
def Quote.impact (d : Quote) (a : Ask) : Nat := (d.filled a).toNat * d.settings.impactBps.toNat / POS_SCALE.toNat

/-- How far the price is from the mark: half-spread and impact, at most the band of the request. -/
def Quote.distance (d : Quote) (a : Ask) : Nat :=
  a.mark.toNat * min (d.half a + d.impact a) a.band.toNat / BPS_DEN.toNat

/-- A buyer pays the mark and the distance; a seller gets the mark less the distance, never less than 1. -/
def Quote.price (d : Quote) (a : Ask) : Nat :=
  if a.takerBuys ≠ 0 then a.mark.toNat + d.distance a else max 1 (a.mark.toNat - d.distance a)

/-- The ask can be answered. -/
def Quote.Answerable (d : Quote) (a : Ask) : Prop :=
  a.oldPrice = 0 ∧ a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.band ≤ BPS_DEN ∧
  d.Listed a.market ∧ d.price a ≤ MAX_PRICE.toNat ∧
  -- always so with settings that `UpdatePropAmm` accepts
  d.half a + d.impact a < 2 ^ 64

def Quote.Allowed (d : Quote) : Prop :=
  d.metas.length = QuoteAcc.count ∧ d.Distinct ∧ 64 ≤ d.ix.size ∧ d.context.writable ∧
  IsContext d.context.old d.pid ∧ d.settings.paused = 0 ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧
  0 < d.settings.maxFillQty ∧ d.settings.allowedCount.toNat ≤ 8 ∧ d.settings.halfSpreadBps ≤ BPS_DEN ∧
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

/-- The quote succeeds exactly when allowed. -/
def QuoteExactlyWhenAllowed : Prop := Quote.ExactlyThisManyAccounts ∧ ∀ d : Quote, d.ok ↔ d.Allowed

/-- A success writes the whole answer into the context, changes no other account and calls no program. -/
def QuoteEffect : Prop :=
  ∀ d : Quote, d.ok → d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- Every quote of a success is a price that is not 0, at the mark or worse for the taker, and a quantity from 1 to
the one asked. -/
def QuoteGood : Prop := ∀ d : Quote, d.ok → ∀ j < d.count,
  let a := d.ask j
  let price := quotePrice d.context.new.data j
  let qty := quoteQty d.context.new.data j
  0 < price ∧ price ≤ MAX_PRICE ∧ (a.takerBuys ≠ 0 → a.mark ≤ price) ∧ (a.takerBuys = 0 → price ≤ a.mark) ∧
    0 < qty ∧ qty ≤ a.qty

/-- There is a quote that works. -/
def QuoteWorks : Prop := ∃ d : Quote, d.ok

end Percolator.PropAmm.Audit
