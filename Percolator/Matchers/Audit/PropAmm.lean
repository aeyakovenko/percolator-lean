import LeanSVM.Math
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Svm.AccountsMacro
import Percolator.PropAmm
import Percolator.Oracles.Audit.AdapterRead

/-!
# The PropAMM

A liquidity provider's context holds the settings that its quotes are computed from, and the last noted real price of
each of its markets. A quote is made from two prices: the mark that the request carries, and the real price that an
oracle adapter recorded from a feed. Who trades with you gets the worse of the two, and then your spread.

So whoever trades puts into one transaction: post the Pyth price, record it in the adapter (`AdapterRecord`), note it
in the context, trade.

`InitPropAmm`, accounts `context, owner`, instruction `[0, paused, n, _, halfSpreadBps, impactBps, maxFillQty,
market_0 .. market_7, maxAge, maxConfBps, adapterProgram, adapter_0 .. adapter_7]`: sets a fresh context up. Adapter
`i` is the one for market `i`. The markets, the adapters and the adapter program are fixed for good.

`UpdatePropAmm`, accounts `context, owner`, instruction `[1, paused, _, _, halfSpreadBps, impactBps, maxFillQty,
maxAge, maxConfBps]`: changes the settings.

`PropAmmQuote`, accounts `context, maker, instructions`, the data of Percolator's request: answers it.

`Note`, accounts `context, adapter`, instruction `[3, i]`: notes the price of market `i`. Anybody may call it.

WARNING: only plain adapters serve: one feed, no quote feed, no after-hours, no average. A market whose adapter is
of another kind gets no quote.
WARNING: the context names its markets and adapters by market number, and each DEX counts its own numbers. Init reads
no adapter. So check yourself that adapter `i` is the one of market `i` of the DEX where you trade, and name the context
only in a portfolio of that DEX.
WARNING: the real price is what your adapter program and its feeds say. A wrong one cannot make a quote better for the
taker than the mark would; it can stop your quotes.
-/

set_option autoImplicit false

namespace Percolator.PropAmm.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.PropAmm

def view (data : ByteArray) : Context := Context.readBytesAt data 0

/-- The account is a context of this program. -/
def IsContext (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid 704 Context.marker

/-! ### What a context holds for each of the eight places of its market list -/

def marketOf (data : ByteArray) (i : Nat) : UInt64 := byteArrayReadU64 data (208 + 8 * i)
def adapterOf (data : ByteArray) (i : Nat) : Pubkey := byteArrayReadPubkey data (320 + 32 * i)
def notedPrice (data : ByteArray) (i : Nat) : UInt64 := byteArrayReadU64 data (576 + 8 * i)
def notedSlot (data : ByteArray) (i : Nat) : UInt64 := byteArrayReadU64 data (640 + 8 * i)

/-- The place of a market in the list: the first one that names it. (`InitPropAmm` lists no market twice.) -/
def place (data : ByteArray) (market : UInt64) : Option Nat :=
  (List.range (view data).allowedCount.toNat).find? fun i => marketOf data i == market

/-- `price` is the real price of `market` for trades in `slot`: it was noted in this very slot, and it is not 0. -/
def Noted (data : ByteArray) (slot market price : UInt64) : Prop :=
  ∃ i, place data market = some i ∧ notedSlot data i = slot ∧ notedPrice data i = price ∧ price ≠ 0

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
def Init.maxAge (d : Init) : UInt64 := byteArrayReadU64 d.ix 92
def Init.maxConf (d : Init) : UInt64 := byteArrayReadU64 d.ix 100
def Init.adapterProg (d : Init) : Pubkey := byteArrayReadPubkey d.ix 108
def Init.adapter (d : Init) (i : Nat) : Pubkey := byteArrayReadPubkey d.ix (140 + 32 * i)

def Init.Allowed (d : Init) : Prop :=
  d.metas.length = InitAcc.count ∧ d.Distinct ∧ 396 ≤ d.ix.size ∧
  d.context.signed ∧ d.context.writable ∧ IsRecord d.context.old d.pid 704 0 ∧ d.owner.signed ∧
  d.paused ≤ 1 ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧ d.halfSpread ≤ BPS_DEN ∧ d.impact ≤ BPS_DEN ∧ 0 < d.maxFill ∧
  d.maxFill.toNat * d.impact.toNat + d.halfSpread.toNat < 2 ^ 64 ∧
  d.maxConf ≤ BPS_DEN ∧
  -- exactly the first `count` market numbers are not zero
  (∀ i < 8, i < d.count.toNat ↔ d.market i ≠ 0) ∧
  -- and no market is listed twice
  ∀ i < d.count.toNat, ∀ j < d.count.toNat, d.market i = d.market j → i = j

/-- The whole context: the settings of the instruction, the owner, the adapters, no quotes and no noted price. The
adapters are not read: a wrong address only means that its market never gets a quote. -/
def Init.Effect (d : Init) : Prop :=
  let new := d.context.new.data
  byteArrayReadU32 new 0 = Context.marker ∧
  view new = { status := 0, seq := 0, owner := d.owner.key, halfSpreadBps := d.halfSpread, impactBps := d.impact,
               maxFillQty := d.maxFill, paused := d.paused, allowedCount := d.count, unused1 := 0, unused2 := 0,
               unused3 := 0, market0 := d.market 0, market1 := d.market 1, market2 := d.market 2,
               market3 := d.market 3, market4 := d.market 4, market5 := d.market 5, market6 := d.market 6,
               market7 := d.market 7, maxAge := d.maxAge, maxConfBps := d.maxConf, adapterProg := d.adapterProg } ∧
  (∀ i < 16, byteArrayReadU64 new (16 + 8 * i) = 0) ∧
  ∀ i < 8, adapterOf new i = d.adapter i ∧ notedPrice new i = 0 ∧ notedSlot new i = 0

def InitExactlyWhenAllowed : Prop := Init.ExactlyThisManyAccounts ∧ ∀ d : Init, d.ok ↔ d.Allowed

/-- A success writes the context, changes no other account and calls no program. -/
def InitEffect : Prop := ∀ d : Init, d.ok →
  d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- There is a context that can be set up. -/
def SomeInitSucceeds : Prop := ∃ d : Init, d.ok

/-- There are four calls. -/
def OnlyFourCalls : Prop := ∀ (op : UInt8) (d : Attempt entry op 0), 4 ≤ op.toNat → ¬ d.ok

accounts UpdateAcc := context, owner

svm_call Update accounts UpdateAcc entry entry opcode 1

def Update.paused (d : Update) : UInt8 := byteArrayRead d.ix 1
def Update.halfSpread (d : Update) : UInt64 := byteArrayReadU64 d.ix 4
def Update.impact (d : Update) : UInt64 := byteArrayReadU64 d.ix 12
def Update.maxFill (d : Update) : UInt64 := byteArrayReadU64 d.ix 20
def Update.maxAge (d : Update) : UInt64 := byteArrayReadU64 d.ix 28
def Update.maxConf (d : Update) : UInt64 := byteArrayReadU64 d.ix 36

def Update.Allowed (d : Update) : Prop :=
  d.metas.length = UpdateAcc.count ∧ d.Distinct ∧ 44 ≤ d.ix.size ∧
  d.context.writable ∧ IsContext d.context.old d.pid ∧
  d.owner.signed ∧ (view d.context.old.data).owner = d.owner.key ∧
  d.paused ≤ 1 ∧ d.halfSpread ≤ BPS_DEN ∧ d.impact ≤ BPS_DEN ∧ 0 < d.maxFill ∧ d.maxConf ≤ BPS_DEN ∧
  -- a quote can never overflow: the fill limit times the impact, plus the half-spread, fits in 64 bits
  d.maxFill.toNat * d.impact.toNat + d.halfSpread.toNat < 2 ^ 64

def Update.Effect (d : Update) : Prop :=
  let old := d.context.old.data
  let new := d.context.new.data
  byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∧
  view new = { view old with
               paused := d.paused, halfSpreadBps := d.halfSpread, impactBps := d.impact, maxFillQty := d.maxFill,
               maxAge := d.maxAge, maxConfBps := d.maxConf } ∧
  (∀ i < 16, byteArrayReadU64 new (16 + 8 * i) = byteArrayReadU64 old (16 + 8 * i)) ∧
  ∀ i < 8, adapterOf new i = adapterOf old i ∧ notedPrice new i = notedPrice old i ∧ notedSlot new i = notedSlot old i

/-! ### The sentences -/

/-- Success means allowed, and allowed means success. -/
def UpdateExactlyWhenAllowed : Prop := Update.ExactlyThisManyAccounts ∧ ∀ d : Update, d.ok ↔ d.Allowed

/-- A successful update changes the six settings and nothing else, on any account: not the adapters, and no noted
price. A price that was noted before under looser limits stays for the rest of its slot. -/
def UpdateEffect : Prop := ∀ d : Update, d.ok →
  d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- After an update the numbers are ones the quote takes: the fill limit is above 0, the half-spread at most 100%
and no quote can overflow. An update does not change how many markets are listed; the quote also refuses a count above
8, and lists nothing with 0. A paused context refuses; the owner chose that. -/
def UpdateLeavesQuotable : Prop := ∀ d : Update, d.ok →
  let new := view d.context.new.data
  0 < new.maxFillQty ∧ new.halfSpreadBps ≤ BPS_DEN ∧ new.maxConfBps ≤ BPS_DEN ∧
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

/-- The spread that the taker pays: half-spread and impact, as a share of the mark. It is not cut to the band. -/
def Quote.distance (d : Quote) (a : MatcherRow) : Nat :=
  a.mark.toNat * (d.half a + d.impact a) / BPS_DEN.toNat

/-- A buyer pays the higher of mark and real price, and the distance. A seller gets the lower of the two, less the
distance (0 if the distance is as large as that price: refused).
WARNING: the mark is the one in the request. This matcher does not check it; Core sends its own. -/
def Quote.price (d : Quote) (a : MatcherRow) (real : UInt64) : Nat :=
  if a.takerBuys ≠ 0 then max a.mark.toNat real.toNat + d.distance a
  else min a.mark.toNat real.toNat - d.distance a

/-- A price that may be quoted: above 0, not above the largest price, and within the request's band around the mark.
Nothing is ever cut to the band. -/
def Quote.Fits (a : MatcherRow) (price : Nat) : Prop :=
  0 < price ∧ price ≤ MAX_PRICE.toNat ∧
  (price - a.mark.toNat) + (a.mark.toNat - price) ≤ a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat

/-- The ask can be answered: there is a real price of its market from this slot, and the quote made from it fits. -/
def Quote.Answerable (d : Quote) (a : MatcherRow) : Prop :=
  a.oldPrice = 0 ∧ a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.bandBps ≤ BPS_DEN ∧
  ∃ real, Noted d.context.old.data d.c.slot a.marketId real ∧ Quote.Fits a (d.price a real)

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

/-- A success writes the request's number and one quote for every ask; everything behind the quotes stays: the
settings, the list, the adapters and the noted prices. Quotes of an earlier, longer call stay in the other slots; they
are not part of this answer. -/
def Quote.Effect (d : Quote) : Prop :=
  let old := d.context.old.data
  let new := d.context.new.data
  byteArrayReadU32 new 0 = Context.marker ∧ (view new).status = 0 ∧ (view new).seq = d.number ∧
  (∀ j < d.count, (∃ real, Noted old d.c.slot (d.ask j).marketId real ∧
    (quotePrice new j).toNat = d.price (d.ask j) real) ∧ quoteQty new j = d.filled (d.ask j)) ∧
  (∀ j < 8, d.count ≤ j → quotePrice new j = quotePrice old j ∧ quoteQty new j = quoteQty old j) ∧
  ∀ i < 70, byteArrayReadU64 new (144 + 8 * i) = byteArrayReadU64 old (144 + 8 * i)

/-- The quote succeeds exactly when allowed. Anybody may ask.
WARNING: a market that winds down, has no young mark or has no real price gets no quote, so this maker cannot get out
through this matcher there. The same holds while mark and real price are so far apart that no quote fits the band. -/
def QuoteExactlyWhenAllowed : Prop := Quote.ExactlyThisManyAccounts ∧ ∀ d : Quote, d.ok ↔ d.Allowed

/-- A success writes the whole answer into the context, changes no other account and calls no program. Quotes left
over in unused slots cannot hurt: Core reads only as many as it asked for, and its next call writes them anew. -/
def QuoteEffect : Prop :=
  ∀ d : Quote, d.ok → d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- Every quote of a success is at the mark or worse for the taker, **and** at the real price of this slot or worse
for the taker. It is above 0, within the band of the request, and its quantity is from 1 to the one asked. -/
def QuoteGood : Prop := ∀ d : Quote, d.ok → ∀ j < d.count,
  let a := d.ask j
  let price := quotePrice d.context.new.data j
  let qty := quoteQty d.context.new.data j
  ∃ real, Noted d.context.old.data d.c.slot a.marketId real ∧
    (a.takerBuys ≠ 0 → a.mark ≤ price ∧ real ≤ price) ∧ (a.takerBuys = 0 → price ≤ a.mark ∧ price ≤ real) ∧
    Quote.Fits a price.toNat ∧ 0 < qty ∧ qty ≤ a.qty

/-- A success leaves an answer that is good in the request's sense (`MatcherRequest.GoodAnswer`). -/
def QuoteGoodAnswer : Prop := ∀ d : Quote, d.ok →
  MatcherRequest.GoodAnswer d.context.new.data d.number d.count d.ask

/-- There is a quote that works. -/
def SomeQuoteSucceeds : Prop := ∃ d : Quote, d.ok

/-! ## Noting a real price (op 3): anybody may call, nobody signs. -/

accounts NoteAcc := context, adapter

svm_call Note accounts NoteAcc entry entry opcode 3 records adapter : Percolator.Oracle.Rec.Adapter

/-- The place in the market list whose price is noted. -/
def Note.index (d : Note) : Nat := (byteArrayRead d.ix 1).toNat
def Note.settings (d : Note) : Context := view d.context.old.data
/-- The price in the adapter: that of its base feed. -/
def Note.price (d : Note) : UInt64 := d.adapter.before.basePrice

/-- **When a price can be noted.** The adapter is the one listed at that place, and its account holds a plain
adapter of the context's adapter program for that market. Its price was looked at in this slot, is live, and meets the
context's own limits of confidence and age. -/
structure Note.Allowed (d : Note) : Prop where
  accounts : d.metas.length = NoteAcc.count ∧ d.Distinct
  length : 2 ≤ d.ix.size
  context : d.context.writable ∧ IsContext d.context.old d.pid
  listed : d.index < d.settings.allowedCount.toNat ∧ d.settings.allowedCount.toNat ≤ 8
  adapter : d.adapter.key = adapterOf d.context.old.data d.index ∧
    IsRecord d.adapter.old d.settings.adapterProg Percolator.Oracle.Rec.Adapter.size
      Percolator.Oracle.Rec.Adapter.marker
  market : d.adapter.before.marketId = marketOf d.context.old.data d.index
  /-- One feed: no quote feed, no after-hours, no average. -/
  plain : d.adapter.before.flags &&&
      (Percolator.OracleAdapter.FLAG_HAS_QUOTE ||| Percolator.OracleAdapter.FLAG_HYBRID_AH) = 0 ∧
    d.adapter.before.ewmaAlphaBps = 0
  /-- Recorded in this slot, and the newest publication that the adapter has seen can be used. -/
  live : d.adapter.before.baseLookedAt = d.c.slot ∧ d.adapter.before.baseLive ≠ 0
  price : 0 < d.price ∧ d.price ≤ MAX_PRICE
  conf : d.settings.maxConfBps ≤ BPS_DEN ∧
    d.adapter.before.baseConf.toNat ≤ d.price.toNat * d.settings.maxConfBps.toNat / BPS_DEN.toNat
  /-- Young by the feed's own time: in seconds for a Pyth feed, in slots for the others. -/
  young : Percolator.Oracles.Audit.AdapterRead.Young
    (d.adapter.before.feedType == Percolator.OracleAdapter.FEED_PYTH_V2)
    ⟨d.c.slot, d.c.unixTimestamp⟩ d.settings.maxAge d.adapter.before.baseTime

/-- The price and this slot are written at that place. Every other byte of the context stays. -/
def Note.Effect (d : Note) : Prop :=
  let old := d.context.old.data
  let new := d.context.new.data
  notedPrice new d.index = d.price ∧ notedSlot new d.index = d.c.slot ∧
  byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∧ view new = view old ∧
  (∀ i < 16, byteArrayReadU64 new (16 + 8 * i) = byteArrayReadU64 old (16 + 8 * i)) ∧
  ∀ i < 8, adapterOf new i = adapterOf old i ∧
    (i ≠ d.index → notedPrice new i = notedPrice old i ∧ notedSlot new i = notedSlot old i)

/-- Success means allowed, and allowed means success. No signature is asked, so anybody can note a good price. -/
def NoteExactlyWhenAllowed : Prop := Note.ExactlyThisManyAccounts ∧ ∀ d : Note, d.ok ↔ d.Allowed

/-- A success notes one price, changes no other account and calls no program. -/
def NoteEffect : Prop := ∀ d : Note, d.ok →
  d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- From a fresh account: set up, a price noted, and a quote right after it, in the same slot. The buyer's mark is below
the real price, and the quote goes through. -/
def SomeTradeAfterANote : Prop := ∃ (i : Init) (n : Note) (q : Quote), i.ok ∧ n.ok ∧ q.ok ∧
  n.c.accts = i.committed.accts ∧ n.pid = i.pid ∧ n.context.key = i.context.key ∧
  q.c = n.committed ∧ q.pid = n.pid ∧ q.context.key = n.context.key ∧
  0 < q.count ∧ (q.ask 0).takerBuys ≠ 0 ∧ (q.ask 0).mark < n.price ∧
  (q.ask 0).marketId = marketOf n.context.old.data n.index

/-! ## Over any history -/

/-- A context stays a context, of the same owner, with the same list of markets and the same adapters: the count, all
eight places and the adapter program. Nobody can change them, the owner included. -/
def OwnerStays : Prop := ∀ (dep : Deployment) (c c' : Chain) history, dep.entrypoint = entry →
  HistoryPath (EntryStep dep) c history c' → ∀ k : Pubkey, IsContext (c.acctOrEmpty k) dep.progId →
  let old := (c.acctOrEmpty k).data
  let new := (c'.acctOrEmpty k).data
  IsContext (c'.acctOrEmpty k) dep.progId ∧ (view new).owner = (view old).owner ∧
    (view new).allowedCount = (view old).allowedCount ∧ (view new).adapterProg = (view old).adapterProg ∧
    ∀ i < 8, marketOf new i = marketOf old i ∧ adapterOf new i = adapterOf old i

/-- `d` was a note at place `i` of the context `k`, and one of the entries of the `history` from `c` to `c'`. -/
def NotedIn (dep : Deployment) (c : Chain) (history : List TxEntry) (c' : Chain) (k : Pubkey) (i : Nat)
    (d : Note) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.context.key = k ∧ d.index = i ∧ ∃ before entry after s,
    history = before ++ entry :: after ∧ HistoryPath (EntryStep dep) c before d.c ∧ EntryStep dep d.c entry s ∧
    entry = .ours d.metas d.sg d.ix d.calls ∧ d.committed = s ∧ HistoryPath (EntryStep dep) s after c'

/-- **Only a note writes a price.** After any history, the noted price and slot of each place are what they were, or
what a successful `Note` of this history wrote there: the price of the listed adapter at that moment, with the slot of
that moment. What the adapter and its price then had to be is `Note.Allowed`. Init leaves no noted price (`InitEffect`),
so every noted price was read from the adapter. Nobody can write another one, the owner included. -/
def OnlyNotesWritePrices : Prop := ∀ (dep : Deployment) (c c' : Chain) history, dep.entrypoint = entry →
  HistoryPath (EntryStep dep) c history c' → ∀ k : Pubkey, IsContext (c.acctOrEmpty k) dep.progId → ∀ i < 8,
  let old := (c.acctOrEmpty k).data
  let new := (c'.acctOrEmpty k).data
  (notedPrice new i = notedPrice old i ∧ notedSlot new i = notedSlot old i) ∨
    ∃ d : Note, NotedIn dep c history c' k i d ∧ notedPrice new i = d.price ∧ notedSlot new i = d.c.slot

end Percolator.PropAmm.Audit
