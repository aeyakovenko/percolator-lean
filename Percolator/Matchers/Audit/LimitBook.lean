import LeanSVM.Math
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Svm.AccountsMacro
import Percolator.LimitBook

/-!
# Promises of the Limit order book (`percolator-lean#277`)

Spoken of `Percolator.LimitBook.entry`, the program's six operations.

1. A book is set up only with the signatures of the book account and of its owner, on an empty account of this
   program, naming a real DEX of a Percolator program. It starts with no orders.
2. Only the owner places and cancels. The owner can always cancel one order or all.
3. Placing writes exactly the order asked for, breaks the old link of that slot and ties the new one both ways.
4. A fill happens only while the transaction runs, at top level, `TradeWithMatcher` of the Percolator program named
   at `InitBook`, naming this DEX, this book and a portfolio of the book's owner that names this book. The taker can
   be anybody. This does NOT show who called this program directly: that Percolator's Core is the only program that
   can do so inside that instruction is read in Core's code, not proved.
5. A fill never gives a worse price than the order's limit and never takes more than the order has, over all fills
   together. This holds whatever the request says.
6. Expiry, trigger, TWAP interval and the price of an order without a limit hold for the time, the mark and the band
   IN THE REQUEST. They are as good as what Percolator's Core writes there.
7. A TWAP order is taken only by an offer that takes the whole slice, so nobody can restart its waiting time with a
   small fill.
8. Each offer is answered by the first order that fits. A linked order loses as much as was filled. Nothing else
   changes. With equal sizes the partner is gone after a full fill; with unequal sizes the rest of the larger one stays
   live, without a link.
9. Without the owner's signature no order appears, grows or changes its terms; only a trailing order's watermark
   moves, and only towards a better price. Anybody may move it, with a fresh price; a price of 0 is no price.
10. Links are always mutual. Owner, Percolator program and DEX of a book never change.
11. A book cannot be paused: nobody can stop fills of a book, the owner stops an order by cancelling it.

Limits of the statements:
- In a history (`Reached`, `HistoryPath`) the data of the instructions account may change to anything between two
  entries (`lean-svm#197`). So the history sentences cover fills with every content of that account.
- That the instructions account says what runs is Solana's work; lean-svm's model does not tie it to the call.
- An owner's signature that another program passes on counts as the owner's signature: a called instruction is an
  entry of the history with its own signers (`EntryStep`). This program calling itself is not covered.
-/

set_option autoImplicit false

namespace Percolator.LimitBook.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook

/-- The eight orders of a book, by slot. -/
abbrev Orders := Nat → Order

structure Book where
  head  : Head
  order : Orders
  quote : Nat → Quote

def view (data : ByteArray) : Book :=
  ⟨Head.readBytesAt data 0, fun i => Order.readBytesAt data (256 + 80 * UInt64.ofNat i),
   fun j => Quote.readBytesAt data (16 + 16 * UInt64.ofNat j)⟩

def empty : Order := Order.readBytesAt ByteArray.empty 0

def set (s : Orders) (i : Nat) (o : Order) : Orders := fun k => if k = i then o else s k

def IsBook (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid 896 Head.marker

/-! ### Calls -/

accounts InitAcc := book, owner, percolator, dex
accounts OwnerAcc := book, owner
accounts FillAcc := book, sysvar, portfolio
accounts CrankAcc := book, market

svm_call Init accounts InitAcc entry entry opcode 0
svm_call Place accounts OwnerAcc entry entry opcode 1
svm_call Fill accounts FillAcc entry entry opcode 2
svm_call Cancel accounts OwnerAcc entry entry opcode 3
svm_call CancelAll accounts OwnerAcc entry entry opcode 4
svm_call Crank accounts CrankAcc entry entry opcode 5

/-! ### Init -/

def Init.Allowed (d : Init) : Prop :=
  d.metas.length = InitAcc.count ∧ d.Distinct ∧ d.book.signed ∧ d.owner.signed ∧ d.book.writable ∧
  IsRecord d.book.old d.pid 896 0 ∧
  IsRecord d.dex.old d.percolator.key Dex.size MAGIC_DEX

def Init.Effect (d : Init) : Prop :=
  let b := view d.book.new.data
  byteArrayReadU32 d.book.new.data 0 = Head.marker ∧
  b.head = { Head.readBytesAt ByteArray.empty 0 with
             owner := d.owner.key, percolatorProg := d.percolator.key, dex := d.dex.key } ∧
  (∀ i < 8, b.order i = empty) ∧ (∀ j < 8, b.quote j = Quote.readBytesAt ByteArray.empty 0)

/-! ### Common words of the owner's three calls -/

/-- The book's owner signs, and the account is a book. -/
def ByOwner (pid : Pubkey) (acc owner : AttemptAccount ByteArray) : Prop :=
  owner.signed ∧ acc.writable ∧ IsBook acc.old pid ∧ (view acc.old.data).head.owner = owner.key

/-- The other order of a linked pair, if `i` has one that links back. -/
def linkedBack (s : Orders) (i : Nat) : Option Nat :=
  let j := (s i).link.toNat
  if (s i).active ≠ 0 ∧ j < 8 ∧ j ≠ i ∧ (s j).active ≠ 0 ∧ (s j).link.toNat = i then some j else none

/-- Slot `i` emptied. An order that was linked to it loses its link and nothing else. -/
def removed (s : Orders) (i : Nat) : Orders :=
  let s' := match linkedBack s i with
    | some j => set s j { s j with link := NONE }
    | none => s
  set s' i empty

/-- Only the orders change. -/
def OnlyOrders (old new : ByteArray) (s : Orders) : Prop :=
  byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∧ (view new).head = (view old).head ∧
    (∀ j < 8, (view new).quote j = (view old).quote j) ∧
    ∀ i < 8, (view new).order i = s i

/-! ### Cancel -/

def Cancel.slot (d : Cancel) : Nat := (byteArrayRead d.ix 1).toNat
def Cancel.Allowed (d : Cancel) : Prop :=
  d.metas.length = OwnerAcc.count ∧ d.Distinct ∧ 2 ≤ d.ix.size ∧ ByOwner d.pid d.book d.owner ∧ d.slot < 8
def Cancel.Effect (d : Cancel) : Prop :=
  OnlyOrders d.book.old.data d.book.new.data (removed (view d.book.old.data).order d.slot)

def CancelAll.Allowed (d : CancelAll) : Prop := d.metas.length = OwnerAcc.count ∧ d.Distinct ∧
    ByOwner d.pid d.book d.owner
def CancelAll.Effect (d : CancelAll) : Prop :=
  OnlyOrders d.book.old.data d.book.new.data (fun _ => empty)

/-! ### Place -/

def Place.req (d : Place) : Request := Request.readBytes d.ix

/-- The numbers that each kind of order needs. -/
def GoodParams (r : Request) : Prop :=
  0 < r.market ∧ 0 < r.qty ∧ r.limit ≤ MAX_PRICE ∧ r.kind ≤ TWAP ∧
  (r.kind = LIMIT → 0 < r.limit) ∧
  (r.kind = STOP ∨ r.kind = TAKE → 0 < r.trigger ∧ r.trigger ≤ MAX_PRICE ∧ r.param ≤ BPS_DEN) ∧
  (r.kind = TRAILING → 0 < r.trigger ∧ r.trigger ≤ MAX_PRICE ∧ 0 < r.param ∧ r.param ≤ 5000) ∧
  (r.kind = TWAP → 0 < r.trigger)

/-- A link names another slot with an order for the same market that is free or already linked to this slot. -/
def GoodLink (s : Orders) (r : Request) : Prop :=
  r.link ≠ NONE →
    r.link.toNat < 8 ∧ r.link.toNat ≠ r.slot.toNat ∧ (s r.link.toNat).active ≠ 0 ∧
    (s r.link.toNat).market = r.market ∧
    ((s r.link.toNat).link = NONE ∨ (s r.link.toNat).link.toNat = r.slot.toNat)

def Place.order (r : Request) : Order :=
  { empty with active := 1, kind := r.kind, buys := if r.buys ≠ 0 then 1 else 0, flags := r.flags &&& 0x1F,
               link := r.link, market := r.market, limit := r.limit, trigger := r.trigger, remaining := r.qty,
               expiry := r.expiry, param := r.param }

def Place.Allowed (d : Place) : Prop :=
  d.metas.length = OwnerAcc.count ∧ d.Distinct ∧ 54 ≤ d.ix.size ∧ ByOwner d.pid d.book d.owner ∧
    d.req.slot.toNat < 8 ∧ GoodParams d.req ∧
  GoodLink (view d.book.old.data).order d.req

def Place.Effect (d : Place) : Prop :=
  let r := d.req
  let s := set (removed (view d.book.old.data).order r.slot.toNat) r.slot.toNat (Place.order r)
  let s' := if r.link = NONE then s else set s r.link.toNat { s r.link.toNat with link := r.slot }
  OnlyOrders d.book.old.data d.book.new.data s'

/-! ### Crank -/

def Crank.slot (d : Crank) : Nat := (byteArrayRead d.ix 1).toNat
def Crank.mkt (d : Crank) : Market := Market.readBytes d.market.old.data

def Crank.Allowed (d : Crank) : Prop :=
  let h := (view d.book.old.data).head
  let o := (view d.book.old.data).order d.slot
  let m := d.mkt
  d.metas.length = CrankAcc.count ∧ d.Distinct ∧ 2 ≤ d.ix.size ∧ d.book.writable ∧ IsBook d.book.old d.pid ∧
  IsRecord d.market.old h.percolatorProg Market.size MAGIC_MARKET ∧ m.dex = h.dex ∧ m.status = STATUS_ACTIVE ∧
  -- there is a price, and it is fresh
  m.markPrice ≠ 0 ∧ m.lastOracleSlot ≤ d.c.slot ∧ d.c.slot - m.lastOracleSlot ≤ m.maxStaleness ∧
  d.slot < 8 ∧ o.active ≠ 0 ∧ o.kind = TRAILING ∧ o.market = m.marketId ∧ o.flags &&& FIRED = 0

/-- A buy follows the lowest price seen, a sell the highest. -/
def followed (o : Order) (mark : UInt64) : UInt64 :=
  if o.buys ≠ 0 then min o.trigger mark else max o.trigger mark

def Crank.Effect (d : Crank) : Prop :=
  let s := (view d.book.old.data).order
  OnlyOrders d.book.old.data d.book.new.data
    (set s d.slot { s d.slot with trigger := followed (s d.slot) d.mkt.markPrice })

/-! ### Fill -/

def takerBuys (o : Offer) : Bool := (o.mode != 1 && o.takerLong != 0) || (o.mode == 1 && o.takerLong == 0)

/-- Basis points of the mark, rounded down: the widest move that the market allows, or an order's slippage. -/
def bps (mark b : UInt64) : Nat := mark.toNat * b.toNat / 10000

/-- The price of a market order: the mark, moved against the maker by the slippage, but not past the maker's limit
if the mark itself is inside the limit. 0 means: no price. -/
def marketPrice (buys : Bool) (mark limit : UInt64) (slip : Nat) : Nat :=
  let raw := if buys then mark.toNat + slip else if slip < mark.toNat then mark.toNat - slip else 1
  if limit = 0 then raw
  else if buys then (if raw ≤ limit.toNat then raw else if mark ≤ limit then limit.toNat else 0)
  else (if limit.toNat ≤ raw then raw else if limit ≤ mark then limit.toNat else 0)

/-- Has a stop, take-profit or trailing order been triggered by this price, now or before? The first fill marks the
order (`FIRED`), however small: the price condition was met then, and what is left trades at later prices, also if the
price goes back. A price that met the condition while nobody filled is not remembered. -/
def Triggered (r : Order) (mark : UInt64) : Prop :=
  r.flags &&& FIRED ≠ 0 ∨
  if r.kind = STOP then (if r.buys ≠ 0 then r.trigger ≤ mark else mark ≤ r.trigger)
  else if r.kind = TAKE then (if r.buys ≠ 0 then mark ≤ r.trigger else r.trigger ≤ mark)
  else
    let step := (r.trigger.toNat * r.param.toNat + 9999) / 10000
    if r.buys ≠ 0 then r.trigger.toNat + step ≤ mark.toNat
    else step < r.trigger.toNat ∧ mark.toNat ≤ r.trigger.toNat - step

/-- The price at which order `r` trades with offer `o`, if its kind is ready. -/
def Price (now : UInt64) (r : Order) (o : Offer) (p : Nat) : Prop :=
  let buys := r.buys ≠ 0
  let widest := bps o.mark o.band
  if r.kind = LIMIT then
    r.limit ≠ 0 ∧ p = if r.flags &&& BETTER_PRICE ≠ 0 then
      (if buys then min o.mark r.limit else max o.mark r.limit).toNat else r.limit.toNat
  else if r.kind = STOP ∨ r.kind = TAKE then
    Triggered r o.mark ∧ p = marketPrice buys o.mark r.limit (min (bps o.mark r.param) widest)
  else if r.kind = TRAILING then
    r.trigger ≠ 0 ∧ r.param ≠ 0 ∧ Triggered r o.mark ∧ p = marketPrice buys o.mark r.limit 0
  else
    r.kind = TWAP ∧ r.trigger ≠ 0 ∧ (r.lastFill = 0 ∨ r.lastFill.toNat + r.param.toNat ≤ now.toNat) ∧
    p = marketPrice buys o.mark r.limit 0

/-- The most that one fill may take: a TWAP order gives one slice. -/
def cap (r : Order) : UInt64 := if r.kind = TWAP then min r.trigger r.remaining else r.remaining

/-- Order `r` can answer offer `o` at price `p`. -/
def Eligible (now : UInt64) (r : Order) (o : Offer) (p : Nat) : Prop :=
  r.active ≠ 0 ∧ r.market = o.market ∧ r.remaining ≠ 0 ∧ (r.expiry = 0 ∨ now ≤ r.expiry) ∧
  (r.buys ≠ 0) ≠ takerBuys o ∧
  (r.flags &&& REDUCE_ONLY ≠ 0 → o.mode = 1) ∧
  (r.flags &&& NOT_IN_RAMP ≠ 0 → o.market_ &&& 3 = 0) ∧
  (r.flags &&& POST_ONLY ≠ 0 → r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ o.mark else o.mark ≤ r.limit)) ∧
  Price now r o p ∧ 0 < p ∧ p ≤ MAX_PRICE.toNat ∧
  -- within the market's band, unless the taker named a limit on a close or netted trade
  (¬((o.mode = 1 ∨ o.mode = 4) ∧ o.takerLimit ≠ 0) → (p - o.mark.toNat) + (o.mark.toNat - p) ≤ bps o.mark o.band) ∧
  (o.takerLimit ≠ 0 → if takerBuys o then p ≤ o.takerLimit.toNat else o.takerLimit.toNat ≤ p) ∧
  -- all-or-nothing orders and TWAP slices are taken whole
  (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty)

/-- The orders after `q` of order `i` is filled. A linked order of the same market gives up as much. -/
def filled (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) : Orders :=
  let r := s i
  let left := r.remaining - q
  let fires := left ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING)
  let r' : Order :=
    { r with remaining := left, flags := if fires then r.flags ||| FIRED else r.flags,
             active := if left = 0 then 0 else r.active, link := if left = 0 then NONE else r.link,
             lastFill := if r.kind = TWAP then now else r.lastFill }
  let s := set s i r'
  let j := r.link.toNat
  if j < 8 ∧ j ≠ i ∧ (s j).active ≠ 0 ∧ (s j).market = r.market then
    let other := s j
    let rest := other.remaining - min q other.remaining
    if rest = 0 then
      set (set s j { other with remaining := 0, active := 0, link := NONE }) i { r' with link := NONE }
    else set s j { other with remaining := rest, link := if left = 0 then NONE else other.link }
  else s

/-- One offer: the first eligible slot answers it, and nothing else does. -/
def Answer (now : UInt64) (s : Orders) (o : Offer) (a : Quote) (s' : Orders) : Prop :=
  (o.mode = 0 ∨ o.mode = 1 ∨ o.mode = 4) ∧ 0 < o.maxQty ∧ 0 < o.mark ∧
  ∃ i < 8, Eligible now (s i) o a.price.toNat ∧ (∀ k < i, ∀ p, ¬ Eligible now (s k) o p) ∧
    a.qty = min o.maxQty (cap (s i)) ∧ a.qty ≠ 0 ∧ s' = filled now s i a.qty

/-- The offers one after the other. -/
def Answers (now : UInt64) : Orders → List Offer → List Quote → Orders → Prop
  | s, [], [], s' => s' = s
  | s, o :: os, a :: as, s' => ∃ mid, Answer now s o a mid ∧ Answers now mid os as s'
  | _, _, _, _ => False

def Fill.count (d : Fill) : Nat := (byteArrayRead d.ix 1).toNat
def Fill.now (d : Fill) : UInt64 := byteArrayReadU64 d.ix 16
def Fill.seq (d : Fill) : UInt64 := byteArrayReadU64 d.ix 24
def Fill.offers (d : Fill) : List Offer :=
  (List.range d.count).map fun j => Offer.readBytesAt d.ix (32 + 48 * UInt64.ofNat j)

/-- What the instructions account says about the transaction's running TOP-LEVEL instruction: the program is
`prog`, it is
`TradeWithMatcher`, and it names `dex`, `portfolio` and `bookKey` at accounts 0, 3 and 5. -/
def CallerIs (sys : ByteArray) (prog dex portfolio bookKey : Pubkey) : Prop :=
  6 ≤ sys.size ∧
  let count := (byteArrayReadU16 sys 0).toNat
  let cur := (byteArrayReadU16 sys (sys.size - 2)).toNat
  cur < count ∧ 2 + cur * 2 + 2 ≤ sys.size ∧
  let start := (byteArrayReadU16 sys (2 + cur * 2)).toNat
  start + 2 ≤ sys.size ∧
  let n := (byteArrayReadU16 sys start).toNat
  8 ≤ n ∧ n ≤ 64 ∧ start + 37 + n * 33 ≤ sys.size ∧
  byteArrayReadPubkey sys (start + 3) = dex ∧ byteArrayReadPubkey sys (start + 102) = portfolio ∧
  byteArrayReadPubkey sys (start + 168) = bookKey ∧ byteArrayReadPubkey sys (start + 2 + n * 33) = prog ∧
  20 ≤ (byteArrayReadU16 sys (start + 34 + n * 33)).toNat ∧
  byteArrayRead sys (start + 36 + n * 33) = IxOp.tradeWithMatcher

def instructionsAccount : Pubkey :=
  ⟨0x66d17b1817d5a706, 0xc0c2fd5504d4da35, 0xa57556218fc624c1, 0x000000085fcbbadb⟩

/-- Who may ask for a fill: Percolator, trading against the owner's portfolio that names this book. -/
def Fill.FromPercolator (d : Fill) : Prop :=
  let h := (view d.book.old.data).head
  let p := PortfolioHeader.readBytes d.portfolio.old.data
  IsRecord d.portfolio.old h.percolatorProg PflOff.size MAGIC_PORTFOLIO ∧
  p.dex = h.dex ∧ p.owner = h.owner ∧ p.matcherCtx = d.book.key ∧
  d.sysvar.key = instructionsAccount ∧
  CallerIs d.sysvar.old.data h.percolatorProg h.dex d.portfolio.key d.book.key

def Fill.Allowed (d : Fill) : Prop :=
  d.metas.length = FillAcc.count ∧ d.Distinct ∧ 80 ≤ d.ix.size ∧ 32 + d.count * 48 ≤ d.ix.size ∧ 1 ≤ d.count ∧
    d.count ≤ 8 ∧
  d.book.writable ∧ IsBook d.book.old d.pid ∧ d.FromPercolator ∧
  ∃ answers s', Answers d.now (view d.book.old.data).order d.offers answers s'

def Fill.Effect (d : Fill) : Prop :=
  let old := view d.book.old.data
  let new := view d.book.new.data
  ∃ answers s', Answers d.now old.order d.offers answers s' ∧
    byteArrayReadU32 d.book.new.data 0 = Head.marker ∧
    new.head = { old.head with status := 0, seq := d.seq } ∧ (∀ i < 8, new.order i = s' i) ∧
    (∀ j < d.count, answers[j]? = some (new.quote j)) ∧ (∀ j < 8, d.count ≤ j → new.quote j = old.quote j)

/-! ### The sentences -/

/-- Nothing but the six calls: data that does not start with 0 to 5 is refused. Empty data has no first byte and is
not an `Attempt`, so this sentence does not speak of it. -/
def OnlySixCalls : Prop := ∀ (op : UInt8) (d : Attempt entry op 0), 6 ≤ op.toNat → ¬ d.ok

/-- A call with any other number of accounts is refused. -/
def AccountCounts : Prop :=
  Init.ExactlyThisManyAccounts ∧ Place.ExactlyThisManyAccounts ∧ Fill.ExactlyThisManyAccounts ∧
  Cancel.ExactlyThisManyAccounts ∧ CancelAll.ExactlyThisManyAccounts ∧ Crank.ExactlyThisManyAccounts

/-- Success means allowed, allowed means success, and success has exactly this effect on the book and no effect on
any other account. -/
def OnlyIf : Prop :=
  (∀ d : Init, d.ok → d.Allowed) ∧ (∀ d : Place, d.ok → d.Allowed) ∧ (∀ d : Fill, d.ok → d.Allowed) ∧
  (∀ d : Cancel, d.ok → d.Allowed) ∧ (∀ d : CancelAll, d.ok → d.Allowed) ∧ (∀ d : Crank, d.ok → d.Allowed)

def Effects : Prop :=
  (∀ d : Init, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Place, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Fill, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Cancel, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : CancelAll, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key]) ∧
  (∀ d : Crank, d.ok → d.Effect ∧ d.book.OnlyDataChanges ∧ d.OnlyChanges [d.book.key])

/-- The owner can always cancel: `Allowed` of the two cancel calls says nothing about the orders. -/
def Works : Prop :=
  (∀ d : Init, d.Allowed → d.ok) ∧ (∀ d : Cancel, d.Allowed → d.ok) ∧ (∀ d : CancelAll, d.Allowed → d.ok) ∧
  (∀ d : Place, d.Allowed → d.ok) ∧ (∀ d : Crank, d.Allowed → d.ok)

/-- A fill that is allowed goes through, if the book comes from the program and the offers carry what Percolator
sends: a band within its limit. -/
def FillWorks : Prop := ∀ (dep : Deployment) (d : Fill), Reached entry dep d.c → d.pid = dep.progId →
  (∀ o ∈ d.offers, o.band ≤ BPS_DEN) → d.Allowed → d.ok

/-- The sentences are not about nothing: a book that the program made (`InitBook`, `PlaceOrder`) takes a fill that
gets a size. -/
def SomeFill : Prop := ∃ (dep : Deployment) (d : Fill), Reached entry dep d.c ∧ d.pid = dep.progId ∧
  (∀ o ∈ d.offers, o.band ≤ BPS_DEN) ∧ d.Allowed ∧ d.ok ∧ ∃ j < d.count, 0 < ((view d.book.new.data).quote j).qty

/-! ### The maker's price and size, whatever the request says -/

/-- What the fill `d` took from slot `i`, if offer `j` was answered by slot `slot j`. -/
def taken (d : Fill) (slot : Nat → Nat) (i : Nat) : Nat :=
  (((List.range d.count).filter (slot · = i)).map fun j => ((view d.book.new.data).quote j).qty.toNat).sum

/-- Offer `j` was answered by order `slot j`: each quoted price is within that order's limit, and what is taken from
an order comes off it. -/
def Attributes (d : Fill) (slot : Nat → Nat) : Prop :=
  let old := (view d.book.old.data).order
  let new := view d.book.new.data
  (∀ j < d.count, slot j < 8 ∧ let r := old (slot j); let q := new.quote j
    r.active ≠ 0 ∧ 0 < q.qty ∧ (r.limit ≠ 0 → if r.buys ≠ 0 then q.price ≤ r.limit else r.limit ≤ q.price)) ∧
  ∀ i < 8, taken d slot i + (new.order i).remaining.toNat ≤ (old i).remaining.toNat

def LimitAndSize : Prop := ∀ d : Fill, d.ok → ∃ slot, Attributes d slot

/-- Links are mutual: a linked order names a different live order of the same market that names it back. So a fill
of a linked order can only cut its partner. -/
def LinksAreMutual : Prop := ∀ (dep : Deployment) (c : Chain), Reached entry dep c → ∀ k : Pubkey,
  IsBook (c.acctOrEmpty k) dep.progId → let s := (view (c.acctOrEmpty k).data).order
  ∀ i < 8, (s i).active ≠ 0 → (s i).link ≠ NONE →
    (s i).link.toNat < 8 ∧ (s i).link.toNat ≠ i ∧ (s (s i).link.toNat).active ≠ 0 ∧
    (s (s i).link.toNat).link.toNat = i ∧ (s (s i).link.toNat).market = (s i).market

/-- A book stays a book, of the same owner, Percolator program and DEX. -/
def OwnerStays : Prop := ∀ (dep : Deployment) (c c' : Chain) history, Reached entry dep c →
  HistoryPath (EntryStep dep) c history c' → ∀ k : Pubkey, IsBook (c.acctOrEmpty k) dep.progId →
  let h := (view (c.acctOrEmpty k).data).head
  let h' := (view (c'.acctOrEmpty k).data).head
  IsBook (c'.acctOrEmpty k) dep.progId ∧ h'.owner = h.owner ∧ h'.percolatorProg = h.percolatorProg ∧ h'.dex = h.dex

/-- One entry that the key `who` did not sign. -/
def Unsigned (dep : Deployment) (who : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStep dep c e c' ∧ ∀ metas sg ix calls, e = .ours metas sg ix calls → who ∉ sg

/-- Without the owner's signature no order appears, grows or changes its terms. -/
def NeverGrows : Prop := ∀ (dep : Deployment) (c c' : Chain) (k : Pubkey) history, Reached entry dep c →
  IsBook (c.acctOrEmpty k) dep.progId →
  HistoryPath (Unsigned dep (view (c.acctOrEmpty k).data).head.owner) c history c' →
  ∀ i < 8, let r := (view (c.acctOrEmpty k).data).order i
  let r' := (view (c'.acctOrEmpty k).data).order i
  r'.remaining ≤ r.remaining ∧ (r'.active ≠ 0 → r.active ≠ 0) ∧ r'.kind = r.kind ∧ r'.buys = r.buys ∧
  r'.market = r.market ∧ r'.limit = r.limit ∧ r'.expiry = r.expiry ∧ r'.param = r.param ∧
  r'.flags &&& 0x1F = r.flags &&& 0x1F ∧ (r.flags &&& FIRED ≠ 0 → r'.flags &&& FIRED ≠ 0) ∧
  -- only a trailing order's watermark moves, and only towards a better price
  (if r.kind = TRAILING then (if r.buys ≠ 0 then r'.trigger ≤ r.trigger else r.trigger ≤ r'.trigger)
    else r'.trigger = r.trigger)

/-- Fills of the book `k`, one after the other, with anything in between that the key `who` did not sign. -/
def FillRow (dep : Deployment) (who k : Pubkey) : Chain → List (Fill × (Nat → Nat)) → Chain → Prop
  | c, [], c' => ∃ between, HistoryPath (Unsigned dep who) c between c'
  | c, (d, slot) :: rest, c' =>
      (∃ between, HistoryPath (Unsigned dep who) c between d.c) ∧ Stepped dep d ∧ d.book.key = k ∧
      Attributes d slot ∧ FillRow dep who k d.committed rest c'

/-- All fills together take no more from an order than it had, until the owner signs again. -/
def NeverBeyondSize : Prop := ∀ (dep : Deployment) (c c' : Chain) (k : Pubkey) fills, Reached entry dep c →
  IsBook (c.acctOrEmpty k) dep.progId →
  FillRow dep (view (c.acctOrEmpty k).data).head.owner k c fills c' → ∀ i < 8,
  (fills.map fun f => taken f.1 f.2 i).sum + ((view (c'.acctOrEmpty k).data).order i).remaining.toNat ≤
    ((view (c.acctOrEmpty k).data).order i).remaining.toNat

/-- For the time, mark and band in the request: an order without a limit price trades within its slippage of the
mark and within the market's band.
Trailing and TWAP orders trade at the mark. -/
def MarketOrderPrice : Prop := ∀ (now : UInt64) (r : Order) (o : Offer) (p : Nat), 0 < o.mark → Eligible now r o p →
  r.limit = 0 →
  let off := (p - o.mark.toNat) + (o.mark.toNat - p)
  off ≤ bps o.mark o.band ∧
  if r.kind = STOP ∨ r.kind = TAKE then off ≤ bps o.mark r.param else off = 0

end Percolator.LimitBook.Audit
