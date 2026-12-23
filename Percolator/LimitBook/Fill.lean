import LeanSVM.Math
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.StepLoop
import Percolator.LimitBook.Records

/-!
# What `FillOrders` does, as pure functions (`percolator-lean#277`)

`fill` asks one order to answer one offer. `answer` gives an offer to the first of the eight orders that takes it,
on the bytes of the book. The compiled loop (`FillStep`) is proved to do what `answer` says, and `answer` is proved to
do what the promise says.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator

/-- The mark moved against the maker by `slip`, but not past the maker's limit if the mark is inside it. 0 means no
price. -/
@[noinline] def marketPriceOf (buys : Bool) (mark limit slip : UInt64) : UInt64 :=
  let raw :=
    if buys then (if mark + slip < mark then 0xFFFFFFFFFFFFFFFF else mark + slip)
    else if slip < mark then mark - slip else 1
  if limit == 0 then raw
  else if buys then (if raw <= limit then raw else if mark <= limit then limit else 0)
  else (if limit <= raw then raw else if limit <= mark then limit else 0)

/-- `a * b / d`, or the overflow error. -/
def mulDivE (a b d : UInt64) : Except UInt64 UInt64 :=
  if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
  else .error Err.arithmeticOverflow

/-- `a * b / 10000` rounded up, or the overflow error. -/
def stepE (a b : UInt64) : Except UInt64 UInt64 :=
  if (a.toNat * b.toNat + 9999) / 10000 < 2 ^ 64 then .ok (UInt64.ofNat ((a.toNat * b.toNat + 9999) / 10000))
  else .error Err.arithmeticOverflow

def takerBuysOf (o : Offer) : Bool :=
  (o.mode != 1 && o.takerLong != 0) || (o.mode == 1 && o.takerLong == 0)

/-- The most that one fill takes: a TWAP order gives one slice. -/
def capOf (r : Order) : UInt64 :=
  if r.kind == TWAP then (if r.trigger <= r.remaining then r.trigger else r.remaining) else r.remaining

/-- The price at which order `r` trades with offer `o`, if its kind is ready. 0 means not. -/
def priceE (now : UInt64) (r : Order) (o : Offer) : Except UInt64 UInt64 :=
  let buys := r.buys != 0
  let fired := (r.flags &&& FIRED) != 0
  if r.kind == LIMIT then
    .ok (if r.limit == 0 then 0
      else if (r.flags &&& BETTER_PRICE) != 0 then
        (if buys then (if o.mark <= r.limit then o.mark else r.limit)
         else (if o.mark <= r.limit then r.limit else o.mark))
      else r.limit)
  else if r.kind == STOP || r.kind == TAKE then
    let below := (r.kind == STOP) != buys
    let met := if below then o.mark <= r.trigger else r.trigger <= o.mark
    if !(fired || met) then .ok 0
    else do
      let widest ← mulDivE o.mark o.band 10000
      let asked ← mulDivE o.mark r.param 10000
      return marketPriceOf buys o.mark r.limit (if asked <= widest then asked else widest)
  else if r.kind == TRAILING then
    if r.trigger == 0 || r.param == 0 then .ok 0
    else do
      let step ← stepE r.trigger r.param
      let met :=
        if buys then r.trigger <= o.mark && step <= o.mark - r.trigger
        else step < r.trigger && o.mark <= r.trigger - step
      return if fired || met then marketPriceOf buys o.mark r.limit 0 else 0
  else if r.kind == TWAP then
    .ok (if r.trigger == 0 then 0
      else if r.lastFill == 0 || (r.lastFill <= now && r.param <= now - r.lastFill) then
        marketPriceOf buys o.mark r.limit 0
      else 0)
  else .ok 0

/-- What can be seen without a price: the order is there, is for this market and the other side, and its flags allow
the trade. -/
def open_ (now : UInt64) (r : Order) (o : Offer) : Bool :=
  r.active != 0 && r.market == o.market && r.remaining != 0 && (r.expiry == 0 || now <= r.expiry) &&
  (r.buys != 0) != takerBuysOf o &&
  ((r.flags &&& REDUCE_ONLY) == 0 || o.mode == 1) &&
  ((r.flags &&& NOT_IN_RAMP) == 0 || (o.market_ &&& 3) == 0) &&
  ((r.flags &&& POST_ONLY) == 0 ||
    (r.limit != 0 && (if r.buys != 0 then r.limit <= o.mark else o.mark <= r.limit)))

/-- The price, if order `r` can answer offer `o` with a quantity; else 0. -/
def gateE (now : UInt64) (r : Order) (o : Offer) : Except UInt64 UInt64 :=
  if !open_ now r o then .ok 0 else do
    let price ← priceE now r o
    if price == 0 || price > MAX_PRICE then return 0
    if !((o.mode == 1 || o.mode == 4) && o.takerLimit != 0) then
      let widest ← mulDivE o.mark o.band 10000
      if (if o.mark <= price then price - o.mark else o.mark - price) > widest then return 0
    if o.takerLimit != 0 && !(if takerBuysOf o then price <= o.takerLimit else o.takerLimit <= price) then return 0
    if ((r.flags &&& ALL_OR_NOTHING) != 0 || r.kind == TWAP) && o.maxQty < capOf r then return 0
    if (if o.maxQty <= capOf r then o.maxQty else capOf r) == 0 then return 0
    return price

/-- The order, its linked order and the answer after a fill. -/
structure Filled where
  self : Order
  other : Order
  /-- Whether `other` gave up as much, and so is stored. -/
  linked : Bool
  price : UInt64
  qty : UInt64

/-- Fill `r` at `price`. `t` is the order that `r` names; it counts only if `separate`, another one of the eight. -/
def filledBy (now price : UInt64) (r : Order) (o : Offer) (t : Order) (separate : Bool) : Filled :=
  let qty := if o.maxQty <= capOf r then o.maxQty else capOf r
  let left := r.remaining - qty
  let linked := separate && t.active != 0 && t.market == r.market
  let rest := t.remaining - (if qty <= t.remaining then qty else t.remaining)
  let fires := left != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)
  { self := { r with
      active := if left == 0 then 0 else r.active
      flags := if fires then r.flags ||| FIRED else r.flags
      link := if left == 0 || (linked && rest == 0) then NONE else r.link
      remaining := left
      lastFill := if r.kind == TWAP then now else r.lastFill }
    other := { t with
      active := if rest == 0 then 0 else t.active
      link := if rest == 0 || left == 0 then NONE else t.link
      remaining := rest }
    linked := linked
    price := price
    qty := qty }

/-- Order `r` answers offer `o`, or not. -/
def fill (now : UInt64) (r : Order) (o : Offer) (t : Order) (separate : Bool) : Except UInt64 (Option Filled) := do
  let price ← gateE now r o
  return if price == 0 then none else some (filledBy now price r o t separate)

/-! ## On the bytes of the book -/

/-- The first eight bytes of an order. -/
def headOf (r : Order) : UInt64 :=
  r.active.toUInt64 ||| r.kind.toUInt64 <<< 8 ||| r.buys.toUInt64 <<< 16 ||| r.flags.toUInt64 <<< 24 |||
  r.link.toUInt64 <<< 32 ||| r.reserved1.toUInt64 <<< 40 ||| r.reserved2.toUInt64 <<< 48 |||
  r.reserved3.toUInt64 <<< 56

/-- What a fill stores: order `i` at `at_`, its linked order at `kAt`, the answer at `quoteAt`. -/
def Filled.words (f : Filled) (at_ kAt quoteAt : UInt64) : List (UInt64 × UInt64) :=
  [(at_, headOf f.self), (at_ + 32, f.self.remaining)] ++
  (if f.self.kind == TWAP then [(at_ + 56, f.self.lastFill)] else []) ++
  (if f.linked then [(kAt, headOf f.other), (kAt + 32, f.other.remaining)] else []) ++
  [(quoteAt, f.price), (quoteAt + 8, f.qty)]

/-- Ask order `i` of the book to answer the offer into the quote at `quoteAt`. -/
def tryOrder (now : UInt64) (o : Offer) (quoteAt : UInt64) (book : ByteArray) (i : UInt64) :
    Except UInt64 (Option ByteArray) := do
  let r := Order.readBytesAt book (orderAt i)
  let j := r.link.toUInt64
  let k := if j < 8 then j else i
  let done ← fill now r o (Order.readBytesAt book (orderAt k)) (j < 8 && j != i)
  return done.map fun f => DslLifecycle.applyWordsBytes book (f.words (orderAt i) (orderAt k) quoteAt)

/-- What an offer must be. -/
def isOffer (o : Offer) : Bool :=
  (o.mode == 0 || o.mode == 1 || o.mode == 4) && o.maxQty > 0 && o.mark > 0

/-- Offer `j`, at `32 + 48 * j` of the data: refused if it is not an offer, else answered into quote `j` by the first
order that can. `301` if none can. -/
def answer (now : UInt64) (ix : ByteArray) (j : Nat) (book : ByteArray) : Except UInt64 ByteArray :=
  let o := Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)
  if !isOffer o then .error PErr.invalidParams
  else StepLoop.find (fun i => tryOrder now o (16 + 16 * UInt64.ofNat j) book (UInt64.ofNat i))
    noMatchingOrder (List.range 8)

end Percolator.LimitBook
