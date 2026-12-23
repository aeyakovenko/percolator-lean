import LeanSVM.Math
import LeanSVM.Verify.StepLoop
import LeanSVM.Verify.PassedWalk
import Percolator.LimitBook.Fill
import LeanSVM.Verify.StepHandler

/-!
# One offer of `FillOrders` against the book (`percolator-lean#277`)

`tryRec` asks one order to answer one offer. All its reads come before its stores. `StepLoop.scan` tries the eight
orders in turn and `StepLoop.steps` does that for every offer.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM.Verify.StepHandler
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk

/-- The price at which the order at `ord` trades with the offer at `item`, if its kind is ready. 0 means not. -/
@[noinline] def priceOf (ord item : Ptr) (now : UInt64) : SolanaM UInt64 := do
  let kind ← loadU8 ord 1
  let buys := (← loadU8 ord 2) != 0
  let fired := ((← loadU8 ord 3) &&& FIRED) != 0
  let limit ← loadU64 ord 16
  let mark ← loadU64 item 32
  let band ← loadU64 item 40
  let trigger ← loadU64 ord 24
  let param ← loadU64 ord 48
  if kind == LIMIT then
    if limit == 0 then return 0
    let better := ((← loadU8 ord 3) &&& BETTER_PRICE) != 0
    if better then
      if buys then return (if mark <= limit then mark else limit)
      else return (if mark <= limit then limit else mark)
    else return limit
  else if kind == STOP || kind == TAKE then
    let below := (kind == STOP) != buys
    let met := if below then mark <= trigger else trigger <= mark
    if !(fired || met) then return 0
    let widest ← mulDiv64 mark band 10000
    let asked ← mulDiv64 mark param 10000
    return marketPriceOf buys mark limit (if asked <= widest then asked else widest)
  else if kind == TRAILING then
    if trigger == 0 || param == 0 then return 0
    let step ← mulDiv64Ceil trigger param 10000
    let met :=
      if buys then trigger <= mark && step <= mark - trigger
      else step < trigger && mark <= trigger - step
    if !(fired || met) then return 0
    return marketPriceOf buys mark limit 0
  else if kind == TWAP then
    if trigger == 0 then return 0
    let last ← loadU64 ord 56
    if !(last == 0 || (last <= now && param <= now - last)) then return 0
    return marketPriceOf buys mark limit 0
  else return 0

/-- Ask order `i` of the book at `d` to answer the offer at `item` into `quote`. -/
@[noinline] def tryRec (d item quote : Ptr) (now i : UInt64) : SolanaM Bool := do
  let ord := d + orderAt i
  if (← loadU8 ord 0) == 0 then return false
  let market ← loadU64 ord 8
  if market != (← loadU64 item 8) then return false
  let remaining ← loadU64 ord 32
  if remaining == 0 then return false
  let expiry ← loadU64 ord 40
  if !(expiry == 0 || now <= expiry) then return false
  let mode ← loadU8 item 0
  let takerLong ← loadU8 item 1
  let takerBuys := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  let buys := (← loadU8 ord 2) != 0
  if buys == takerBuys then return false
  let flags ← loadU8 ord 3
  if (flags &&& REDUCE_ONLY) != 0 && mode != 1 then return false
  if (flags &&& NOT_IN_RAMP) != 0 && ((← loadU8 item 2) &&& 3) != 0 then return false
  let mark ← loadU64 item 32
  let limit ← loadU64 ord 16
  if (flags &&& POST_ONLY) != 0 then
    if limit == 0 then return false
    if !(if buys then limit <= mark else mark <= limit) then return false
  let price ← priceOf ord item now
  if price == 0 || price > MAX_PRICE then return false
  let takerLimit ← loadU64 item 24
  if !((mode == 1 || mode == 4) && takerLimit != 0) then
    let widest ← mulDiv64 mark (← loadU64 item 40) 10000
    let away := if mark <= price then price - mark else mark - price
    if away > widest then return false
  if takerLimit != 0 then
    if !(if takerBuys then price <= takerLimit else takerLimit <= price) then return false
  let kind ← loadU8 ord 1
  let cap ← if kind == TWAP then
      let slice ← loadU64 ord 24
      pure (if slice <= remaining then slice else remaining)
    else pure remaining
  let most ← loadU64 item 16
  if ((flags &&& ALL_OR_NOTHING) != 0 || kind == TWAP) && most < cap then return false
  let qty := if most <= cap then most else cap
  if qty == 0 then return false
  -- all reads before the first store
  let left := remaining - qty
  let head ← loadU64 ord 0
  let link ← loadU8 ord 4
  let j := link.toUInt64
  let other := d + orderAt (if j < 8 then j else i)
  let otherHead ← loadU64 other 0
  let otherMarket ← loadU64 other 8
  let otherLeft ← loadU64 other 32
  let linked := j < 8 && j != i && (← loadU8 other 0) != 0 && otherMarket == market
  let rest := otherLeft - (if qty <= otherLeft then qty else otherLeft)
  let fires := left != 0 && (kind == STOP || kind == TAKE || kind == TRAILING)
  let head := if fires then setByte head 3 (flags ||| FIRED) else head
  let head := if left == 0 then setByte (setByte head 0 0) 4 NONE else head
  let head := if linked && rest == 0 then setByte head 4 NONE else head
  storeU64 ord 0 head
  storeU64 ord 32 left
  if kind == TWAP then storeU64 ord 56 now
  if linked then
    let otherHead :=
      if rest == 0 then setByte (setByte otherHead 0 0) 4 NONE
      else if left == 0 then setByte otherHead 4 NONE else otherHead
    storeU64 other 0 otherHead
    storeU64 other 32 rest
  storeU64 quote 0 price
  storeU64 quote 8 qty
  return true

/-- Offer `j`, at `32 + 48 * j` of the data: refused if it is not an offer, else answered into quote `j` by the
first order that can. -/
@[inline] def answerOne (d ix : Ptr) (now j : UInt64) (none : UInt64) : SolanaM Unit := do
  let item := ix + 32 + j * 48
  let mode ← loadU8 item 0
  SolanaM.require ((mode == 0 || mode == 1 || mode == 4) && (← loadU64 item 16) > 0 && (← loadU64 item 32) > 0)
    Percolator.PErr.invalidParams
  StepLoop.scan (tryRec d item (d + 16 + j * 16) now) 8 0 none

/-- The book is account `book`; step `j` answers offer `j`. -/
@[inline, dsl_unroll] def fillLoop {n : Nat} {α : Type} (book : Fin n) (now count : α → UInt64) : Loop n α where
  table := book
  count := count
  step a ix j t := answer (now a) ix j t
  body a table ix j := answerOne table ix (now a) j noMatchingOrder
  valid a x := UInt64.ofNat (x.acct book).data.size = 896 ∧ (count a).toNat ≤ 8 ∧ 32 + 48 * (count a).toNat ≤ x.ix.size

end Percolator.LimitBook
