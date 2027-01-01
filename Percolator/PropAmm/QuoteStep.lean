import LeanSVM.Math
import LeanSVM.Verify.DslArithU128Core
import Percolator.PropAmm.Impl.Quote

/-!
# The PropAMM's quote, as compiled

`quoteOne` reads ask `j` and stores the price and the quantity that `quoteE` in `Impl/Quote.lean` gives, or fails with
its error. This is the theorem `refines` in `Proofs/QuoteProof.lean`.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator
open LeanSVM.Verify.DslArithU128 (mulHi64)
open Percolator.Oracle (freshAt)

/-- A number of up to 128 bits. -/
structure Notional where
  hi : UInt64
  lo : UInt64

@[inline] def Notional.le (a b : Notional) : Bool := a.hi < b.hi || (a.hi == b.hi && a.lo <= b.lo)

@[inline] def Notional.addProduct (a : Notional) (qty mark : UInt64) : Notional :=
  let lo := a.lo + qty * mark
  ⟨a.hi + mulHi64 qty mark + (if lo < a.lo then 1 else 0), lo⟩

@[inline] def Notional.scale (a : Notional) (factor : UInt64) : Notional :=
  ⟨a.hi * factor + mulHi64 a.lo factor, a.lo * factor⟩

/-- The largest discount up to `limit` with `sideTotal * discount <= numerator`. -/
def searchDiscount (sideTotal numerator : Notional) (limit discount bit : UInt64) : UInt64 :=
  if h : bit > 0 then
    let candidate := discount + bit
    let next := if candidate <= limit && (sideTotal.scale candidate).le numerator then candidate else discount
    searchDiscount sideTotal numerator limit next (bit / 2)
  else discount
termination_by bit.toNat
decreasing_by
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self (UInt64.lt_iff_toNat_lt.mp h) (by decide)

/-- The half-spread of the side whose value is `mine`, when the other side's value is `other`. -/
@[noinline] def discounted (halfSpread : UInt64) (mine other : Notional) : UInt64 :=
  if (mine.hi ||| mine.lo) == 0 || (other.hi ||| other.lo) == 0 then halfSpread
  else
    let half := halfSpread / 2
    if mine.le other then halfSpread - half
    else halfSpread - searchDiscount mine (other.scale half) half 0 4096

/-- The first place among the first `count` of the context that names this market. -/
def listed (d : Ptr) (market i count : UInt64) : SolanaM UInt64 := do
  if h : i < count then
    if (← loadU64 d (208 + i * 8)) == market then return i
    else listed d market (i + 1) count
  else SolanaM.fail marketNotAllowed
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

/-- Value at the mark of the asks from `i` on: those of side `side`, and the others. -/
def sides (ix : Ptr) (maxFill i count : UInt64) (side : UInt8) (mine other : Notional) :
    SolanaM (Notional × Notional) := do
  if h : i < count then
    let item := ix + MatcherHead.size + i * MatcherAt.size
    let takerBuys ← loadU8 item MatcherAt.takerBuys
    let asked ← loadU64 item MatcherAt.qty
    let mark ← loadU64 item MatcherAt.mark
    SolanaM.require (mark <= MAX_PRICE) PErr.invalidParams
    let qty := if asked <= maxFill then asked else maxFill
    if takerBuys == side then sides ix maxFill (i + 1) count side (mine.addProduct qty mark) other
    else sides ix maxFill (i + 1) count side mine (other.addProduct qty mark)
  else return (mine, other)
termination_by (count.toNat - i.toNat)
decreasing_by all_goals
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

@[noinline] def halfOf (ix : Ptr) (maxFill count halfSpread : UInt64) (side : UInt8) : SolanaM UInt64 := do
  let (mine, other) ← sides ix maxFill 0 count side ⟨0, 0⟩ ⟨0, 0⟩
  return discounted halfSpread mine other

/-- The worse of mark and real price for the taker, moved by `share` millionths of the mark against them. -/
@[noinline] def priceAt (mark real share : UInt64) (takerBuys : UInt8) : SolanaM UInt64 := do
  let delta ← mulDiv64 mark share 1000000
  if takerBuys != 0 then checkedAdd64 (if real > mark then real else mark) delta
  else
    let base := if real < mark then real else mark
    return (if base > delta then base - delta else 0)

/-- The price and quantity for one accepted ask, stored into quote `j`. `move` is the impact in basis points. -/
@[inline] def answer (d : Ptr) (j : UInt64) (takerBuys : UInt8) (mark band qty impact half real age rate : UInt64) :
    SolanaM Unit := do
  let move ← mulDiv64 qty impact POS_SCALE
  let spread ← checkedAdd64 half move
  let price ← priceAt mark real (100 * spread + rate * age) takerBuys
  SolanaM.require (0 < price && price <= MAX_PRICE) PErr.invalidParams
  let far := if price > mark then price - mark else mark - price
  let most ← mulDiv64 mark band BPS_DEN
  SolanaM.require (far <= most) PErr.invalidParams
  storeU64 d (16 + j * 16) price
  storeU64 d (24 + j * 16) qty

/-- Answer ask `j` into quote `j` of the context at `d`, at this slot and unix time. -/
@[noinline] def quoteOne (d ix : Ptr) (j slot time : UInt64) : SolanaM Unit := do
  let count := (← loadU8 ix 1).toUInt64
  let item := ix + MatcherHead.size + j * MatcherAt.size
  let takerBuys ← loadU8 item MatcherAt.takerBuys
  let old ← loadU8 item MatcherAt.oldPrice
  let market ← loadU64 item MatcherAt.marketId
  let asked ← loadU64 item MatcherAt.qty
  let mark ← loadU64 item MatcherAt.mark
  let band ← loadU64 item MatcherAt.bandBps
  SolanaM.require (old == 0) PErr.oracleStale
  SolanaM.require (takerBuys <= 1 && asked > 0 && mark > 0 && mark <= MAX_PRICE && band <= BPS_DEN) PErr.invalidParams
  let allowed := (← loadU8 d 201).toUInt64
  SolanaM.require (allowed <= 8) marketNotAllowed
  let place ← listed d market 0 allowed
  let halfSpread ← loadU64 d 176
  SolanaM.require (halfSpread <= BPS_DEN) PErr.invalidParams
  let impact ← loadU64 d 184
  let maxFill ← loadU64 d 192
  let maxAge ← loadU64 d 272
  let rate ← loadU64 d 288
  let most ← mulDiv64 maxFill impact POS_SCALE
  SolanaM.require (spreadFits halfSpread most maxAge rate) PErr.invalidParams
  -- the noted price of this market, and how old it is now
  let real ← loadU64 d (584 + place * 8)
  SolanaM.require (real != 0) PErr.oracleStale
  let published ← loadU64 d (648 + place * 8)
  let inSeconds := (← loadU64 d (712 + place * 8)) != 0
  SolanaM.require (freshAt inSeconds ⟨slot, time⟩ published maxAge) PErr.oracleStale
  let now := if inSeconds then time else slot
  let age := if now > published then now - published else 0
  let half ← halfOf ix maxFill count halfSpread takerBuys
  answer d j takerBuys mark band (if asked <= maxFill then asked else maxFill) impact half real age rate

end Percolator.PropAmm
