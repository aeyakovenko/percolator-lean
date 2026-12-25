import LeanSVM.Math
import LeanSVM.Verify.StepHandler
import Percolator.PropAmm.Discount
import Percolator.PropAmm.Records
import Percolator.MatcherRequest
import Percolator.Oracle.Impl.AdapterCrankPlan

/-!
# The PropAMM's quote: each ask gets a price and a quantity

`quoteOne` answers ask `j` into quote `j`. `quoteE` says in whole bytes what it does.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.StepHandler Percolator LeanSVM.Verify.HandlerContract
open Percolator.Oracle (Now freshAt)

def marketNotAllowed : UInt64 := 201

/-! ### The program -/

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

/-- The largest spread, in basis points, that can still be multiplied by 100. -/
def maxSpread : UInt64 := 0xFFFFFFFFFFFFFFFF / 100

/-- `100 * (halfSpread + move) + rate * maxAge` fits in 64 bits, where `move` is the impact of the largest fill. -/
@[inline] def spreadFits (halfSpread move maxAge rate : UInt64) : Bool :=
  move <= maxSpread && halfSpread + move <= maxSpread &&
    (rate == 0 || maxAge <= (0xFFFFFFFFFFFFFFFF - 100 * (halfSpread + move)) / rate)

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
  let pyth := (← loadU64 d (712 + place * 8)) != 0
  SolanaM.require (freshAt pyth ⟨slot, time⟩ published maxAge) PErr.oracleStale
  let now := if pyth then time else slot
  let age := if now > published then now - published else 0
  let half ← halfOf ix maxFill count halfSpread takerBuys
  answer d j takerBuys mark band (if asked <= maxFill then asked else maxFill) impact half real age rate

/-! ### What it does, on bytes -/

/-- Row `i` of the request. -/
abbrev itemAt (ix : ByteArray) (i : Nat) : MatcherRow := MatcherRequest.row ix i

def capped (asked maxFill : UInt64) : UInt64 := if asked ≤ maxFill then asked else maxFill

/-- Value at the mark of the first `n` asks that pass `pick`. -/
def value (ix : ByteArray) (maxFill : UInt64) (pick : UInt8 → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => value ix maxFill pick n +
      if pick (itemAt ix n).takerBuys then (capped (itemAt ix n).qty maxFill).toNat * (itemAt ix n).mark.toNat else 0

/-- The half-spread after the discount for asks on both sides. -/
def halfAfter (h mine other : Nat) : Nat :=
  if mine = 0 ∨ other = 0 then h else h - (if mine ≤ other then h / 2 else h / 2 * other / mine)

/-- The first place among the first `count` of the context that names this market. -/
def placeOf (table : ByteArray) (market : UInt64) : Option Nat :=
  (List.range (byteArrayRead table 201).toNat).find? fun k => byteArrayReadU64 table (208 + 8 * k) == market

/-- Price and quantity for an accepted ask: the worse of mark and real price for the taker, moved by the spread. The
price must be above 0, at most `MAX_PRICE` and within the band around the mark. -/
def answerE (takerBuys : UInt8) (mark band qty impact : UInt64) (half : Nat) (real : UInt64) (age rate : Nat) :
    Except UInt64 (UInt64 × UInt64) :=
  let move := qty.toNat * impact.toNat / POS_SCALE.toNat
  let delta := mark.toNat * (100 * (half + move) + rate * age) / 1000000
  if ¬ delta < 2 ^ 64 then .error Err.arithmeticOverflow
  else if takerBuys ≠ 0 ∧ ¬ max mark.toNat real.toNat + delta < 2 ^ 64 then .error Err.arithmeticOverflow
  else
    let price := if takerBuys ≠ 0 then max mark.toNat real.toNat + delta else min mark.toNat real.toNat - delta
    if ¬ (0 < price ∧ price ≤ MAX_PRICE.toNat) then .error PErr.invalidParams
    else if ¬ (price - mark.toNat) + (mark.toNat - price) ≤ mark.toNat * band.toNat / BPS_DEN.toNat then
      .error PErr.invalidParams
    else .ok (UInt64.ofNat price, qty)

/-- Price and quantity for ask `j` at this time, or why there is none. -/
def quoteE (ix table : ByteArray) (now : Now) (count : UInt64) (j : Nat) : Except UInt64 (UInt64 × UInt64) := do
  let a := itemAt ix j
  if a.oldPrice ≠ 0 then .error PErr.oracleStale
  else if ¬(a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.bandBps ≤ BPS_DEN) then
    .error PErr.invalidParams
  else if ¬ (byteArrayRead table 201).toNat ≤ 8 then .error marketNotAllowed
  else match placeOf table a.marketId with
  | none => .error marketNotAllowed
  | some i =>
    let halfSpread := byteArrayReadU64 table 176
    let impact := byteArrayReadU64 table 184
    let maxFill := byteArrayReadU64 table 192
    let maxAge := byteArrayReadU64 table 272
    let rate := byteArrayReadU64 table 288
    if ¬ halfSpread.toNat ≤ 10000 then .error PErr.invalidParams
    else if ¬ maxFill.toNat * impact.toNat / POS_SCALE.toNat < 2 ^ 64 then .error Err.arithmeticOverflow
    else if ¬ 100 * (halfSpread.toNat + maxFill.toNat * impact.toNat / POS_SCALE.toNat) +
        rate.toNat * maxAge.toNat < 2 ^ 64 then .error PErr.invalidParams
    else
      let real := byteArrayReadU64 table (584 + 8 * i)
      let published := byteArrayReadU64 table (648 + 8 * i)
      let pyth := byteArrayReadU64 table (712 + 8 * i) != 0
      if real = 0 then .error PErr.oracleStale
      else if freshAt pyth now published maxAge = false then .error PErr.oracleStale
      else if ¬ ∀ k < count.toNat, (itemAt ix k).mark ≤ MAX_PRICE then .error PErr.invalidParams
      else
        let half := halfAfter halfSpread.toNat (value ix maxFill (· == a.takerBuys) count.toNat)
          (value ix maxFill (fun s => !(s == a.takerBuys)) count.toNat)
        let age := (if pyth then now.time else now.slot).toNat - published.toNat
        answerE a.takerBuys a.mark a.bandBps (capped a.qty maxFill) impact half real age rate.toNat

/-- The two words of quote `j`. -/
def quoteWords (j : UInt64) (q : UInt64 × UInt64) : Contract.Words := [(16 + j * 16, q.1), (24 + j * 16, q.2)]

/-- The context is account `context`; step `j` answers ask `j`. -/
@[inline, dsl_unroll] def quoteLoop {n : Nat} {α : Type} (context : Fin n) (count : α → UInt64) (now : α → Now) :
    Loop n α where
  table := context
  count := count
  step a ix j t := (quoteE ix t (now a) (count a) j).map fun q =>
    DslLifecycle.applyWordsBytes t (quoteWords (.ofNat j) q)
  body a table ix j := quoteOne table ix j (now a).slot (now a).time
  valid a x := UInt64.ofNat (x.acct context).data.size = 776 ∧ (count a).toNat ≤ 8 ∧
    16 + 48 * (count a).toNat ≤ x.ix.size ∧ count a = (byteArrayRead x.ix 1).toUInt64

end Percolator.PropAmm
