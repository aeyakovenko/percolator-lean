import LeanSVM.Program
import Percolator.MatcherRequest
import Percolator.Oracle.Impl.Now
import Percolator.PropAmm.Impl.Records

/-!
# The PropAMM's quote: each ask gets a price and a quantity

`quoteE` says it for one ask, on the bytes of the request and of the context.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.HandlerContract
open Percolator.Oracle (Now freshAt)

def marketNotAllowed : UInt64 := 201

/-- The largest spread, in basis points, that can still be multiplied by 100. -/
def maxSpread : UInt64 := 0xFFFFFFFFFFFFFFFF / 100

/-- `100 * (halfSpread + move) + rate * maxAge` fits in 64 bits, where `move` is the impact of the largest fill. -/
@[inline] def spreadFits (halfSpread move maxAge rate : UInt64) : Bool :=
  move <= maxSpread && halfSpread + move <= maxSpread &&
    (rate == 0 || maxAge <= (0xFFFFFFFFFFFFFFFF - 100 * (halfSpread + move)) / rate)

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
      let inSeconds := byteArrayReadU64 table (712 + 8 * i) != 0
      if real = 0 then .error PErr.oracleStale
      else if freshAt inSeconds now published maxAge = false then .error PErr.oracleStale
      else if ¬ ∀ k < count.toNat, (itemAt ix k).mark ≤ MAX_PRICE then .error PErr.invalidParams
      else
        let half := halfAfter halfSpread.toNat (value ix maxFill (· == a.takerBuys) count.toNat)
          (value ix maxFill (fun s => !(s == a.takerBuys)) count.toNat)
        let age := (if inSeconds then now.time else now.slot).toNat - published.toNat
        answerE a.takerBuys a.mark a.bandBps (capped a.qty maxFill) impact half real age rate.toNat

/-- The two words of quote `j`. -/
def quoteWords (j : UInt64) (q : UInt64 × UInt64) : Contract.Words := [(16 + j * 16, q.1), (24 + j * 16, q.2)]

end Percolator.PropAmm
