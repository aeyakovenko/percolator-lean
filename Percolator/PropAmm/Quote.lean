import LeanSVM.Math
import LeanSVM.Verify.StepHandler
import Percolator.PropAmm.Discount
import Percolator.PropAmm.Records
import Percolator.MatcherRequest

/-!
# The PropAMM's quote: each ask gets a price and a quantity (`percolator-lean#278`)

`quoteOne` answers ask `j` into quote `j`. `quoteE` says in whole bytes what it does.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.StepHandler Percolator LeanSVM.Verify.HandlerContract

def marketNotAllowed : UInt64 := 201

/-! ### The program -/

/-- Refuse a market that is not among the first `count` of the context. -/
def listed (d : Ptr) (market i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    if (← loadU64 d (208 + i * 8)) == market then return ()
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
    let item := ix + 16 + i * 48
    let takerBuys ← loadU8 item 0
    let asked ← loadU64 item 16
    let mark ← loadU64 item 24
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

/-- The mark moved by `distance`, against the taker. -/
@[noinline] def priceAt (mark distance : UInt64) (takerBuys : UInt8) : SolanaM UInt64 := do
  let delta ← mulDiv64 mark distance BPS_DEN
  if takerBuys != 0 then checkedAdd64 mark delta
  else return (if mark > delta then mark - delta else 1)

/-- The price and quantity for one accepted ask, stored into quote `j`. -/
@[inline] def answer (d : Ptr) (j : UInt64) (takerBuys : UInt8) (mark band qty impact half : UInt64) :
    SolanaM Unit := do
  let move ← mulDiv64 qty impact POS_SCALE
  let raw ← checkedAdd64 half move
  let distance := if raw <= band then raw else band
  let price ← priceAt mark distance takerBuys
  SolanaM.require (price <= MAX_PRICE) PErr.invalidParams
  storeU64 d (16 + j * 16) price
  storeU64 d (24 + j * 16) qty

/-- Answer ask `j` into quote `j` of the context at `d`. -/
@[noinline] def quoteOne (d ix : Ptr) (count j : UInt64) : SolanaM Unit := do
  let item := ix + 16 + j * 48
  let takerBuys ← loadU8 item 0
  let old ← loadU8 item 1
  let market ← loadU64 item 8
  let asked ← loadU64 item 16
  let mark ← loadU64 item 24
  let band ← loadU64 item 32
  SolanaM.require (old == 0) PErr.oracleStale
  SolanaM.require (takerBuys <= 1 && asked > 0 && mark > 0 && mark <= MAX_PRICE && band <= BPS_DEN) PErr.invalidParams
  let allowed := (← loadU8 d 201).toUInt64
  SolanaM.require (allowed <= 8) marketNotAllowed
  listed d market 0 allowed
  let halfSpread ← loadU64 d 176
  SolanaM.require (halfSpread <= BPS_DEN) PErr.invalidParams
  let impact ← loadU64 d 184
  let maxFill ← loadU64 d 192
  let half ← halfOf ix maxFill count halfSpread takerBuys
  answer d j takerBuys mark band (if asked <= maxFill then asked else maxFill) impact half

/-! ### What it does, on bytes -/

/-- One market of the request, as the matcher reads it. -/
structure Item where
  (takerBuys old : UInt8)
  (market asked mark band : UInt64)

def itemAt (ix : ByteArray) (i : Nat) : Item :=
  ⟨byteArrayRead ix (16 + 48 * i), byteArrayRead ix (16 + 48 * i + 1), byteArrayReadU64 ix (16 + 48 * i + 8),
    byteArrayReadU64 ix (16 + 48 * i + 16), byteArrayReadU64 ix (16 + 48 * i + 24),
    byteArrayReadU64 ix (16 + 48 * i + 32)⟩

def capped (asked maxFill : UInt64) : UInt64 := if asked ≤ maxFill then asked else maxFill

/-- Value at the mark of the first `n` asks that pass `pick`. -/
def value (ix : ByteArray) (maxFill : UInt64) (pick : UInt8 → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => value ix maxFill pick n +
      if pick (itemAt ix n).takerBuys then (capped (itemAt ix n).asked maxFill).toNat * (itemAt ix n).mark.toNat else 0

/-- The half-spread after the discount for asks on both sides. -/
def halfAfter (h mine other : Nat) : Nat :=
  if mine = 0 ∨ other = 0 then h else h - (if mine ≤ other then h / 2 else h / 2 * other / mine)

def isListed (table : ByteArray) (market : UInt64) : Bool :=
  (List.range (byteArrayRead table 201).toNat).any fun k => byteArrayReadU64 table (208 + 8 * k) == market

/-- Price and quantity for an accepted ask: the distance from the mark is the half-spread plus quantity times impact,
at most the band. -/
def answerE (takerBuys : UInt8) (mark band qty impact : UInt64) (half : Nat) : Except UInt64 (UInt64 × UInt64) :=
  let move := qty.toNat * impact.toNat / POS_SCALE.toNat
  if ¬ half + move < 2 ^ 64 then .error Err.arithmeticOverflow
  else
    let delta := mark.toNat * min (half + move) band.toNat / BPS_DEN.toNat
    if ¬ delta < 2 ^ 64 then .error Err.arithmeticOverflow
    else if takerBuys ≠ 0 ∧ ¬ mark.toNat + delta < 2 ^ 64 then .error Err.arithmeticOverflow
    else
      let price := if takerBuys ≠ 0 then mark.toNat + delta else max 1 (mark.toNat - delta)
      if ¬ price ≤ MAX_PRICE.toNat then .error PErr.invalidParams
      else .ok (UInt64.ofNat price, qty)

/-- Price and quantity for ask `j`, or why there is none. -/
def quoteE (ix table : ByteArray) (count : UInt64) (j : Nat) : Except UInt64 (UInt64 × UInt64) := do
  let a := itemAt ix j
  if a.old ≠ 0 then .error PErr.oracleStale
  else if ¬(a.takerBuys ≤ 1 ∧ 0 < a.asked ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.band ≤ BPS_DEN) then
    .error PErr.invalidParams
  else if ¬ (byteArrayRead table 201).toNat ≤ 8 then .error marketNotAllowed
  else if isListed table a.market = false then .error marketNotAllowed
  else if ¬ (byteArrayReadU64 table 176).toNat ≤ 10000 then .error PErr.invalidParams
  else if ¬ ∀ i < count.toNat, (itemAt ix i).mark ≤ MAX_PRICE then .error PErr.invalidParams
  else
    let halfSpread := byteArrayReadU64 table 176
    let impact := byteArrayReadU64 table 184
    let maxFill := byteArrayReadU64 table 192
    let half := halfAfter halfSpread.toNat (value ix maxFill (· == a.takerBuys) count.toNat)
      (value ix maxFill (fun s => !(s == a.takerBuys)) count.toNat)
    let qty := capped a.asked maxFill
    answerE a.takerBuys a.mark a.band qty impact half

/-- The two words of quote `j`. -/
def quoteWords (j : UInt64) (q : UInt64 × UInt64) : Contract.Words := [(16 + j * 16, q.1), (24 + j * 16, q.2)]

/-- The context is account `context`; step `j` answers ask `j`. -/
@[inline, dsl_unroll] def quoteLoop {n : Nat} {α : Type} (context : Fin n) (count : α → UInt64) : Loop n α where
  table := context
  count := count
  step a ix j t := (quoteE ix t (count a) j).map fun q => DslLifecycle.applyWordsBytes t (quoteWords (.ofNat j) q)
  body a table ix j := quoteOne table ix (count a) j
  valid a x := UInt64.ofNat (x.acct context).data.size = 272 ∧ (count a).toNat ≤ 8 ∧
    16 + 48 * (count a).toNat ≤ x.ix.size

end Percolator.PropAmm
