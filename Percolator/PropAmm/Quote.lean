import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import Percolator.PropAmm
import Percolator.MatcherRequest
import Percolator.Matcher

/-! # Spike: the PropAMM's quote as a handler with a loop over the asks. No proofs yet. -/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.StepHandler Percolator
open Percolator.Matcher (Notional searchDiscount cappedFill checkMarketAllowedLoop)

/-- Value at the mark of the asks on side `side`, and of the others. -/
def sides (ix : Ptr) (maxFill i k : UInt64) (side : UInt8) (mine other : Notional) : SolanaM (Notional × Notional) := do
  if h : i < k then
    let item := ix + 16 + i * 48
    let takerBuys ← loadU8 item 0
    let asked ← loadU64 item 16
    let mark ← loadU64 item 24
    SolanaM.require (mark <= MAX_PRICE) Percolator.PErr.invalidParams
    let qty := cappedFill asked maxFill
    if takerBuys == side then sides ix maxFill (i + 1) k side (mine.addProduct qty mark) other
    else sides ix maxFill (i + 1) k side mine (other.addProduct qty mark)
  else return (mine, other)
termination_by (k.toNat - i.toNat)
decreasing_by all_goals
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

/-- The half-spread of the side whose value at the mark is `mine`: with asks on both sides it is reduced by half on the
smaller side, and on the bigger one in proportion smaller / bigger. -/
@[noinline] def discounted (halfSpread : UInt64) (mine other : Notional) : UInt64 :=
  if (mine.hi ||| mine.lo) == 0 || (other.hi ||| other.lo) == 0 then halfSpread
  else
    let half := halfSpread / 2
    if mine.le other then halfSpread - half
    else halfSpread - searchDiscount mine (other.scale half) half 0 4096

@[noinline] def halfOf (ix : Ptr) (maxFill count halfSpread : UInt64) (takerBuys : UInt8) : SolanaM UInt64 := do
  let (mine, other) ← sides ix maxFill 0 count takerBuys ⟨0, 0⟩ ⟨0, 0⟩
  return discounted halfSpread mine other

/-- The mark moved by `distance`, against the taker. -/
@[noinline] def priceAt (mark distance : UInt64) (takerBuys : UInt8) : SolanaM UInt64 := do
  let delta ← mulDiv64 mark distance Percolator.BPS_DEN
  if takerBuys != 0 then checkedAdd64 mark delta
  else return (if mark > delta then mark - delta else 1)

/-- Answer ask `j` into quote `j` of the context at `d`. -/
@[noinline] def quoteOne (d ix : Ptr) (count j : UInt64) : SolanaM Unit := do
  let item := ix + 16 + j * 48
  let takerBuys ← loadU8 item 0
  let old ← loadU8 item 1
  let market ← loadU64 item 8
  let asked ← loadU64 item 16
  let mark ← loadU64 item 24
  let band ← loadU64 item 32
  SolanaM.require (old == 0) Percolator.PErr.oracleStale
  SolanaM.require (asked > 0 && mark > 0 && mark <= MAX_PRICE) Percolator.PErr.invalidParams
  let allowed := (← loadU8 d 201).toUInt64
  checkMarketAllowedLoop d market 0 allowed
  let halfSpread ← loadU64 d 176
  let impact ← loadU64 d 184
  let maxFill ← loadU64 d 192
  let half ← halfOf ix maxFill count halfSpread takerBuys
  let qty := cappedFill asked maxFill
  let move ← mulDiv64 qty impact Percolator.POS_SCALE
  let raw ← checkedAdd64 half move
  let distance := if raw > band then band else raw
  let price ← priceAt mark distance takerBuys
  SolanaM.require (price <= MAX_PRICE) Percolator.PErr.invalidParams
  storeU64 d (16 + j * 16) price
  storeU64 d (24 + j * 16) qty

structure Quoting where
  (number count : UInt64)

@[inline] def quoteHandler : Handler 1 (Fin 1) 64 Quoting Quoting where
  targets := fun _ => 0
  specs := [(0, Context.accountOf contextSize { writable := true })]
  read := do
    Query.check ((← Context.q.paused 0) == 0) Percolator.Matcher.MErr.paused
    let count := (← Query.argByteAt 1).toUInt64
    Query.check (1 <= count && count <= 8 && 16 + count * 48 <= (← Query.ixLen)) Err.invalidInstructionData
    let allowed := (← Context.q.allowedCount 0).toUInt64
    Query.check (allowed >= 1 && allowed <= 8) Percolator.Matcher.MErr.marketNotAllowed
    return ⟨← Query.arg 8, count⟩
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ r => Context.set [.header 0, .seq r.number]
  event := fun _ now _ => ⟨2, now, 0, 0, 0⟩

@[inline, dsl_unroll] def quoteLoop : Loop 1 Quoting where
  table := 0
  count := Quoting.count
  step _ _ _ t := .ok t
  body a table ix j := quoteOne table ix a.count j

@[inline, dsl_unroll] def quoteSteps : UInt64 → Handler 1 (Fin 1) 64 Quoting Quoting :=
  withLoop (fun _ => quoteHandler) quoteLoop

def quoteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry quoteSteps getClockSlot PErr.aliasedAccounts input

def spikeRows : CheckedDispatch.OpcodeRows :=
  [(1, CheckedDispatch.exactly 2 updateEntry), (2, CheckedDispatch.exactly 1 quoteEntry)]

def spikeEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows spikeRows PErr.invalidInstruction input)

end Percolator.PropAmm
