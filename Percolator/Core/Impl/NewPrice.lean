import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import Percolator.Records
import Percolator.Core.Impl.Funding
import Percolator.Core.Impl.NewMoney

/-! Core Op 4: the price key of a market gives the price. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.NewPrice
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Impl
open Percolator.Rec (Market)

accounts Oracle := mkt, oracle

/-- What Op 4 reads. -/
structure Seen where
  (price last old maxMove cfg : UInt64)
  (oiLong oiShort holdersLong holdersShort factorLong factorShort : UInt64)
  (kLong kShort remLong remShort premium premiumSlot owed : UInt64)
  (newMoney : NewMoney)
  (hour : UInt64)

/-- What Op 4 computes. -/
structure Moved where
  (kLong kShort remLong remShort owed : UInt64)
  (newMoney : NewMoney)

/-- Nobody holds anything. -/
@[inline] def Seen.empty (s : Seen) : Bool :=
  s.oiLong == 0 && s.oiShort == 0 && s.holdersLong == 0 && s.holdersShort == 0

/-- With positions the price moves at most by the budget. What the move leaves of it, in index units, is the room for
funding; an empty market has none. -/
@[inline] def withinBudget (s : Seen) (now diff : UInt64) : Query.Scalar UInt64 :=
  Query.Scalar.ite s.empty (Query.Scalar.pure 0) do
    let step := if now == s.last + 1 && s.maxMove > 1 then s.maxMove >>> 1 else s.maxMove
    let budget ← Scalar.mulDiv s.old step BPS_DEN
    Scalar.require (diff <= budget) PErr.oracleClamp
    let most ← checkedMul budget K_SCALE Err.arithmeticOverflow
    return most - diff * K_SCALE

/-- A choice as a call: several choices on one condition do not certify inline. -/
@[noinline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/-- The new index and remainder of one side. A position reads the index at the factor it was written with, so the index
of a cut side moves by the step times the side's factor. `rem` parts of the next unit of index are left over for the
side. Afterwards `FACTOR_ONE * index + rem` is larger by `factor * step` if the side wins, smaller by it if it pays,
and again `rem < FACTOR_ONE`. -/
@[inline] def side (wins : Bool) (step factor k rem : UInt64) : Query.Scalar (UInt64 × UInt64) := do
  let q ← Scalar.mulDiv factor step FACTOR_ONE
  -- what is left of one unit; the two products may wrap, their difference is below `FACTOR_ONE`
  let m := factor * step - q * FACTOR_ONE
  let carry := if wins then FACTOR_ONE - rem <= m else rem < m
  let moved ← Scalar.add q (choose carry 1 0)
  let left := choose wins (choose carry (m - (FACTOR_ONE - rem)) (m + rem))
    (choose carry (FACTOR_ONE - (m - rem)) (rem - m))
  Scalar.require (moved <= choose wins (0xFFFFFFFFFFFFFFFF - k) k) Err.arithmeticOverflow
  return (choose wins (k + moved) (k - moved), left)

/-- Premium-slots for one index unit, times the mark. -/
@[inline] def PER_UNIT : UInt64 := PREM_FULL / K_SCALE * SLOTS_PER_8H

/-- Op 4. `step` is what a long position of one coin wins or loses, in index units: the price change, and the funding.
The funding is all that is owed at the old mark, but no more than the price move leaves of the step
(`Core/Audit/Funding.lean`). The rest stays owed, at most 80 hours of the largest premium. -/
@[inline] def move (s : Seen) (now : UInt64) : Query.Scalar Moved := do
  Scalar.require (now > s.last) PErr.oracleSameSlot
  Scalar.require (s.price > 0 && s.price <= MAX_PRICE) PErr.invalidParams
  let rises := s.price >= s.old
  let diff := if rises then s.price - s.old else s.old - s.price
  let room ← withinBudget s now diff
  let moved ← checkedMul diff K_SCALE Err.arithmeticOverflow
  let largest := if s.oiLong > s.oiShort then s.oiLong else s.oiShort
  Scalar.require ((← mulDivCeil largest s.price POS_SCALE) <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  let top := Funding.top s.cfg s.maxMove
  let owed := Funding.owedAt (Funding.speed s.cfg top) s.premium s.premiumSlot s.owed s.last now
  let amount := choose s.empty 0 (Funding.sizeOf owed)
  let shortsPay := choose (PREM_ZERO <= owed) 0 1 != 0
  let due ← Scalar.mulDiv amount s.old PER_UNIT
  let funding := choose (due <= room) due room
  -- its premium-slots, rounded up; the first price of a market has no old mark and no funding
  let charged ← mulDivCeil funding PER_UNIT (choose (s.old == 0) 1 s.old)
  let rest := amount - charged
  let most := top * (SLOTS_PER_8H * 10)
  let left := Funding.signed owed (choose (rest <= most) rest most)
  let longsWin := if rises == shortsPay then rises else if rises then moved >= funding else funding > moved
  let step := if rises == shortsPay then moved + funding
    else if moved >= funding then moved - funding else funding - moved
  let long ← side longsWin step s.factorLong s.kLong s.remLong
  let short ← side (!longsWin) step s.factorShort s.kShort s.remShort
  return ⟨long.1, short.1, long.2, short.2, left, s.newMoney.rolled s.hour⟩

open Oracle in
/-- Op 4. -/
@[inline] def newPrice (clock : Handler.ClockNow) : Handler 1 (Fin Oracle.count) 9 Seen Moved where
  targets := fun _ => mkt
  specs := [(mkt, Market.account { writable := true }), (oracle, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 9) Err.invalidInstructionData
    check ((← Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
    check (← same (Market.q.oracleAuth mkt) (.account oracle)) PErr.unauthorized
    return { price := ← arg 1
             last := ← Market.q.lastOracleSlot mkt, old := ← Market.q.markPrice mkt
             maxMove := ← Market.q.maxMoveBps mkt, cfg := ← Market.q.fundingCfg mkt
             oiLong := ← Market.q.oiLong mkt, oiShort := ← Market.q.oiShort mkt
             holdersLong := ← Market.q.holdersLong mkt, holdersShort := ← Market.q.holdersShort mkt
             factorLong := ← Market.q.factorLong mkt, factorShort := ← Market.q.factorShort mkt
             kLong := ← Market.q.kLong mkt, kShort := ← Market.q.kShort mkt
             remLong := ← Market.q.remLong mkt, remShort := ← Market.q.remShort mkt
             premium := ← Market.q.premiumEwma mkt, premiumSlot := ← Market.q.premiumSlot mkt
             owed := ← Market.q.fundingOwed mkt
             newMoney := ⟨← Market.q.newMoney mkt, ← Market.q.newNow mkt, ← Market.q.newWindow mkt⟩
             hour := clock.unixTime / 3600 }
  compute := move
  fields := fun _ s now m => Market.set
    [.kLong m.kLong, .kShort m.kShort, .remLong m.remLong, .remShort m.remShort,
      .fundingOwed m.owed, .markPrice s.price, .lastOracleSlot now,
      .newMoney m.newMoney.money, .newNow m.newMoney.now, .newWindow m.newMoney.window]
  event := fun s now _ => ⟨4, now, s.price, 0, 0⟩

end Percolator.Core.Impl.NewPrice
