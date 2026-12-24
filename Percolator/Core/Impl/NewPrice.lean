import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Records

/-! Core Op 4: the price key of a market gives the price. -/
set_option autoImplicit false

namespace Percolator.Core.Impl
open Percolator

/-- The remembered premium goes back to neutral in a straight line. -/
@[inline] def oraclePremiumPure (empty : Bool) (cfg dt stored : UInt64) : UInt64 :=
  let slots := (cfg >>> 48) &&& 0xFFFF
  if empty then PREM_ZERO
  else if slots == 0 || dt == 0 then stored
  else if dt >= slots || stored == 0 then PREM_ZERO
  else if stored >= PREM_ZERO then PREM_ZERO + (stored - PREM_ZERO) * (slots - dt) / slots
  else PREM_ZERO - (PREM_ZERO - stored) * (slots - dt) / slots

end Percolator.Core.Impl

namespace Percolator.Core.Impl.NewPrice
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Impl
open Percolator.Rec (Market)

accounts Oracle := mkt, oracle

/-- What Op 4 reads. -/
structure Seen where
  price : UInt64
  side : UInt8
  (funding last old maxMove cfg : UInt64)
  (oiLong oiShort rawLong rawShort kLong kShort remLong remShort premium : UInt64)

/-- What Op 4 computes. -/
structure Moved where
  (kLong kShort remLong remShort premium : UInt64)

/-- Nobody holds anything. -/
@[inline] def Seen.empty (s : Seen) : Bool := s.oiLong == 0 && s.oiShort == 0 && s.rawLong == 0 && s.rawShort == 0

/-- With positions the price moves at most by the budget, and the funding takes from what is left of it. -/
@[inline] def withinBudget (s : Seen) (now diff : UInt64) : Query.Scalar Unit :=
  condScalar s.empty (Scalar.require (s.side == 0 && s.funding == 0) PErr.oracleClamp) do
    let step := if now == s.last + 1 && s.maxMove > 1 then s.maxMove >>> 1 else s.maxMove
    let budget ← Scalar.mulDiv s.old step BPS_DEN
    Scalar.require (diff <= budget) PErr.oracleClamp
    condScalar (s.cfg == 0) (Scalar.require (s.side == 0 && s.funding == 0) PErr.oracleClamp) do
      -- funding is in index units, `K_SCALE` of them to a price unit
      let most ← checkedMul budget K_SCALE Err.arithmeticOverflow
      let left := most - diff * K_SCALE
      let dt := now - s.last
      let counted := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
      let cap ← Scalar.mulDiv s.old (((s.cfg >>> 32) &&& 0xFFFF) * 100 * counted * K_SCALE)
        (POS_SCALE * SLOTS_PER_8H)
      Scalar.require (s.side <= 1 && s.funding <= (if cap < left then cap else left)) PErr.oracleClamp

/-- A choice as a call: several choices on one condition do not certify inline. -/
@[noinline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/-- The new index and remainder of one side. `rem` of `raw` parts of the next unit of index are owed to the side.
Afterwards `raw * index + rem` is larger by `oi * step` if the side wins, smaller by it if it pays, and `rem < raw`.
A side that nobody holds moves by `step` and keeps nothing. -/
@[inline] def side (wins : Bool) (step oi raw k rem : UInt64) : Query.Scalar (UInt64 × UInt64) := do
  let parts := choose (raw == 0) 1 raw
  -- a winner gets at most a full step per unit
  let contracts := choose (raw == 0 || (wins && raw < oi)) parts oi
  let q ← Scalar.mulDiv contracts step parts
  let m := contracts * step - q * parts
  -- a change of the units may have left more than the side can be owed
  let r := choose (rem < parts) rem (parts - 1)
  let carry := if wins then parts - r <= m else r < m
  let moved ← Scalar.add q (choose carry 1 0)
  let left := choose wins (choose carry (m - (parts - r)) (m + r)) (choose carry (parts - (m - r)) (r - m))
  Scalar.require (moved <= choose wins (0xFFFFFFFFFFFFFFFF - k) k) Err.arithmeticOverflow
  return (choose wins (k + moved) (k - moved), left)

/-- Op 4. `step` is what a long position of one coin wins or loses, in index units: the price change, and the
funding. -/
@[inline] def move (s : Seen) (now : UInt64) : Query.Scalar Moved := do
  Scalar.require (now > s.last) PErr.oracleSameSlot
  Scalar.require (s.price > 0 && s.price <= MAX_PRICE) PErr.invalidParams
  let rises := s.price >= s.old
  let diff := if rises then s.price - s.old else s.old - s.price
  withinBudget s now diff
  let moved ← checkedMul diff K_SCALE Err.arithmeticOverflow
  let largest := if s.oiLong > s.oiShort then s.oiLong else s.oiShort
  Scalar.require ((← mulDivCeil largest s.price POS_SCALE) <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  let shortsPay := s.side != 0
  let longsWin := if rises == shortsPay then rises else if rises then moved >= s.funding else s.funding > moved
  let step := if rises == shortsPay then moved + s.funding
    else if moved >= s.funding then moved - s.funding else s.funding - moved
  let premium := oraclePremiumPure s.empty s.cfg (now - s.last) s.premium
  let long ← side longsWin step s.oiLong s.rawLong s.kLong s.remLong
  let short ← side (!longsWin) step s.oiShort s.rawShort s.kShort s.remShort
  return ⟨long.1, short.1, long.2, short.2, premium⟩

open Oracle in
/-- Op 4. -/
@[inline] def newPrice (_ : UInt64) : Handler 1 (Fin Oracle.count) 18 Seen Moved where
  targets := fun _ => mkt
  specs := [(mkt, Market.account { writable := true }), (oracle, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 18) Err.invalidInstructionData
    check ((← Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
    check (← same (Market.q.oracleAuth mkt) (.account oracle)) PErr.unauthorized
    return { price := ← arg 1, side := ← argByteAt 9, funding := ← arg 10
             last := ← Market.q.lastOracleSlot mkt, old := ← Market.q.markPrice mkt
             maxMove := ← Market.q.maxMoveBps mkt, cfg := ← Market.q.fundingCfg mkt
             oiLong := ← Market.q.oiLong mkt, oiShort := ← Market.q.oiShort mkt
             rawLong := ← Market.q.rawBasisLong mkt, rawShort := ← Market.q.rawBasisShort mkt
             kLong := ← Market.q.kLong mkt, kShort := ← Market.q.kShort mkt
             remLong := ← Market.q.remLong mkt, remShort := ← Market.q.remShort mkt
             premium := ← Market.q.premiumEwma mkt }
  compute := move
  fields := fun _ s now m => Market.set
    [.kLong m.kLong, .kShort m.kShort, .remLong m.remLong, .remShort m.remShort,
      .premiumEwma m.premium, .markPrice s.price, .lastOracleSlot now]
  event := fun s now _ => ⟨4, now, s.price, 0, 0⟩

def priceEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly newPrice LeanSVM.getClockSlot 1 input

end Percolator.Core.Impl.NewPrice
