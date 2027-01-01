import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslArith
import Percolator.Records
import Percolator.Core.Impl.Portfolio

/-!
# ClearDeadLeg (Op 13): close one position without a counterparty

Accounts: market, portfolio. Anybody may call. The position must be settled with its market (`entryK` is the market's
index), so no loss is open. In an active market it must be worth no contract; in a market that winds down any position
can be closed.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslLoop
open Percolator
open Percolator.Core
open Percolator.Rec (Market Portfolio)

accounts Clear := mkt, pfl

/-- Is place `j` the position in market `mid`? -/
@[inline] def isMine (mid j : UInt64) : Query (Fin Clear.count) 1 Bool := do
  let active ← Rec.Leg.qAt.active Clear.pfl (Portfolio.placeOff j)
  Query.branch (active != 0)
    (do return (← Rec.Leg.qAt.marketId Clear.pfl (Portfolio.placeOff j)) == mid)
    (Query.pure false)

/-- The first of the eight places with a position in market `mid`. -/
@[inline] def findPlace (mid : UInt64) : Query (Fin Clear.count) 1 UInt64 :=
  findMapList (isMine mid) Portfolio.placeOff (queryFail PErr.legNotFound) [0, 1, 2, 3, 4, 5, 6, 7]

/-- What Op 13 reads: the market's two sides, the position and the portfolio's sums. -/
structure Seen where
  (base word0 : UInt64)
  (side : UInt8)
  (entryK qty factor locked mm im gain : UInt64)
  (windsDown : Bool)
  (kLong kShort oiLong oiShort holdersLong holdersShort factorLong factorShort activeLegs : UInt64)
  (capital totalLocked totalMm totalIm : UInt64)

/-- What it computes: both sides of the market (one is unchanged) and the portfolio's sums. -/
structure Closed where
  (oiLong oiShort holdersLong holdersShort factorLong factorShort activeLegs : UInt64)
  (capital totalLocked totalMm totalIm : UInt64)

/-- A choice as a call: several choices on one condition do not certify inline. -/
@[noinline] def pick (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/-- The contracts of the position leave its side only if the market winds down. A side without positions gets factor
one, and without positions on either side the market counts no contract. -/
@[inline] def closeOne (s : Seen) : Scalar Closed := do
  let long := s.side == SIDE_LONG
  Scalar.require (s.entryK == pick long s.kLong s.kShort) PErr.stalePortfolioLeg
  let contracts := pick long s.oiLong s.oiShort
  let held ← Settle.contractsDown (pick long s.factorLong s.factorShort) s.qty s.factor
  Scalar.require (s.windsDown || held == 0) PErr.nonzeroOi
  let contracts' ← checkedSub contracts held
  let own ← checkedSub (pick long s.holdersLong s.holdersShort) 1
  let holdersLong := pick long own s.holdersLong
  let holdersShort := pick long s.holdersShort own
  let none_ := (holdersLong ||| holdersShort) == 0
  let activeLegs ← checkedSub s.activeLegs 1
  let capital ← checkedAdd s.capital s.locked
  let totalLocked ← checkedSub s.totalLocked s.locked
  let totalMm ← checkedSub s.totalMm s.mm
  let totalIm ← checkedSub s.totalIm s.im
  return ⟨pick none_ 0 (pick long contracts' s.oiLong), pick none_ 0 (pick long s.oiShort contracts'),
    holdersLong, holdersShort, pick (holdersLong == 0) FACTOR_ONE s.factorLong,
    pick (holdersShort == 0) FACTOR_ONE s.factorShort, activeLegs, capital, totalLocked, totalMm, totalIm⟩

/-- The position afterwards. Without an unpaid gain nothing is left of it. Otherwise it is flat (byte 1 of its first
    word is the side) and keeps the gain. -/
@[inline] def placeAfter (s : Seen) (next : Writes) : Writes :=
  condWrites (s.gain == 0)
    (Rec.Leg.initAt s.base (default : Rec.Leg) next)
    (Rec.Leg.setAt s.base [.raw0 (s.word0 &&& ~~~((0xFF : UInt64) <<< 8)), .qty 0, .lockedMm 0, .cachedMm 0,
      .cachedIm 0] next)

open Clear in
/-- Op 13. Data: `[13]`. -/
@[inline] def clear (_ : UInt64) : Handler 2 (Fin Clear.count) 1 Seen Closed where
  targets := fun i => if i = 0 then mkt else pfl
  specs := [(mkt, Market.account { writable := true }),
    (pfl, Portfolio.accountOf Portfolio.accountSize { writable := true })]
  distinct := [(mkt, pfl), (pfl, mkt)]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    let status ← Market.q.status mkt
    check (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus
    let base ← findPlace (← Market.q.marketId mkt)
    check (← same (Rec.Leg.qAt.market pfl base) (.account mkt)) PErr.marketMismatch
    let side ← Rec.Leg.qAt.side pfl base
    check (side != SIDE_FLAT) PErr.invalidSide
    return { base, side, word0 := ← Rec.Leg.qAt.raw0 pfl base
             entryK := ← Rec.Leg.qAt.entryK pfl base, qty := ← Rec.Leg.qAt.qty pfl base
             factor := ← Rec.Leg.qAt.factor pfl base
             locked := ← Rec.Leg.qAt.lockedMm pfl base, mm := ← Rec.Leg.qAt.cachedMm pfl base
             im := ← Rec.Leg.qAt.cachedIm pfl base, gain := ← Rec.Leg.qAt.posPnl pfl base
             windsDown := status == STATUS_WINDDOWN
             kLong := ← Market.q.kLong mkt, kShort := ← Market.q.kShort mkt
             oiLong := ← Market.q.oiLong mkt, oiShort := ← Market.q.oiShort mkt
             holdersLong := ← Market.q.holdersLong mkt, holdersShort := ← Market.q.holdersShort mkt
             factorLong := ← Market.q.factorLong mkt, factorShort := ← Market.q.factorShort mkt
             activeLegs := ← Market.q.activeLegs mkt
             capital := ← Portfolio.q.capital pfl, totalLocked := ← Portfolio.q.totalLockedMm pfl
             totalMm := ← Portfolio.q.totalMm pfl, totalIm := ← Portfolio.q.totalIm pfl }
  compute := fun s _ => closeOne s
  fields := fun i s _ n =>
    if i = 0 then
      Market.set [.oiLong n.oiLong, .oiShort n.oiShort, .holdersLong n.holdersLong, .holdersShort n.holdersShort,
        .factorLong n.factorLong, .factorShort n.factorShort, .activeLegs n.activeLegs]
    else Portfolio.set [.capital n.capital, .totalLockedMm n.totalLocked, .totalMm n.totalMm, .totalIm n.totalIm]
      (placeAfter s .nil)
  event := fun s slot _ => ⟨13, slot, s.qty, 0, 0⟩

end Percolator.Core.Impl.ClearPosition
