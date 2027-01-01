import Percolator.Core.Impl.Portfolio
import Percolator.Records
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.QueryTrailing

/-!
# One position of a portfolio, checked against its market

The markets are passed after the declared accounts, in any order.
-/
namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith (mulDivCeil)
open Percolator
variable {ι : Type} {l : Nat}

/-- The contracts of a position, rounded up, as `Settle.contractsOf`. -/
@[inline, dsl_unroll] def contractsUp (qty factor sideFactor : UInt64) : Scalar UInt64 := do
  if qty == 0 then return 0
  let parts ← Scalar.ite (sideFactor = factor) (pure qty) (mulDivCeil qty sideFactor factor)
  mulDivCeil parts 1 PARTS

/-- The margin of a position of `contracts` at `price`, for `bps`, at least `least`; none without a position. -/
@[inline, dsl_unroll] def marginOf (qty contracts price bps least : UInt64) : Scalar UInt64 := do
  if qty == 0 then return 0
  let value ← mulDivCeil contracts price POS_SCALE
  let part ← mulDivCeil value bps BPS_DEN
  return if part < least then least else part

/-- The position that starts at byte `at` of the portfolio is settled, its lock is full, and the price of its market is
    young. Role `none` is the market. -/
@[inline, dsl_unroll] def positionReady (pfl : ι) (now start : UInt64) : Query (Option ι) l Unit := do
  let side ← Query.byte (some pfl) (start + Rec.Leg.sideOff)
  let long := side == SIDE_LONG
  let index ← Query.word none (if long then Rec.Market.kLongOff else Rec.Market.kShortOff)
  let entry ← Query.word (some pfl) (start + Rec.Leg.entryKOff)
  Query.check (entry == index) PErr.stalePortfolioLeg
  let price ← Query.word none Rec.Market.markPriceOff
  let last ← Query.word none Rec.Market.lastOracleSlotOff
  let limit ← Query.word none Rec.Market.maxStalenessOff
  let status ← Query.byte none Rec.Market.statusOff
  Query.check (status != STATUS_ACTIVE || Portfolio.young price now last limit) PErr.stalePortfolioLeg
  let sideFactor ← Query.word none (if long then Rec.Market.factorLongOff else Rec.Market.factorShortOff)
  let qty ← Query.word (some pfl) (start + Rec.Leg.qtyOff)
  let factor ← Query.word (some pfl) (start + Rec.Leg.factorOff)
  let least ← Query.word none Rec.Market.minMmOff
  let mmBps ← Query.word none Rec.Market.mmBpsOff
  let imBps ← Query.word none Rec.Market.imBpsOff
  let contracts ← (contractsUp qty factor sideFactor).query
  let mm ← (marginOf qty contracts price mmBps least).query
  let im ← (marginOf qty contracts price imBps least).query
  let mmNow ← Query.word (some pfl) (start + Rec.Leg.cachedMmOff)
  let imNow ← Query.word (some pfl) (start + Rec.Leg.cachedImOff)
  let locked ← Query.word (some pfl) (start + Rec.Leg.lockedMmOff)
  Query.check (mmNow == mm) PErr.stalePortfolioLeg
  Query.check (imNow == im) PErr.stalePortfolioLeg
  Query.check (locked >= mm) PErr.insufficientMargin

/-- Nothing to check in an empty place. An open position needs its market. -/
@[inline, dsl_unroll] def placeReady (pfl : ι) (now start : UInt64) : Query ι l Unit := do
  let active ← Query.byte pfl (start + Rec.Leg.activeOff)
  let side ← Query.byte pfl (start + Rec.Leg.sideOff)
  Query.branch (active != 0 && side != SIDE_FLAT)
    (findTrailing (.field pfl (start + Rec.Leg.marketOff)) PErr.stalePortfolioLeg PErr.aliasedAccounts
      (Rec.Market.account {}) (positionReady pfl now start))
    (Query.pure ())

/-- All eight places, for a function that gets only the portfolio and the markets. -/
def placesSpec (now : UInt64) : Query Unit 0 Unit := do
  placeReady () now (Rec.Portfolio.placeOff 0)
  placeReady () now (Rec.Portfolio.placeOff 1)
  placeReady () now (Rec.Portfolio.placeOff 2)
  placeReady () now (Rec.Portfolio.placeOff 3)
  placeReady () now (Rec.Portfolio.placeOff 4)
  placeReady () now (Rec.Portfolio.placeOff 5)
  placeReady () now (Rec.Portfolio.placeOff 6)
  placeReady () now (Rec.Portfolio.placeOff 7)

end Percolator.Core.Impl
