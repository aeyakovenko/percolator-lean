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

/-- The units that a position of `raw` still has, rounded up: its side may have been cut. -/
@[inline, dsl_unroll] def unitsLeft (raw sideOi sideRaw : UInt64) : Scalar UInt64 :=
  if sideRaw == 0 then pure 0 else if sideOi >= sideRaw then pure raw else mulDivCeil raw sideOi sideRaw

/-- The margin of `units` at `price`, for `bps`, at least `least`. A side that was cut adds one part in two millions. -/
@[inline, dsl_unroll] def marginOf (raw units sideOi sideRaw price bps least : UInt64) : Scalar UInt64 := do
  if units == 0 then return if raw > 0 then least else 0
  let value ← mulDivCeil units price POS_SCALE
  let part ← mulDivCeil value bps BPS_DEN
  let extra := if sideRaw == 0 || sideOi >= sideRaw then 0 else (units - 1) / 2_000_000 + 1
  let sum ← Scalar.add part extra
  return if sum < least then least else sum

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
  let sideOi ← Query.word none (if long then Rec.Market.oiLongOff else Rec.Market.oiShortOff)
  let sideRaw ← Query.word none (if long then Rec.Market.rawBasisLongOff else Rec.Market.rawBasisShortOff)
  let raw ← Query.word (some pfl) (start + Rec.Leg.rawBasisOff)
  let least ← Query.word none Rec.Market.minMmOff
  let mmBps ← Query.word none Rec.Market.mmBpsOff
  let imBps ← Query.word none Rec.Market.imBpsOff
  let units ← (unitsLeft raw sideOi sideRaw).query
  let mm ← (marginOf raw units sideOi sideRaw price mmBps least).query
  let im ← (marginOf raw units sideOi sideRaw price imBps least).query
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
