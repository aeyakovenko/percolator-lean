import Percolator.Oracle.Impl.Ewma

/-!
# Percolator.Oracle.Impl.EwmaInitPlan

The numeric checks of `InitEwmaOracle`: what the creator asks for, against what the market holds.
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.OracleAdapter

/-- What the creator chooses. -/
structure InitArgs where
  feedKind : UInt8
  band : UInt16
  maxAge : UInt64
  maxConf : UInt64
  horizon : UInt64
  maxDrift : UInt64

/-- What the market says. -/
structure InitMkt where
  mark : UInt64
  maxMove : UInt64
  imBps : UInt64
  mmBps : UInt64
  tradeFee : UInt64
  funding : UInt64

/-- A feed format that a crank can read. -/
@[inline] def hasHandler (kind : UInt8) : Bool :=
  kind == FEED_CUSTOM || kind == FEED_PYTH_V2 || kind == FEED_CHAINLINK || kind == FEED_SWITCHBOARD

/-- Accepts the choices for this market, and returns the funding decay in slots. -/
@[inline] def initPlan (a : InitArgs) (m : InitMkt) : Query.Scalar UInt64 := do
  -- the market: no price yet (0), or price and step in the range a crank accepts
  Query.Scalar.require ((m.mark == 0 || m.mark >= BPS_DEN) && m.mark <= MAX_PRICE &&
    m.maxMove >= 2 && m.maxMove <= BPS_DEN) PErr.invalidParams
  -- margins and the after-hours band
  Query.Scalar.require (m.mmBps <= m.imBps && m.imBps <= BPS_DEN) PErr.invalidParams
  Query.Scalar.require (a.band != 0 &&
    a.band.toUInt64 * (BPS_DEN + m.mmBps) <= (m.imBps - m.mmBps) * BPS_DEN) PErr.invalidParams
  -- the live feed
  Query.Scalar.require (hasHandler a.feedKind) OErr.badFeedFormat
  Query.Scalar.require (a.maxAge >= 1 && a.maxAge <= 9000 && a.maxConf <= BPS_DEN &&
    a.horizon >= 1 && a.horizon <= MAX_MARK_HORIZON_SLOTS && a.maxDrift <= MAX_STALENESS) PErr.invalidParams
  -- moving the price with the feed down must not pay, after fees
  let maxFund := (m.funding >>> 32) &&& 0xFFFF
  let decay := (m.funding >>> 48) &&& 0xFFFF
  Query.Scalar.require (m.funding != 0 && m.tradeFee > 0 && m.tradeFee <= BPS_DEN && decay >= 1 &&
    m.maxMove <= maxFund && maxFund <= MAX_FUND_8H_BPS) EErr.badFeeBudget
  Query.Scalar.require (evBudgetOkU64 m.maxMove maxFund decay m.tradeFee a.horizon) EErr.badFeeBudget
  return decay

end Percolator.EwmaOracle
