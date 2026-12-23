import Percolator.Core.Impl.Settle

/-!
# The trade itself, without accounts and pointers

`openBoth` is one trade in which the buyer goes (further) long and the seller (further) short, in a market whose
sides were never cut by a liquidation. The handler checks the accounts, reads the numbers, runs `openBoth` and
`movePremium`, and writes the numbers back. The handler also checks the initial margin over all positions and moves
the DEX totals. All arithmetic refuses on overflow and on a negative result.
-/
namespace Percolator.Core.Impl.TradeStep

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (least greatest excess Side Pool Trader settle payGains shareOfValue setMargins)

/-- Numbers of the market that a trade only reads. -/
structure Terms extends Settle.Terms where
  (feeBps maxContracts maxMoveBps : UInt64)
  /-- The market keeps a premium average. -/
  premium : Bool

/-- Numbers of the market that a trade changes. -/
structure Book where
  (long short : Side)
  money : Pool
  (openLegs fees : UInt64)

/-- Settle the old position and pay its gains. A trader who cannot pay a loss cannot trade. -/
@[inline] def bringUpToDate (t : Terms) (k : UInt64) (p : Pool) (x : Trader) : Scalar (Pool × Trader) := do
  let (p, x, unpayable) ← settle k p x
  Scalar.require (unpayable = 0) PErr.insufficientMargin
  payGains t.toTerms p x

/-- Take the money, add the contracts and set the margins. The maintenance margin must be there in cash. -/
@[inline] def grow (t : Terms) (side : Side) (x : Trader) (qty gets pays : UInt64) : Scalar Trader := do
  let more ← checkedAdd x.cash gets
  let cash ← checkedSub more pays PErr.insufficientFunds
  let units ← checkedAdd x.units qty
  let x ← setMargins t.toTerms side { x with cash, units }
  Scalar.require (x.mm ≤ x.cash) PErr.insufficientMargin
  return x

/-- The buyer buys `qty` contracts from the seller at `price`, and both positions grow. -/
@[inline] def openBoth (t : Terms) (qty price : UInt64) (m : Book) (buyer seller : Trader) :
    Scalar (Book × Trader × Trader) := do
  Scalar.require (0 < qty) PErr.invalidParams
  -- The price is close to the mark.
  let gap := excess price t.mark + excess t.mark price
  let spread ← checkedSub t.imBps t.mmBps
  let maxGap ← bpsFloor t.mark spread
  Scalar.require (gap ≤ maxGap) PErr.execPriceClamp
  -- The old positions are settled first, the buyer's before the seller's.
  let (p, buyer') ← bringUpToDate t m.long.k m.money buyer
  let (p, seller') ← bringUpToDate t m.short.k p seller
  -- The market has room.
  let longs ← checkedAdd m.long.contracts qty
  let shorts ← checkedAdd m.short.contracts qty
  let value ← mulDivCeil (greatest longs shorts) t.mark POS_SCALE
  Scalar.require (longs ≤ t.maxContracts && shorts ≤ t.maxContracts && value ≤ MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  let long := { m.long with contracts := longs, units := longs }
  let short := { m.short with contracts := shorts, units := shorts }
  -- One trader pays the other the price difference, and both pay the fee.
  let diff ← mulDivCeil qty gap POS_SCALE
  let fee ← shareOfValue t.mark qty t.feeBps
  let buyerPays := if t.mark ≤ price then diff else 0
  let sellerPays := diff - buyerPays
  let buyerOut ← checkedAdd fee buyerPays
  let sellerOut ← checkedAdd fee sellerPays
  let buyer' ← grow t long buyer' qty sellerPays buyerOut
  let seller' ← grow t short seller' qty buyerPays sellerOut
  let bothFees ← checkedAdd fee fee
  let fees ← checkedAdd m.fees bothFees
  let openLegs ← checkedAdd m.openLegs
    ((if buyer.units = 0 then 1 else 0) + (if seller.units = 0 then 1 else 0))
  return ({ long, short, money := p, openLegs, fees }, buyer', seller')

/-- The market's premium average after a trade of `qty` at `price`, when `contracts` are then open on a side. It is
    the usual distance of trade prices from the mark in millionths, stored as `PREM_ZERO` plus or minus the distance.
    A trade pulls it towards its own distance, by the trade's share of the open contracts and by a quarter at most.
    Without a fee, or in a market that does not keep it, it does not move. -/
@[inline] def movePremium (t : Terms) (qty contracts price old : UInt64) : UInt64 :=
  let gap := excess price t.mark + excess t.mark price
  let distance := least (gap * POS_SCALE / t.mark) (t.maxMoveBps * 100)
  let target := if t.mark ≤ price then PREM_ZERO + distance else PREM_ZERO - distance
  let weight := least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6
  if t.feeBps = 0 || !t.premium then old
  else if old ≤ target then old + (target - old) * weight / POS_SCALE
  else old - (old - target) * weight / POS_SCALE

end Percolator.Core.Impl.TradeStep
