import Percolator.Layout
import LeanSVM.Verify.DslArith

/-!
# The trade itself, without accounts and pointers

`openBoth` is one trade in which the buyer goes (further) long and the seller (further) short, in a market whose
sides were never cut by a liquidation. The handler checks the accounts, reads the numbers, runs `openBoth` and
writes the numbers back. The handler also checks the initial margin over all positions and moves the DEX totals and
the premium average. All arithmetic refuses on overflow and on a negative result.
-/
namespace Percolator.Core.Impl.TradeStep

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator

/-- Numbers of the market that a trade only reads. -/
structure Terms where
  (mark kLong kShort imBps mmBps feeBps minMargin maxContracts lendBps : UInt64)

/-- Numbers of the market that a trade changes. -/
structure Pool where
  /-- Contracts held long and short, and the number of open legs. -/
  (longs shorts openLegs : UInt64)
  /-- Money: losses waiting for winners, insurance, and fees. -/
  (cash insurance fees : UInt64)
  /-- Gains owed to traders and not yet paid. -/
  owed : UInt64
  /-- Insurance lent to pay winners early; and the running totals lent and repaid (these two may wrap). -/
  (lent lentEver repaidEver : UInt64)

/-- One trader's numbers. `cash` is the free money plus the margin locked for this market. -/
structure Trader where
  (cash size entryK unpaid : UInt64)
  /-- Initial and maintenance margin of this position, and the initial margin of all others. -/
  (im mm : UInt64)

@[inline] def least (a b : UInt64) : UInt64 := if a ≤ b then a else b
/-- `a - b`, or 0 if `b` is larger. -/
@[inline] def excess (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0

/-- Book the old position's gain or loss up to counter `k`. A loss uses up unpaid gains, then cash. What it takes
    from cash first repays the insurance and then waits in the pool for winners. -/
@[inline] def settle (k : UInt64) (p : Pool) (x : Trader) : Scalar (Pool × Trader) := do
  let won ← mulDivFloor x.size (excess k x.entryK) (POS_SCALE * K_SCALE)
  let lost ← mulDivCeil x.size (excess x.entryK k) (POS_SCALE * K_SCALE)
  let gains ← checkedAdd x.unpaid won
  let owed ← checkedAdd p.owed won
  let fromGains := least lost gains
  let fromCash := lost - fromGains
  let repaid := least fromCash p.lent
  let left ← checkedSub owed fromGains
  let cash ← checkedSub x.cash fromCash PErr.insufficientMargin
  let insurance ← checkedAdd p.insurance repaid
  let waiting ← checkedAdd p.cash (fromCash - repaid)
  return ({ p with owed := left, cash := waiting, insurance, lent := p.lent - repaid,
                   repaidEver := p.repaidEver + repaid },
          { x with cash, entryK := k, unpaid := gains - fromGains })

/-- Pay the trader's gains if the pool can pay everything it owes. Insurance may be lent for this, up to the
    market's limit. Otherwise nothing is paid now. -/
@[inline] def payGains (t : Terms) (p : Pool) (x : Trader) : Scalar (Pool × Trader) := do
  let all ← checkedAdd p.insurance p.lent
  let limit ← bpsFloor all t.lendBps
  let funds ← checkedAdd p.cash (least p.insurance (excess limit p.lent))
  let paid := if p.owed ≤ funds then x.unpaid else 0
  let fromPool := least paid p.cash
  let lent := paid - fromPool
  let insurance ← checkedSub p.insurance lent
  let owed ← checkedSub p.owed paid
  let cash ← checkedAdd x.cash paid
  return ({ p with owed, cash := p.cash - fromPool, insurance, lent := p.lent + lent, lentEver := p.lentEver + lent },
          { x with cash, unpaid := x.unpaid - paid })

/-- `bps` of the value of `size` contracts at the mark, both rounded up. -/
@[inline] def shareOfValue (t : Terms) (size bps : UInt64) : Scalar UInt64 := do
  let value ← mulDivCeil size t.mark POS_SCALE
  bpsCeil value bps

/-- Take the money, add the contracts and set the margins. The maintenance margin must be there in cash. -/
@[inline] def grow (t : Terms) (x : Trader) (qty gets pays : UInt64) : Scalar Trader := do
  let more ← checkedAdd x.cash gets
  let cash ← checkedSub more pays PErr.insufficientFunds
  let size ← checkedAdd x.size qty
  let value ← mulDivCeil size t.mark POS_SCALE
  let mm ← bpsCeil value t.mmBps
  let im ← bpsCeil value t.imBps
  let mm := if t.minMargin ≤ mm then mm else t.minMargin
  let im := if t.minMargin ≤ im then im else t.minMargin
  Scalar.require (mm ≤ cash) PErr.insufficientMargin
  return { x with cash, size, mm, im }

/-- The buyer buys `qty` contracts from the seller at `price`, and both positions grow. -/
@[inline] def openBoth (t : Terms) (qty price : UInt64) (p : Pool) (buyer seller : Trader) :
    Scalar (Pool × Trader × Trader) := do
  Scalar.require (0 < qty) PErr.invalidParams
  -- The price is close to the mark.
  let gap := excess price t.mark + excess t.mark price
  let spread ← checkedSub t.imBps t.mmBps
  let maxGap ← bpsFloor t.mark spread
  Scalar.require (gap ≤ maxGap) PErr.execPriceClamp
  -- The old positions are settled first, the buyer's before the seller's.
  let (p, buyer') ← settle t.kLong p buyer
  let (p, buyer') ← payGains t p buyer'
  let (p, seller') ← settle t.kShort p seller
  let (p, seller') ← payGains t p seller'
  -- The market has room.
  let longs ← checkedAdd p.longs qty
  let shorts ← checkedAdd p.shorts qty
  let value ← mulDivCeil (if shorts ≤ longs then longs else shorts) t.mark POS_SCALE
  Scalar.require (longs ≤ t.maxContracts && shorts ≤ t.maxContracts && value ≤ MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  -- One trader pays the other the price difference, and both pay the fee.
  let diff ← mulDivCeil qty gap POS_SCALE
  let fee ← shareOfValue t qty t.feeBps
  let buyerPays := if t.mark ≤ price then diff else 0
  let sellerPays := diff - buyerPays
  let buyerOut ← checkedAdd fee buyerPays
  let sellerOut ← checkedAdd fee sellerPays
  let buyer' ← grow t buyer' qty sellerPays buyerOut
  let seller' ← grow t seller' qty buyerPays sellerOut
  let bothFees ← checkedAdd fee fee
  let fees ← checkedAdd p.fees bothFees
  let openLegs ← checkedAdd p.openLegs
    ((if buyer.size = 0 then 1 else 0) + (if seller.size = 0 then 1 else 0))
  return ({ p with longs, shorts, fees, openLegs }, buyer', seller')

end Percolator.Core.Impl.TradeStep
