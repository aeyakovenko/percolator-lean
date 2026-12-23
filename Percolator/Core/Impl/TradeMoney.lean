import Percolator.Core.Impl.TradeStep

/-!
# The money of one fill, without accounts and pointers

One fill can do three things: both traders close, one trader hands his position to the other, both open. It is split
once, and its money is booked once: one price difference for the whole quantity, and one fee for each trader. So the
split costs nobody anything. Both portfolios are up to date before; nothing is settled here.
-/
namespace Percolator.Core.Impl.TradeMoney

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (least greatest excess shareOfValue)
open Percolator.Core.Impl.TradeStep (Terms movePremium)

/-- `closes + over + opens` is the quantity. `buyerTakes`: the buyer takes over the seller's long. Otherwise the seller
    takes over the buyer's short. -/
structure Split where
  (closes over opens : UInt64)
  buyerTakes : Bool

/-- `short` is what the buyer is short before the fill and `long` what the seller is long, in contracts. -/
@[inline] def split (qty short long : UInt64) : Split :=
  let closes := least qty (least short long)
  let over := least (qty - closes) (greatest short long - closes)
  { closes, over, opens := qty - closes - over, buyerTakes := closes < long }

/-- The contracts for which a trader pays a fee: those he opens or takes over. Closing and handing over are free. -/
@[inline] def Split.charged (s : Split) (buyer : Bool) : UInt64 :=
  s.opens + if buyer = s.buyerTakes then s.over else 0

/-- The contracts that a trader takes off: those he closes or hands over. What he adds on the other side is `charged`. -/
@[inline] def Split.takenOff (s : Split) (buyer : Bool) : UInt64 :=
  s.closes + if buyer = s.buyerTakes then 0 else s.over

/-- What the traders have, the market's fees, and its premium average. -/
structure Money where
  (buyer seller fees premium : UInt64)

/-- Book the fill at `price`. One trader pays the other the difference to the mark; the fees go to the market.
    `contracts` are open on a side after the fill. -/
@[inline] def pay (t : Terms) (s : Split) (qty price contracts : UInt64) (m : Money) : Scalar Money := do
  let diff ← mulDivCeil qty (excess price t.mark + excess t.mark price) POS_SCALE
  let buyerPays := if t.mark ≤ price then diff else 0
  let sellerPays := diff - buyerPays
  let buyerFee ← shareOfValue t.mark (s.charged true) t.feeBps
  let sellerFee ← shareOfValue t.mark (s.charged false) t.feeBps
  let buyer ← checkedAdd m.buyer sellerPays
  let buyer ← checkedSub buyer buyerPays PErr.insufficientFunds
  let buyer ← checkedSub buyer buyerFee PErr.insufficientFunds
  let seller ← checkedAdd m.seller buyerPays
  let seller ← checkedSub seller sellerPays PErr.insufficientFunds
  let seller ← checkedSub seller sellerFee PErr.insufficientFunds
  let bothFees ← checkedAdd buyerFee sellerFee
  let fees ← checkedAdd m.fees bothFees
  let moved := s.over + s.opens
  return { buyer, seller, fees
           premium := if moved = 0 then m.premium else movePremium t moved contracts price m.premium }

end Percolator.Core.Impl.TradeMoney
