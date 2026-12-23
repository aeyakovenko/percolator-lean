import Percolator.Core.Audit.Trade

/-!
# Op 11 `Trade`: a trade between two signers

Accounts: the dex, the buyer's portfolio, the seller's portfolio, the buyer (signs), the seller (signs), then the
markets in ascending order of their numbers: all that are traded or in which either holds a position, up to 16. Data:
`[11, markets]`, then per passed market `[buyer only reduces, seller only reduces, quantity : u64, price : u64]`.
Quantity 0: the market is only looked at. The first portfolio buys and the second sells, in every traded market.

Price 0 is the mark price. It is the one way to get out that a moving mark cannot spoil: with a stated price the mark
can move before the call lands, then one side pays a difference, and a payer needs more than that (4).

What both signed is what happens (`TradeIsWhatWasSigned`).
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp11
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.TradeText

/-- What a call says of one passed market. -/
structure Order where
  (market : Pubkey) (buyerOnlyReduces sellerOnlyReduces : Bool) (qty price : UInt64)

/-- The orders of the data `ix`, one for each passed market `ms`. -/
def orders (ms : List Pubkey) (ix : ByteArray) : List Order := ms.zipIdx.map fun (m, i) =>
  let at_ := 2 + 18 * i
  ⟨m, byteArrayRead ix at_ ≠ 0, byteArrayRead ix (at_ + 1) ≠ 0, byteArrayReadU64 ix (at_ + 2),
    byteArrayReadU64 ix (at_ + 10)⟩

/-- **The trade**: one fill for each market with a quantity. -/
def fills (buyer seller : Pubkey) (ms : List Pubkey) (ix : ByteArray) : List Fill :=
  ((orders ms ix).filter (·.qty ≠ 0)).map fun o =>
    { market := o.market, buyer, seller, qty := o.qty.toNat, price := o.price.toNat,
      buyerOnlyReduces := o.buyerOnlyReduces, sellerOnlyReduces := o.sellerOnlyReduces }

/-- **What both signed is what happens**, in every traded market and in no other. -/
def TradeIsWhatWasSigned (d : Deal) (ms : List Pubkey) (ix : ByteArray) : Prop := d.fills = fills d.a d.b ms ix

/-- 12. **Both owners signed**, and they are two different keys. -/
def BothSigned (c : Chain) (sg : List Pubkey) (buyer seller : Pubkey) : Prop :=
  (portfolioAt c buyer).owner ∈ sg ∧ (portfolioAt c seller).owner ∈ sg ∧
  (portfolioAt c buyer).owner ≠ (portfolioAt c seller).owner

end Percolator.Core.Audit.TradeOp11
