import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeSignedFill

/-!
# Op 11 is one of the two trades

`isTrade` and `runs`: what `TradeAfter.after_ok` asks of an operation, for Op 11.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAfter

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.Trade (call Order)
open Percolator.Core.Proofs.TradeSignedFill (FilledWell offerOf step_ok)

/-- What Op 11 knows of a fill: it is the one that both signed. -/
def Good (o : Order) (_ : Unit) (w : Impl.TradeRecords.Market) (x y : Position) (v : Impl.TradeRecords.Filled) : Prop :=
  FilledWell o.buyerOnly.toUInt64 o.sellerOnly.toUInt64 o.qty o.price w x y v

/-- The fill as the calculation takes it. -/
def offer (o : Order) (_ : Unit) (w : Impl.TradeRecords.Market) (x y : Position) : TradeBatch.Offer :=
  offerOf o.price o.qty w x y

theorem isTrade : TradeFolds.IsTrade call 1 2 Good where
  taker := rfl
  maker := rfl
  position := rfl
  row := rfl
  step _ _ _ _ _ _ _ _ ok := step_ok ok
  marketWords _ := rfl
  takerWords _ := rfl
  makerWords _ := rfl

theorem atEnd : call.atEnd = Impl.TradeRecords.atEnd := rfl

theorem runs : TradeAfter.Runs Good offer where
  sides _ _ _ _ _ := ⟨rfl, rfl⟩
  run _ _ _ _ _ _ good := ⟨good.run, good.creditA, good.creditB⟩

end Percolator.Core.Proofs.TradeSignedAfter
