import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeWithMatcherFill

/-!
# Op 23 is one of the two trades

`isTrade` and `runs`: what `TradeAfter.after_ok` asks of an operation, for Op 23.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAfter

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeWithMatcher (call Quote)
open Percolator.Core.Proofs.TradeWithMatcherFill (FilledWell offerOf step_ok)

/-- What Op 23 knows of a fill: it is within the taker's order. -/
def Good (o : Impl.TradeWithMatcher.Order) (q : Quote) (w : Impl.TradeRecords.Market) (x y : Position)
    (v : Impl.TradeRecords.Filled) : Prop :=
  FilledWell o.buys.toUInt64 o.onlyReduce.toUInt64 o.qty o.limit q.price q.size w x y v

/-- The fill as the calculation takes it. -/
def offer (o : Impl.TradeWithMatcher.Order) (q : Quote) (w : Impl.TradeRecords.Market) (x y : Position) :
    TradeBatch.Offer := offerOf o.buys.toUInt64 q.price q.size w x y

theorem isTrade : TradeFolds.IsTrade call 1 3 Good where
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

end Percolator.Core.Proofs.TradeWithMatcherAfter
