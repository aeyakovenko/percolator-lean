import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeSignedFill
import Percolator.Core.Proofs.TradeFirstPass

/-!
# Op 11 is one of the two trades

`isTrade` and `runs`: what `TradeAfter.after_ok` asks of an operation, for Op 11.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAfter

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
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

/-- Its first pass is the one of the two trades. -/
theorem isLook : TradeFirstPass.IsLook call 1 2 false where
  taker := rfl
  maker := rfl
  position := rfl
  row := rfl
  start _ _ := rfl
  look s r l m p q s' ok := by
    have run : (Impl.Trade.lookCalc r.capT r.capM l.qty s.slot s.counts s.credT s.credM m p q >>= fun v =>
        Pure.pure { s with counts := v.1, credT := v.2.1, credM := v.2.2 }).eval = .ok s' := ok
    rw [Scalar.eval_ok_bind] at run
    obtain ⟨⟨counts, credT, credM⟩, run, e⟩ := run
    rw [Scalar.eval_ok_pure] at e
    subst e
    unfold Impl.Trade.lookCalc at run
    change TradeFirstPass.Looked false r l.qty s { s with counts, credT, credM } m p q
    by_cases zero : l.qty = 0
    · simp only [zero, BEq.rfl, ite_true, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at run
      obtain ⟨⟨⟩, h1, ⟨⟩, h2, t, h3, k, h4, ct, h5, cm, h6, same⟩ := run
      cases same
      refine ⟨?_, fun _ => ⟨h1, h2, t, k, h3, h4, (DslArith.checkedAdd_exact h5).2.2,
        (DslArith.checkedAdd_exact h6).2.2⟩, fun no => absurd zero no, fun no => nomatch no⟩
      dsimp only
      rw [zero]
    · simp only [beq_iff_eq, zero, ite_false, Scalar.eval_ok_pure] at run
      cases run
      exact ⟨rfl, fun no => absurd no zero, fun _ => ⟨rfl, rfl⟩, fun no => nomatch no⟩

end Percolator.Core.Proofs.TradeSignedAfter
