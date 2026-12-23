import Percolator.Core.Impl.Settle

/-!
# Booking both traders before a trade, without accounts and pointers

The rule is the one of a refresh: `settle` and `payGains` of `Settle`. Only the order is fixed: both losses first, then
both gains, so nobody has to come back because the other one's loss was missing.
-/
namespace Percolator.Core.Impl.TradeBook

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle

/-- Pay both traders' gains, or none. It pays them as one gain, which costs less and is the same as `payGains` for the
    one and then for the other (`payBoth_eq`). -/
@[inline] def payBoth (t : Terms) (p : Pool) (a b : Trader) : Scalar (Pool × Trader × Trader) := do
  let gains ← checkedAdd a.unpaid b.unpaid
  let (p, x) ← payGains t p ⟨0, 0, 0, gains, 0, 0⟩
  let toA := least a.unpaid x.cash
  let toB := x.cash - toA
  let cashA ← checkedAdd a.cash toA
  let cashB ← checkedAdd b.cash toB
  return (p, { a with cash := cashA, unpaid := a.unpaid - toA }, { b with cash := cashB, unpaid := b.unpaid - toB })

/-- Book the buyer up to counter `kA` and the seller up to `kB`. Who cannot pay a loss cannot trade. -/
@[inline] def bookBoth (t : Terms) (kA kB : UInt64) (p : Pool) (a b : Trader) : Scalar (Pool × Trader × Trader) := do
  let (p, a, brokeA) ← settle kA p a
  let (p, b, brokeB) ← settle kB p b
  Scalar.require (brokeA = 0 && brokeB = 0) PErr.insufficientMargin
  payBoth t p a b

end Percolator.Core.Impl.TradeBook
