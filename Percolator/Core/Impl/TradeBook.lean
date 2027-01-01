import Percolator.Core.Impl.Settle

/-!
# Booking both traders before a trade, without accounts and pointers

The rule is the one of a refresh: `settle` and `payGains` of `Settle`. Only the order is fixed: both losses first, then
both gains, so nobody has to come back because the other one's loss was missing.
-/
namespace Percolator.Core.Impl.TradeBook

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle

/-- Pay both traders' gains in full, or none: a trade pays no part, a refresh before it does. It pays them as one gain,
    which costs less and is the same as paying the one and then the other in full (`payBoth_eq`). -/
@[inline] def payBoth (t : Terms) (p : Pool) (a b : Trader) : Scalar (Pool × Trader × Trader) := do
  let gains ← checkedAdd a.unpaid b.unpaid
  let (p, x) ← payGains false t p ⟨0, 0, 0, 0, gains, 0, 0⟩
  let toA := least a.unpaid x.cash
  let toB := x.cash - toA
  let cashA ← checkedAdd a.cash toA
  let cashB ← checkedAdd b.cash toB
  return (p, { a with cash := cashA, unpaid := a.unpaid - toA }, { b with cash := cashB, unpaid := b.unpaid - toB })

/-- Book one trader up to counter `k`, with only the lock of this position as cash. The third result is the rest of a
    loss: he owes it from his free money, and the market has it already. -/
@[inline] def book (k : UInt64) (p : Pool) (x : Trader) : Scalar (Pool × Trader × UInt64) := do
  let (p, x, debt) ← settle k p x
  let p ← collect p debt
  return (p, x, debt)

/-- Book the buyer up to counter `kA` and the seller up to `kB`. The last two results are what they owe. -/
@[inline] def bookBoth (t : Terms) (kA kB : UInt64) (p : Pool) (a b : Trader) :
    Scalar (Pool × Trader × Trader × UInt64 × UInt64) := do
  let (p, a, debtA) ← book kA p a
  let (p, b, debtB) ← book kB p b
  let (p, a, b) ← payBoth t p a b
  return (p, a, b, debtA, debtB)

end Percolator.Core.Impl.TradeBook
