import Percolator.Core.Impl.Settle

/-!
# Bringing a whole portfolio up to date, without accounts and pointers

First every position is settled against its own locked money only. What is left of a loss is added up and paid from the
free money once, after all positions. So it does not matter in which order the positions come: no gain is paid too
late to help, and no lock is filled with money that a loss still needs. Only then are the locks filled again.
-/
namespace Percolator.Core.Impl.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator.Core.Impl.Settle

/-- One position with its market. `trader.cash` is only the money locked for this position. -/
structure Position where
  terms : Terms
  side : Side
  pool : Pool
  trader : Trader

/-- The trader's free money, and the part of the losses that must still be paid from it. -/
structure Purse where
  (free debt : UInt64)

/-- Settle one position. Its loss takes the unpaid gain and its own lock. The rest is added to `debt`, and the market
    already gets it. Money that the position no longer needs, and gains that are paid now, become free. -/
@[inline] def settleOne (w : Purse) (q : Position) : Scalar (Purse × Position) := do
  let (p, x, debt) ← settle q.side.k q.pool q.trader
  let x ← setMargins q.terms q.side x
  let lock := least x.cash x.mm
  let (p, paid) ← payGains q.terms p { x with cash := 0 }
  let p ← collect p debt
  let free ← checkedAdd w.free (x.cash - lock)
  let free ← checkedAdd free paid.cash
  let debt ← checkedAdd w.debt debt
  return (⟨free, debt⟩, { q with pool := p, trader := { paid with cash := lock } })

@[inline] def settleAll : Purse → List Position → Scalar (Purse × List Position)
  | w, [] => Scalar.pure (w, [])
  | w, q :: rest => do
    let (w, q) ← settleOne w q
    let (w, rest) ← settleAll w rest
    return (w, q :: rest)

/-- Fill the locks up to the maintenance margin, one position after the other, as far as the free money goes. -/
@[inline] def fillLocks : UInt64 → List Position → UInt64 × List Position
  | free, [] => (free, [])
  | free, q :: rest =>
    let more := least free (excess q.trader.mm q.trader.cash)
    let (left, rest) := fillLocks (free - more) rest
    (left, { q with trader := { q.trader with cash := q.trader.cash + more } } :: rest)

/-- Bring the whole portfolio up to date, or refuse if the free money cannot pay what is left of the losses. -/
@[inline] def refreshAll (free : UInt64) (l : List Position) : Scalar (UInt64 × List Position) := do
  let (w, l) ← settleAll ⟨free, 0⟩ l
  Scalar.require (w.debt ≤ w.free) PErr.insufficientMargin
  return fillLocks (w.free - w.debt) l

end Percolator.Core.Impl.Portfolio
