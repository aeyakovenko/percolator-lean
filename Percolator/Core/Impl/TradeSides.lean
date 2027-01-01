import Percolator.Core.Impl.Settle

/-!
# The sides of a market in one fill, without accounts and pointers

A fill moves the long side and the short side, each with `move`: one trader takes contracts off, the other adds some.
`split` of `TradeMoney` says how many. A trader who hands his position over takes it off, and the other one adds it.
-/
namespace Percolator.Core.Impl.TradeSides

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side partsAt)

/-- One trader takes `removes` contracts off the side, the other adds `adds`. `x` is the one who takes off: written as
    `xQty` at `xFactor`, worth `held` contracts. `y` adds to what is written as `yQty` at `yFactor`. The results are the
    new side and what is written for both at the side's factor. A position that takes all its whole contracts off is
    gone, also its rest under one contract; one that takes off less, or adds, keeps its size to a millionth. Who neither
    takes off nor adds on this side has nothing left on it. -/
@[inline] def move (s : Side) (xQty xFactor held removes yQty yFactor adds : UInt64) :
    Scalar (Side × UInt64 × UInt64) := do
  let xParts ← partsAt s.factor xQty xFactor
  let off ← checkedMul removes PARTS
  let x ← Scalar.ite (removes = held) (Scalar.pure 0) (checkedSub xParts off)
  let yParts ← partsAt s.factor yQty yFactor
  let on ← checkedMul adds PARTS
  let y ← checkedAdd yParts on
  let contracts ← checkedAdd (s.contracts - removes) adds
  return ({ s with contracts }, x, y)

end Percolator.Core.Impl.TradeSides
