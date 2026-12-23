import Percolator.Core.Impl.Settle

/-!
# The sides of a market in one fill, without accounts and pointers

A fill moves the long side and the short side, each with `move`: one trader takes contracts off, the other adds some.
`split` of `TradeMoney` says how many. A trader who hands his position over takes it off, and the other one adds it.
-/
namespace Percolator.Core.Impl.TradeSides

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side)

/-- One trader has `had` units, worth `held` contracts, and takes `removes` of them off. The other adds `adds`. The
    results are the new side, the units taken off and the units added. Both use the ratio from before the fill. Units
    are rounded against the two traders, so nobody else loses. Whoever takes everything off keeps no unit. -/
@[inline] def move (s : Side) (had held removes adds : UInt64) : Scalar (Side × UInt64 × UInt64) := do
  let added ← Scalar.ite (adds = 0 ∨ s.units = s.contracts) (Scalar.pure adds) (mulDivFloor adds s.units s.contracts)
  let taken ← Scalar.ite (removes = held) (Scalar.pure had) (mulDivCeil removes s.units s.contracts)
  let contracts ← checkedAdd (s.contracts - removes) adds
  let units ← checkedAdd (s.units - taken) added
  Scalar.require (units ≤ MAX_RAW) PErr.oiLimitExceeded
  return ({ s with contracts, units }, taken, added)

end Percolator.Core.Impl.TradeSides
