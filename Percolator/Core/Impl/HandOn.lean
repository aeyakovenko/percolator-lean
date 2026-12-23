import LeanSVM.Verify.Query

/-!
# When no gain is left, what is left in a resolved market goes home

Used by Ops 16 and 17. Home is the insurance if the market has an insurance key, else the rewards. What goes: the
pool, a buffer that has no key, and an insurance that has no key. (Op 2 refuses a market with neither an insurance key
nor a reward recipient.)
-/
set_option autoImplicit false

namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- The four sums of a market afterwards. -/
structure Home where
  (pool insurance buffer rewards : UInt64)

/-- Nothing moves while `gains` is not zero. Straight-line code: the amounts are zero when nothing moves. -/
@[inline] def handOn (gains pool insurance buffer rewards : UInt64) (hasInsurance noBufferKey : Bool) :
    Scalar Home := do
  let done := gains == 0
  let fromPool := if done then pool else 0
  let loose := if done && noBufferKey then buffer else 0
  let orphan := if done && !hasInsurance then insurance else 0
  let some_ ← Scalar.add fromPool loose
  let all ← Scalar.add some_ orphan
  let insurance' ← Scalar.add (insurance - orphan) (if hasInsurance then some_ else 0)
  let rewards' ← Scalar.add rewards (if hasInsurance then 0 else all)
  return ⟨pool - fromPool, insurance', buffer - loose, rewards'⟩

end Percolator.Core.Impl
