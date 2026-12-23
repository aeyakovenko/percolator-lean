import LeanSVM.Verify.Query

/-!
# When no gain is left, what is left in a resolved market goes home

Used by Ops 16 and 17. Three things go: the pool, a buffer that has no key, and an insurance that has no key. The
pool goes to the insurance if the market has an insurance key, else to the rewards. A buffer without a key goes to the
rewards if the market names a reward recipient, else to the insurance. An insurance without a key goes to the rewards.
(A market with neither an insurance key nor a reward recipient is not meant to exist: all three then go to the
rewards.)
-/
set_option autoImplicit false

namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- The four sums of a market afterwards. -/
structure Home where
  (pool insurance buffer rewards : UInt64)

/-- Nothing moves while `gains` is not zero. Straight-line code: the amounts are zero when nothing moves. -/
@[inline] def handOn (gains pool insurance buffer rewards : UInt64) (hasInsurance noBufferKey hasRecipient : Bool) :
    Scalar Home := do
  let done := gains == 0
  let fromPool := if done then pool else 0
  let loose := if done && noBufferKey then buffer else 0
  let orphan := if done && !hasInsurance then insurance else 0
  -- what the insurance receives; the rest goes to the rewards
  let poolIn := if hasInsurance then fromPool else 0
  let looseIn := if hasInsurance && !hasRecipient then loose else 0
  let toInsurance ← Scalar.add poolIn looseIn
  let insurance' ← Scalar.add (insurance - orphan) toInsurance
  let poolOut := if hasInsurance then 0 else fromPool
  let some_ ← Scalar.add poolOut (loose - looseIn)
  let toRewards ← Scalar.add some_ orphan
  let rewards' ← Scalar.add rewards toRewards
  return ⟨pool - fromPool, insurance', buffer - loose, rewards'⟩

end Percolator.Core.Impl
