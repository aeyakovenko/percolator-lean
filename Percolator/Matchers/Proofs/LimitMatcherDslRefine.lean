import Percolator.Matchers.Proofs.LimitMatcherDslEq
import Percolator.Matchers.Proofs.LimitMatcherDslEqCancel
import Percolator.Matchers.Proofs.LimitMatcherDslEqInit

/-!
# The DSL limit matcher refines the reference handlers

`Percolator.LimitMatcher.Ref` keeps the handlers as hand-written before the `LeanSVM.Svm` DSL port.
`DslEq.handle*_eq` proves each deployed handler equal to its reference: for `PlaceOrder`, `FillOrders`,
`CancelOrder`, `CancelAll` and `CrankTrailing` on every input and state, and for `InitBook` on every
serialized runtime input (`DslEq.handleInitBook_eq`).
-/
