import Percolator.Verify.PromiseLimitBook

/-! # Who may cancel the orders of a limit book (`#200` item 14) -/

namespace Percolator.Verify.PromiseCompBackwardSafety

open LeanSVM LeanSVM.Verify

open Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.LimitBook.Proofs (onlyIf)

/-- Only the book's owner, who signs, cancels all orders. -/
theorem limitMatcher_cancelAll_requires_owner_signer (d : CancelAll) (ok : d.ok) : ByOwner d.pid d.book d.owner :=
  (onlyIf.2.2.2.2.1 d ok).2.2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompBackwardSafety."
