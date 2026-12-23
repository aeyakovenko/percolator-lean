import Percolator.Matchers.Proofs.LimitOwner

/-! # Every sentence of the Limit order book's audit, proved of the declared handlers

The sentences proved earlier are under the audit's names: `onlySixCalls`, `quoteWorks`, `limitAndSize`,
`quoteGoodAnswer`, `linksAreMutual`, `ownerStays`, `neverGrows`, `neverBeyondSize`, `marketOrderPrice`. -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.LimitBook Percolator.LimitBook.Audit

theorem accountCounts : Audit.AccountCounts :=
  ⟨init_exactly, place_exactly, quoting_exactly, cancel_exactly, cancelAll_exactly, crank_exactly⟩

theorem onlyIf : Audit.OnlyIf :=
  ⟨fun d ok => (init_both d ok).1, fun d ok => (place_both d ok).1, fun d ok => (quote_both d ok).1,
    fun d ok => (cancel_both d ok).1, fun d ok => (cancelAll_both d ok).1, fun d ok => (crank_both d ok).1⟩

theorem effects : Audit.Effects :=
  ⟨fun d ok => (init_both d ok).2, fun d ok => (place_both d ok).2, fun d ok => (quote_both d ok).2,
    fun d ok => (cancel_both d ok).2, fun d ok => (cancelAll_both d ok).2, fun d ok => (crank_both d ok).2⟩

theorem works : Audit.Works := ⟨init_works, cancel_works, cancelAll_works, place_works, crank_works⟩

end Percolator.LimitBook.Proofs
