import Percolator.Core.Proofs.HeldHistory

/-!
# The rows of the table keep a holder for every contract

`HeldOpStep` for the operations that leave sizes and counts alone, for `NothingWonWithoutABankruptcy`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A handler keeps it in the whole transaction if it does so before empty accounts are removed. -/
theorem held_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) →
      (MarketOf d.c d.pid dex k → Uncut (marketAt d.c k)) →
      (MarketOf d.after d.pid dex k → Uncut (marketAt d.after k)) → Held d.c d.pid dex k → Held d.after d.pid dex k) :
    HeldOpStep op := by
  intro dep dex k c c' metas sg data calls entry sane sane' byte step old new was
  refine Pays.of_call routed (Q := fun b => (∀ x, Sane b dep.progId x) →
    (MarketOf b dep.progId dex k → Uncut (marketAt b k)) → Held b dep.progId dex k) entry byte step
    (fun d ok pid same _ _ saneAfter new => ?_) sane' new
  -- the market after the removal is the market the handler left
  have back : MarketOf (removeEmptied c d.committed) dep.progId dex k →
      Uncut (marketAt (removeEmptied c d.committed) k) := by
    intro is
    have eq := committed_acct (c := c) (saneAfter dex) (.inr (.inr (.inl is)))
    have record : marketAt d.committed k = marketAt (removeEmptied c d.committed) k := by
      unfold marketAt
      rw [eq]
    rw [← record]
    refine new ?_
    unfold MarketOf at is ⊢
    rwa [eq, record]
  have held_ := each d ok dex k (fun x => by rw [pid, same]; exact sane x) (by rw [pid, same]; exact old)
  rw [d.after_eq ok, pid, same] at held_
  exact held_committed (saneAfter dex) back (held_ back was)

/-- So does every handler that leaves sizes and counts alone. -/
theorem held_of_still {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) → Still d.c d.after d.pid dex k) :
    HeldOpStep op :=
  held_of_handler routed fun d ok dex k sane old new was => (each d ok dex k sane).held was old new

theorem deposit_held (kind : Audit.PayIn.Goal) : HeldOpStep kind.op :=
  held_of_still Percolator.Core.itself fun d ok dex k _ =>
    payIn_still (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex k

theorem potPayout_held (pot : Audit.PotPayout.Pot) : HeldOpStep pot.op :=
  held_of_still Percolator.Core.itself fun d ok dex k _ =>
    potPayout_still (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex k

theorem createMarket_heldStep : HeldOpStep IxOp.createMarket :=
  held_of_handler Percolator.Core.itself fun d ok dex k sane old new was =>
    createMarket_held { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex k (sane dex)
      was old new

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_heldStep : HeldOpStep IxOp.initPortfolio :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_heldStep : HeldOpStep IxOp.startWindDown :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_heldStep : HeldOpStep IxOp.setPortfolioMatcher :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_heldStep : HeldOpStep IxOp.closeAccount :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit in
theorem closeEmptied_heldStep : HeldOpStep IxOp.closeEmptied :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeEmptied_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_heldStep : HeldOpStep IxOp.closeMarket :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_heldStep : HeldOpStep IxOp.resolveMarket :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_heldStep : HeldOpStep IxOp.claimResolved :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_still { d with enough := Nat.le_of_eq count.symm } ok dex k

end Percolator.Core.Proofs.Lent
