import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.LentHandler
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.LentPrice
import Percolator.Core.Proofs.LentPortfolio

/-!
# `LentCrossMarginBufferComesBack` (4b of the headline page): every row of the table keeps the balance
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact
open Percolator.Core.Proofs.Never (path_append quiet_other quiet_reap quiet_time Quiet)

theorem initDex_lent : LentOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    initDex_owes { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok dex k owes

theorem createMarket_lent : LentOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane start _ _ owes =>
    createMarket_owes { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex k
      (sane dex) start owes

theorem deposit_lent (kind : Audit.PayIn.Goal) :
    LentOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    payIn_owes (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex k owes

theorem potPayout_lent (pot : Audit.PotPayout.Pot) : LentOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    potPayout_owes (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex k
      owes

theorem withdraw_lent : LentOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes =>
    withdraw_owes { d with enough := Proofs.Withdraw.atLeast d ok } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_lent : LentOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_lent : LentOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_lent : LentOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_lent : LentOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit in
theorem closeEmptied_lent : LentOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeEmptied_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_lent : LentOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_lent : LentOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_lent : LentOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex k _ _ _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

theorem clear_lent : LentOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ _ owes =>
    clear_owes { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm } ⟨ok, sane _⟩ dex k owes

theorem refresh_lent : LentOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ fits owes => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_owes r (.inl rfl) ⟨ok, sane _⟩ dex k (sane dex) fits owes

theorem liquidate_lent : LentOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex k _ sane _ _ fits owes => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_owes r (.inr rfl) ⟨ok, sane _⟩ dex k (sane dex) fits owes

/-- One for each row of the table but the price update. A new row makes this fail until it has its own. -/
theorem lentOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, op ≠ IxOp.updateOracle → LentOpStep op := by
  intro op listed other
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initDex_lent
  · exact createMarket_lent
  · exact absurd rfl other
  · exact newPfl_lent
  · exact deposit_lent .portfolio
  · exact withdraw_lent
  · exact deposit_lent .crossMarginBuffer
  · exact potPayout_lent .crossMarginBuffer
  · exact refresh_lent
  · exact TradeSignedAttempts.laterRows.lent
  · exact liquidate_lent
  · exact clear_lent
  · exact windDown_lent
  · exact TakeoverAttempts.laterRows.lent
  · exact resolve_lent
  · exact claim_lent
  · exact closePortfolio_lent
  · exact potPayout_lent .reward
  · exact matcher_lent
  · exact TradeWithMatcherAttempts.laterRows.lent
  · exact deposit_lent .bankruptcyBuffer
  · exact potPayout_lent .bankruptcyBuffer
  · exact closeMarket_lent
  · exact closeEmptied_lent

/-! ## The history -/

/-- A price update adds to the ROUNDING WON what was won in it. -/
theorem price_entry {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {metas sg data calls} {ps : List Pubkey}
    {w : Rat} (entry : dep.entrypoint = Percolator.Core.program) (sane : ∀ x, Sane c dep.progId x)
    (sane' : ∀ x, Sane c' dep.progId x) (byte : byteArrayRead data 0 = IxOp.updateOracle)
    (step : EntryStep dep c (.ours metas sg data calls) c') (once : ps.Nodup)
    (covers : ∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = k) → p ∈ ps)
    (owes : Owes c dep.progId dex k w) (market : MarketOf c' dep.progId dex k) :
    Owes c' dep.progId dex k (w + if UpdatesPrice k (.ours metas sg data calls) then
      gained c c' dep.progId dex k ps else 0) := by
  refine Pays.of_call (op := IxOp.updateOracle) (run := Percolator.Core.program) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (Q := fun b => (∀ x, Sane b dep.progId x) →
    MarketOf b dep.progId dex k → Owes b dep.progId dex k (w + if UpdatesPrice k (.ours metas sg data calls) then
      gained c b dep.progId dex k ps else 0)) entry byte step (fun d ok pid same ms _ => ?_) sane' market
  intro saneAfter marketAfter
  obtain ⟨_, _, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : Audit.Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have after : call.after = removeEmptied c d.committed := by
    rw [← same]
    exact d.after_eq ok
  have cS : call.c = c := same
  have pS : call.pid = dep.progId := pid
  have saneCall : Sane call.c call.pid dex := by
    rw [cS, pS]
    exact sane dex
  have coversCall : ∀ p, PortfolioOf call.c call.pid dex p → (∃ l ∈ positions call.c p, l.market = k) → p ∈ ps := by
    rw [cS, pS]
    exact covers
  have owesCall : Owes call.c call.pid dex k w := by
    rw [cS, pS]
    exact owes
  have first := price_owes call done dex k saneCall ps once coversCall owesCall
  rw [after, show call.pid = dep.progId from pid, show call.c = c from same] at first
  have now : gained c (removeEmptied c d.committed) dep.progId dex k ps = gained c d.committed dep.progId dex k ps := by
    unfold gained
    rw [funext (unrounded_committed (c := c) (saneAfter dex) marketAfter)]
  have counted : (if UpdatesPrice k (.ours metas sg data calls) then gained c d.committed dep.progId dex k ps else 0) =
      gained c d.committed dep.progId dex k ps := by
    split
    · rfl
    next no =>
    have named : ∃ m ∈ metas, m.key = call.mkt.key := by
      rw [← ms]
      exact ⟨_, List.getElem_mem _, rfl⟩
    have other : k ≠ call.mkt.key := fun e => no (by
      obtain ⟨m, inMetas, isKey⟩ := named
      exact decide_eq_true ⟨byte, m, inMetas, isKey.trans e.symm⟩)
    have zero := gained_other call done dex other ps
    rw [after, show call.pid = dep.progId from pid, show call.c = c from same, now] at zero
    exact zero.symm
  rw [counted]
  exact owes_committed (saneAfter dex) (now ▸ first)

/-- **Every history keeps the balance**: the money of an active market covers what is not booked, up to the ROUNDING
    WON. -/
theorem owes_history {dep : Deployment} {dex k : Pubkey} {c : Chain} {w : Rat} {cut : Bool}
    (history : History dep dex k c w cut) : Reached Percolator.Core.program dep c ∧ Owes c dep.progId dex k w := by
  obtain ⟨entry, ne, ps, c₀, es, once, fresh, way⟩ := history
  have ours : dep.progId ≠ Pubkey.zero := ne
  have kept := counted_keeps (P := fun c w _ => Reached Percolator.Core.program dep c ∧
      (¬ MarketOf c dep.progId dex k → w = 0) ∧ Owes c dep.progId dex k w)
    (fun a e b w _ fits one covers was => ?_) (fun a w _ was => ?_) (fun a b w _ slot accts was => ?_) way
    ⟨⟨entry, ne, c₀, [], fresh, .nil _⟩, fun _ => rfl, fun is _ => absurd is.1 (fresh.unowned k)⟩
  · exact ⟨kept.1, kept.2.2⟩
  · obtain ⟨reached, zero, owes⟩ := was
    have after : Reached Percolator.Core.program dep b := by
      obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
      exact ⟨e1, ne1, c1, _, fresh1, path_append before (.entry one (.nil _))⟩
    have sane := (Never.reached_sane Never.opsStep reached).2
    have sane' := (Never.reached_sane Never.opsStep after).2
    have exact_ := Exact.reached_exact_of Never.opsStep reached
    refine ⟨after, fun none => ite_eq_right none, ?_⟩
    by_cases market : MarketOf b dep.progId dex k
    rotate_left
    · exact fun is => absurd is market
    rw [ite_eq_left market]
    have start : ¬ MarketOf a dep.progId dex k → 0 ≤ w := fun none => by
      rw [zero none]
      exact Rat.le_refl
    cases e with
    | other p =>
      have quiet := quiet_other ours one
      rw [show UpdatesPrice k (.other p) = false from rfl, ite_eq_right Bool.false_ne_true, Rat.add_zero]
      exact owes_quiet quiet (sane dex) owes
    | ours metas sg data calls =>
      obtain ⟨bounds, ran⟩ := one.ran
      rw [entry] at ran
      have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
      by_cases price : byteArrayRead data 0 = IxOp.updateOracle
      · exact price_entry entry sane sane' price one once covers owes market
      have no : UpdatesPrice k (.ours metas sg data calls) = false := decide_eq_false fun h => price h.1
      rw [no, ite_eq_right Bool.false_ne_true, Rat.add_zero]
      exact lentOpSteps _ listed price dep dex k a b metas sg data calls w start entry sane sane' (exact_ dex) fits
        rfl one owes
  · obtain ⟨reached, zero, owes⟩ := was
    have sane := (Never.reached_sane Never.opsStep reached).2
    have quiet := quiet_reap (c := a) ours
    refine ⟨?_, fun none => zero fun is => none (quiet_market quiet (sane dex) is), owes_quiet quiet (sane dex) owes⟩
    obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
    exact ⟨e1, ne1, c1, _, fresh1, path_append before (.reap (.nil _))⟩
  · obtain ⟨reached, zero, owes⟩ := was
    have sane := (Never.reached_sane Never.opsStep reached).2
    have quiet : Quiet dep.progId a b := quiet_time accts
    refine ⟨?_, fun none => zero fun is => none (quiet_market quiet (sane dex) is), owes_quiet quiet (sane dex) owes⟩
    obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
    exact ⟨e1, ne1, c1, _, fresh1, path_append before (.time slot accts (.nil _))⟩

/-- **4b of the headline page.** -/
theorem lentCrossMarginBufferComesBack_holds : LentCrossMarginBufferComesBack := by
  intro dep dex k c w cut history is active settled
  obtain ⟨reached, owes⟩ := owes_history history
  have lending := (((Never.reached_sane Never.opsStep reached).2 dex).2.2.1 k is).1
  exact (owes is active).covers (fun p isP => due_settled (settled p isP))
    lending.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Percolator.Core.Proofs.Lent
