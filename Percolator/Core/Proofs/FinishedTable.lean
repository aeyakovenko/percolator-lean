import Percolator.Core.Proofs.FinishedRows
import Percolator.Core.Proofs.MarketRows

/-! # `FinishedOpStep` for the rows of the table, but for the trades and the takeover (`TradeAttempts.lean`) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Finished

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

theorem initDex_finished : FinishedOpStep IxOp.initDex :=
  of_each Percolator.Core.itself fun d ok _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    exact initDex call ok

theorem createMarket_finished : FinishedOpStep IxOp.createMarket :=
  of_each Percolator.Core.itself fun d ok _ => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    exact createMarket call ok

open Percolator.Core.Audit.Cranks in
theorem price_finished : FinishedOpStep IxOp.updateOracle :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    exact price call ok

open Percolator.Core.Audit.Cranks in
theorem newPfl_finished : FinishedOpStep IxOp.initPortfolio :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    exact newPfl call ok

theorem deposit_finished (kind : Audit.PayIn.Goal) : FinishedOpStep kind.op :=
  of_each Percolator.Core.itself fun d ok _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    exact deposit call ok

theorem withdraw_finished : FinishedOpStep IxOp.withdrawCollateral :=
  of_each Percolator.Core.itself fun d ok _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    exact withdraw call ok

theorem potPayout_finished (pot : Audit.PotPayout.Pot) : FinishedOpStep pot.op :=
  of_each Percolator.Core.itself fun d ok _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    exact potPayout call ok

theorem refresh_finished : FinishedOpStep IxOp.refreshLeg :=
  of_each Percolator.Core.itself fun d ok sane => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio r (.inl rfl) ok sane

theorem liquidate_finished : FinishedOpStep IxOp.liquidate :=
  of_each Percolator.Core.itself fun d ok sane => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio r (.inr rfl) ok sane

theorem clear_finished : FinishedOpStep IxOp.clearDeadLeg :=
  of_each Percolator.Core.itself fun d ok sane => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    exact clear r ok sane

open Percolator.Core.Audit.Cranks in
theorem windDown_finished : FinishedOpStep IxOp.startWindDown :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    exact windDown call ok

open Percolator.Core.Audit.Resolve in
theorem resolve_finished : FinishedOpStep IxOp.resolveMarket :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    exact resolve call ok

open Percolator.Core.Audit.Resolve in
theorem claim_finished : FinishedOpStep IxOp.claimResolved :=
  of_each Percolator.Core.itself fun d ok sane => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    exact claim call ok sane

open Percolator.Core.Audit.OwnerOps in
theorem matcher_finished : FinishedOpStep IxOp.setPortfolioMatcher :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    exact matcher call ok

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_finished : FinishedOpStep IxOp.closeAccount :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    exact closePortfolio call ok

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_finished : FinishedOpStep IxOp.closeEmptied :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    exact closeEmptied call ok

theorem closeMarket_finished : FinishedOpStep IxOp.closeMarket :=
  of_attempts Percolator.Core.itself fun d ok sane _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ :=
      d.ran_routed Audit.OwnerOps.routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Audit.OwnerOps.CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    exact closeMarket call ok sane

end Percolator.Core.Proofs.Finished

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Finished."
