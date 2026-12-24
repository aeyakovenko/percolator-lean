import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.LentPrice
import Percolator.Core.Proofs.LentPortfolio

/-!
# `LentInsuranceComesBack` (4b of the headline page): every row of the table keeps the balance
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

theorem initDex_lent : LentOpStep IxOp.initDex :=
  of_handler (row IxOp.initDex Impl.initDexEntry) fun d ok dex k _ _ _ owes =>
    initDex_owes { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok dex k owes

theorem createMarket_lent : LentOpStep IxOp.createMarket :=
  of_handler (row IxOp.createMarket Impl.CreateMarket.createEntry) fun d ok dex k sane _ _ owes =>
    createMarket_owes { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex k
      (sane dex) owes

theorem deposit_lent (kind : Audit.PayIn.Goal) (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) :
    LentOpStep kind.op :=
  of_handler routed fun d ok dex k _ _ _ owes =>
    payIn_owes (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex k owes

theorem potPayout_lent (pot : Audit.PotPayout.Pot)
    (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) : LentOpStep pot.op :=
  of_handler routed fun d ok dex k _ _ _ owes =>
    potPayout_owes (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex k
      owes

theorem claimReward_lent : LentOpStep IxOp.claimReward :=
  of_handler (row IxOp.claimReward Impl.ClaimReward.claimEntry) fun d ok dex k _ _ _ owes =>
    claimReward_owes { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm } ok dex k owes

theorem withdraw_lent : LentOpStep IxOp.withdrawCollateral :=
  of_handler (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok dex k _ _ _ owes =>
    withdraw_owes { d with enough := Proofs.Withdraw.atLeast d ok } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem price_lent : LentOpStep IxOp.updateOracle :=
  of_handler (row IxOp.updateOracle Impl.NewPrice.priceEntry) fun d ok dex k sane exact_ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact price_owes { d with enough := Nat.le_of_eq count.symm } ok dex k (sane dex) exact_ owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_lent : LentOpStep IxOp.initPortfolio :=
  of_handler (row IxOp.initPortfolio Impl.NewPortfolio.initEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_lent : LentOpStep IxOp.startWindDown :=
  of_handler (row IxOp.startWindDown Impl.StartWindDown.windDownEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_lent : LentOpStep IxOp.setPortfolioMatcher :=
  of_handler (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_lent : LentOpStep IxOp.closeAccount :=
  of_handler (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_lent : LentOpStep IxOp.closeMarket :=
  of_handler (row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_lent : LentOpStep IxOp.resolveMarket :=
  of_handler (row IxOp.resolveMarket Impl.Resolve.resolveEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_lent : LentOpStep IxOp.claimResolved :=
  of_handler (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok dex k _ _ _ owes => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_owes { d with enough := Nat.le_of_eq count.symm } ok dex k owes

theorem clear_lent : LentOpStep IxOp.clearDeadLeg :=
  of_handler (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok dex k sane _ _ owes =>
    clear_owes { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm } ⟨ok, sane _⟩ dex k owes

theorem refresh_lent : LentOpStep IxOp.refreshLeg :=
  of_handler Proofs.PortfolioRan.refresh_row fun d ok dex k sane _ fits owes => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_owes r (.inl rfl) ⟨ok, sane _⟩ dex k (sane dex) fits owes

theorem liquidate_lent : LentOpStep IxOp.liquidate :=
  of_handler Proofs.PortfolioRan.close_row fun d ok dex k sane _ fits owes => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_owes r (.inr rfl) ⟨ok, sane _⟩ dex k (sane dex) fits owes

/-- One for each row of the table. A new row makes this fail until it has its own. -/
theorem lentOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LentOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initDex_lent
  · exact createMarket_lent
  · exact price_lent
  · exact newPfl_lent
  · exact deposit_lent .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
  · exact withdraw_lent
  · exact deposit_lent .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
  · exact potPayout_lent .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
  · exact refresh_lent
  · exact TradeSignedAttempts.laterRows.lent
  · exact liquidate_lent
  · exact clear_lent
  · exact windDown_lent
  · exact TakeoverAttempts.laterRows.lent
  · exact resolve_lent
  · exact claim_lent
  · exact closePortfolio_lent
  · exact claimReward_lent
  · exact matcher_lent
  · exact TradeWithMatcherAttempts.laterRows.lent
  · exact deposit_lent .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
  · exact potPayout_lent .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
  · exact closeMarket_lent

/-- **4b of the headline page.** -/
theorem lentInsuranceComesBack_holds : LentInsuranceComesBack := lentInsuranceComesBack lentOpSteps

end Percolator.Core.Proofs.Lent
