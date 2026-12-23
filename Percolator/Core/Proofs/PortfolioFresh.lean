import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.TradeBridge

/-!
# After a refresh a portfolio is ready to trade

`refreshed_is_fresh`: after a successful UpdatePortfolio the portfolio is `Fresh` in every market, with no exception.
So a trade that asks for it (16, 17 of the trades) can follow a refresh in the same transaction.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Portfolio

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (positionIn marginNeeded)
open Percolator.Core.Proofs.PortfolioThen (upToDateAfterwards)
open Percolator.Core.Proofs.PortfolioRan (wholePortfolio)
open Percolator.Core.Proofs.PortfolioSane (portfolios_after portfolio_iff)

theorem refreshed_is_fresh (r : Call IxOp.refreshLeg) (h : r.Happened) :
    TradeText.Fresh r.after r.portfolio.key [] := by
  have which : r.isRefresh ∨ r.isClose := .inl rfl
  obtain ⟨settled, locks, full⟩ := upToDateAfterwards r which h
  have whole := wholePortfolio r which h
  have sane := portfolios_after which h r.portfolio.key ((portfolio_iff which h _).mpr whole.2.1)
  intro l member _
  have lock := (locks l member).2
  have cash : (portfolioAt r.after r.portfolio.key).capital = 0 ∨ l.lockedMm = l.cachedMm :=
    full.imp id fun all => all l member
  by_cases flat : l.side = SIDE_FLAT
  · have kind := (sane.2.2.2 l member).2.2.2.2.1.mp flat
    have zero : l.cachedMm = 0 ∧ l.cachedIm = 0 := by
      obtain ⟨j, lt, is, -⟩ := TradeBridge.mem_positions.mp member
      have := sane.1.2.2.2 j lt (.inr (by rw [is]; exact flat))
      rw [is] at this
      exact this.2
    refine ⟨fun some => absurd flat some, ?_, ?_, lock, cash⟩
    · rw [zero.1]
      unfold mm marginNeeded
      exact (ite_eq_left kind).symm
    · rw [zero.2]
      unfold im marginNeeded
      exact (ite_eq_left kind).symm
  · have now := settled l member flat
    exact ⟨fun _ => now.1, now.2.1, now.2.2, lock, cash⟩

end Percolator.Core.Proofs.Portfolio

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Portfolio.refreshed_is_fresh"
