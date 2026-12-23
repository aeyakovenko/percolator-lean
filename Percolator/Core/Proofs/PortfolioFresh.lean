import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.PortfolioTotals

/-!
# After a refresh a portfolio is ready to trade

`refreshed_is_fresh`: after a successful UpdatePortfolio the portfolio is `Fresh` in every market, with no exception.
So a trade that asks for it (16, 17 of the trades) can follow a refresh in the same transaction.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Portfolio

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Proofs.PortfolioThen (upToDateAfterwards)

theorem refreshed_is_fresh (r : Call IxOp.refreshLeg) (h : r.Happened) :
    TradeText.Fresh r.after r.portfolio.key [] := by
  have which : r.isRefresh ∨ r.isClose := .inl rfl
  obtain ⟨settled, locks, full⟩ := upToDateAfterwards r which h
  intro l member _
  have lock := (locks l member).2
  have cash : (portfolioAt r.after r.portfolio.key).capital = 0 ∨ l.lockedMm = l.cachedMm :=
    full.imp id fun all => all l member
  by_cases flat : l.side = SIDE_FLAT
  · exact ⟨fun some => absurd flat some, lock, cash⟩
  · have now := settled l member flat
    exact ⟨fun _ => ⟨now.1, now.2.1, now.2.2⟩, lock, cash⟩

end Percolator.Core.Proofs.Portfolio

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Portfolio.refreshed_is_fresh"
