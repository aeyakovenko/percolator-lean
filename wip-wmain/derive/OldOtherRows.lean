import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.ClearPositionSane

/-!
More statements of the old `Core/Audit` pages over the new calls, from the proved new pages.

RefreshLegSafetyAndFrame: weaker: `refresh_old`; lost: the refresh takes the whole portfolio, a resolved market no
  longer makes it refuse, the probe of a broke position is gone (one byte of data), no sums in the DEX record
ClearDeadLegSettlesAndClears: weaker: `clear_old`; lost: the other positions are said to stay as a set, not to stay in
  their places; said in a `Sane` DEX only; no sums in the DEX record

On reached chains: `OldReachedRows.refresh_reached`, and `clear_reached` here.
-/
set_option autoImplicit false

namespace OldOtherRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

section Refresh
open Percolator.Core.Audit.PortfolioText

theorem refresh_old (r : PortfolioText.Call IxOp.refreshLeg) (h : r.Happened) :
    DexOf r.c r.pid r.dex.key ∧ PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
    (∀ k ∈ r.markets, (r.c.acctOrEmpty k.key).owner = r.pid ∧ (marketAt r.c k.key).dex = r.dex.key) ∧
    r.ix = ⟨#[IxOp.refreshLeg]⟩ ∧ Sane r.after r.pid r.dex.key ∧ OnlySums r.h r.h' ∧
    r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) ∧
    (∀ l ∈ r.mine, OnlyMoneyMoved (r.m l) (marketAt r.after l.market)) ∧
    (∀ dex vault, vault ∉ r.portfolio.key :: r.markets.map (·.key) →
      MoneyBooked r.pid dex vault (r.portfolio.key :: r.markets.map (·.key)) r.c r.after) := by
  have which : r.isRefresh ∨ r.isClose := .inl rfl
  have whole := Proofs.PortfolioRan.wholePortfolio r which h
  have stays := Proofs.PortfolioSane.headerStays r which h
  have frame := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  have data := (Proofs.PortfolioRan.onlyTheseCalls r h.1).1 rfl
  have kept := fun l mine =>
    ((Proofs.PortfolioThen.positionsStay r which h).1 l mine
      (Proofs.PortfolioMoney.brokeIsRefused r rfl h l mine)).1
  exact ⟨whole.1, whole.2.1, whole.2.2.2.2, data, stays.2, stays.1, frame.1, kept,
    Proofs.PortfolioAgain.moneyIsThere r which h⟩

end Refresh

section Clear
open Percolator.Core.Audit.ClearPosition

theorem clear_old (r : ClearPosition.Call) (h : r.Happened) :
    (∃ l, OnlyDeadOrWindingDown r l ∧ MyMoneyIsFree r l ∧ OthersKeepTheirs r l) ∧
    (∀ dex vault, vault ∉ [r.mkt.key, r.pfl.key] → MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after) ∧
    r.OnlyChanges [r.mkt.key, r.pfl.key] ∧ Sane r.after r.pid r.dex := by
  obtain ⟨sentences, money, -, -, -, -, frame, sane⟩ := Proofs.ClearPosition.closesOnePosition r h
  exact ⟨sentences, money, frame, sane⟩

/-- On every chain that Core has reached, an accepted call is one that `clear_old` speaks of. The DEX that the portfolio
    names is real there: nothing about it is assumed. `stays` and `names` are the page sentences that
    `Proofs.Never.staysSane` and `Proofs.Never.everyRecordNamesARealDex` prove. -/
theorem clear_reached (stays : Audit.Headline.StaysSane) (names : Audit.Never.EveryRecordNamesARealDex)
    (dep : Deployment) (r : ClearPosition.Call) (reached : Reached Percolator.Core.program dep r.c)
    (pid : r.pid = dep.progId) (ok : r.ok) : r.Happened := by
  obtain ⟨-, -, -, -, record, -⟩ := Proofs.ClearPosition.onlyIf.1 r ok
  have dex : DexOf r.c dep.progId r.dex := by
    rw [← pid]
    refine pid ▸ names dep r.dex r.pfl.key r.c reached (.inr ?_)
    rw [← pid]
    exact ⟨record.2.1, record.2.2.1, record.2.2.2, rfl⟩
  refine ⟨ok, ?_⟩
  rw [pid]
  exact (stays dep r.c r.dex reached dex).1

end Clear

end OldOtherRows

#print axioms OldOtherRows.refresh_old
#print axioms OldOtherRows.clear_old
#print axioms OldOtherRows.clear_reached
