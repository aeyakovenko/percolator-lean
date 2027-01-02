import Percolator.Core.Proofs.LateKeeper
import Percolator.Core.Proofs.StoryShown

/-!
# The premises of `oneStepPerUpdate` hold together

At `idle` all three have a portfolio, no position of the first market has lost beyond its own money or more than one
booking can take, and no side of the market is cut. Then the price goes from 1.09 to 1.10.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.LateKeeper

theorem idle_market : marketAt (chain idle) market =
    live 1090000 1011 4611686029327387904 4611686007527387904 3 1600000000 0 := still_market rfl

theorem idle_short : ∀ p, PortfolioOf (chain idle) program dex p → shortIn (chain idle) market p = 0 := by
  intro p is
  obtain ⟨who, rfl⟩ := who_of (by decide +kernel) is
  have booked_ : ∀ l ∈ legsOf [annHigher, annSecond] [bobLess] [cleoHeld, cleoSecond] who, l.market = market →
      shortBy (chain idle) l = 0 := by
    intro l member there
    unfold shortBy booked result
    rw [there, idle_market]
    revert l member there
    cases who <;> decide +kernel
  unfold shortIn
  rw [last_positions (w := idle) rfl rfl rfl who]
  refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n member => ?_
  obtain ⟨l, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨inside, there⟩ := List.mem_filter.mp inside
  exact booked_ l inside (of_decide_eq_true there)

/-- All premises of `oneStepPerUpdate` at once, with one price update of the market in the history. -/
theorem shown4h : ∃ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (value : Nat),
    Reached Percolator.Core.program dep c ∧ MarketOf c dep.progId dex k ∧
    (∀ p, PortfolioOf c dep.progId dex p → shortIn c k p = 0) ∧
    HistoryPath (StepFits dep dex k value 0) c es c' ∧ KeySignsNothing (marketAt c k).bankruptcyBufferAuth es ∧
    MarketOf c' dep.progId dex k ∧ (marketAt c' k).marketId = (marketAt c k).marketId ∧
    (marketAt c' k).status ≠ STATUS_RESOLVED ∧ (es.filter (UpdatesPrice k)).length = 1 := by
  obtain ⟨calls, step⟩ := to_risen
  have bound : sideValue (marketAt (chain idle) market) ≤ 2000000000 := by
    rw [idle_market]
    decide +kernel
  refine ⟨dep, dex, market, chain idle, chain risen, _, 2000000000, reached_from way_idle, by decide +kernel,
    idle_short, .entry ⟨⟨step, fun _ => bound⟩, fun _ => ?_, ?_⟩ (.nil _), ?_, by decide +kernel, ?_, ?_, ?_⟩
  · have uncut : Uncut (marketAt (chain idle) market) := by
      rw [idle_market]
      unfold Uncut
      decide +kernel
    exact Nat.le_of_eq (ite_eq_left uncut)
  · exact fits_idle.1
  · intro metas sg data cs member
    obtain ⟨-, rfl, -, -⟩ := TxEntry.ours.inj (List.mem_singleton.mp member)
    rw [idle_market]
    decide +kernel
  · rw [risen_market, idle_market]
    rfl
  · rw [risen_market]
    decide
  · rw [List.filter_cons_of_pos]
    · rfl
    · exact decide_eq_true ⟨rfl, _, List.mem_cons_self, rfl⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
