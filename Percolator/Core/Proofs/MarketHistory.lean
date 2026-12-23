import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.MarketStep

/-!
# Markets along a history

With `MarketOpStep` for every row, every market has one of the three statuses (`reached_statuses`) and sentence 2d of
the never page holds (`aMarketStaysUntilItHasEnded`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- Another program leaves every market as it is, and makes none. -/
theorem marketsLast_other {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (statuses : Statuses c dep.progId) (step : EntryStep dep c (.other p) c') : MarketsLast dep.progId c c' := by
  refine ⟨fun dex k is => .inl ?_, fun dex k is => .inl ?_⟩
  · obtain ⟨owner, data, -⟩ := other_data ours step k is.1
    have same : marketNow c' k = marketNow c k := by
      unfold marketNow
      rw [data]
    refine ⟨?_, same ▸ rfl, same ▸ UInt8.le_refl _, same ▸ statuses dex k is⟩
    unfold MarketOf Audit.marketAt at is ⊢
    rwa [owner, data]
  · obtain ⟨owner, data⟩ := other_records ours step dex k (.inl is)
    unfold MarketOf Audit.marketAt at is ⊢
    rwa [owner, data] at is

theorem statuses_after {pid : Pubkey} {c c' : Chain} (last : MarketsLast pid c c') :
    Statuses c' pid := by
  intro dex k is
  rcases last.opens dex k is with was | new
  · rcases last.stays dex k was with ⟨-, -, -, small⟩ | ⟨-, gone⟩
    · exact small
    · have size := is.2.1
      rw [gone] at size
      exact absurd size (by decide)
  · rw [new]
    decide

/-- What one step of any kind does with the markets. -/
theorem marketsLast_entry (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) {dep : Deployment}
    {a b : Chain} {e : TxEntry} (start : Reached Percolator.Core.program dep a) (statuses : Statuses a dep.progId)
    (one : EntryStep dep a e b) : MarketsLast dep.progId a b := by
  have ours : dep.progId ≠ Pubkey.zero := start.2.1
  cases e with
  | other p => exact marketsLast_other ours statuses one
  | ours metas sg data calls =>
    have entry : dep.entrypoint = Percolator.Core.program := start.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact each _ listed dep a b metas sg data calls start (reached_numbered opsStep start)
      (reached_sane opsStep start).2 statuses rfl one

theorem reached_statuses (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) {dep : Deployment}
    {c : Chain} (reached : Reached Percolator.Core.program dep c) : Statuses c dep.progId := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have statuses : Statuses c₀ dep.progId := fun d k is => absurd is.1 (fresh k)
  clear entry ne fresh
  induction path with
  | nil => exact statuses
  | @entry a b _ e rest one _ ih =>
    refine ih ?_ (statuses_after (marketsLast_entry each start statuses one))
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
  | @reap a _ _ _ ih =>
    have kept : Statuses (reapZeroLamportAccounts a) dep.progId := by
      intro d k is
      have same : (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
        have size := is.2.1
        revert size
        unfold Chain.acctOrEmpty reapZeroLamportAccounts
        cases get : a.accts k with
        | none => simp [get]
        | some acct =>
          by_cases empty : acct.lamports = 0
          · intro size
            simp [get, empty] at size
            exact absurd size (by decide)
          · simp [get, empty]
      have was : MarketOf a dep.progId d k := by
        unfold MarketOf Audit.marketAt at is ⊢
        rwa [same] at is
      have view : marketNow (reapZeroLamportAccounts a) k = marketNow a k := by
        unfold marketNow
        rw [same]
      exact view ▸ statuses d k was
    refine ih ?_ kept
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
  | @time a b _ _ slot accts _ ih =>
    have same : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := fun k => by
      unfold Chain.acctOrEmpty
      rw [accts]
    have kept : Statuses b dep.progId := by
      intro d k is
      have was : MarketOf a dep.progId d k := by
        unfold MarketOf Audit.marketAt at is ⊢
        rwa [same] at is
      have view : marketNow b k = marketNow a k := by
        unfold marketNow
        rw [same]
      exact view ▸ statuses d k was
    refine ih ?_ kept
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩

/-- **Sentence 2d of the never page.** -/
theorem aMarketStaysUntilItHasEnded (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op) :
    AMarketStaysUntilItHasEnded := by
  intro dep dex k c c' e next is
  obtain ⟨reached, -, one⟩ := next
  have last := marketsLast_entry each reached (reached_statuses each reached) one
  exact (last.stays dex k is).imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) id

end Percolator.Core.Proofs.Never
