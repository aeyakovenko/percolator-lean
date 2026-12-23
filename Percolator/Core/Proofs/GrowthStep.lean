import Percolator.Core.Proofs.MarketHistory

/-!
# Positions grow only with consent

What each operation owes to sentence 6 of the never page (`GrowthOpStep`), and the sentence from it
(`positionsGrowOnlyWithConsent`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions

/-- A portfolio that has a grown position afterwards was one before, and consented. -/
def GrowthAllowed (pid : Pubkey) (c c' : Chain) (e : TxEntry) : Prop := ∀ dex p, PortfolioOf c' pid dex p →
  Grew c c' p → PortfolioOf c pid dex p ∧ Consented c p e

/-- One for each `IxOp`. -/
def GrowthOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Sane c dep.progId dex) →
  byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  GrowthAllowed dep.progId c c' (.ours metas sg data calls)

/-- A step that leaves every record as it is, or a portfolio's positions as they are, grows nothing. -/
theorem not_grew {c c' : Chain} {p : Pubkey} (same : positions c' p = positions c p) : ¬ Grew c c' p := by
  rintro ⟨l', mem, -, none⟩
  exact none ⟨l', same ▸ mem, rfl, rfl, rfl, Nat.le_refl _⟩

theorem growth_other {dep : Deployment} {c c' : Chain} {prog : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (step : EntryStep dep c (.other prog) c') : GrowthAllowed dep.progId c c' (.other prog) := by
  intro dex p is grew
  obtain ⟨owner, data⟩ := other_records ours step dex p (.inr (.inl is))
  refine absurd grew (not_grew ?_)
  unfold positions
  rw [data]

/-- **Sentence 6 of the never page.** -/
theorem positionsGrowOnlyWithConsent (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, GrowthOpStep op) :
    PositionsGrowOnlyWithConsent := by
  intro dep dex p c c' e next is grew
  obtain ⟨reached, -, one⟩ := next
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  cases e with
  | other prog => exact growth_other ours one dex p is grew
  | ours metas sg data calls =>
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact each _ listed dep c c' metas sg data calls reached (reached_numbered opsStep reached)
      (reached_sane opsStep reached).2 rfl one dex p is grew

end Percolator.Core.Proofs.Never
