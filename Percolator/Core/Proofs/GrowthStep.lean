import Percolator.Core.Proofs.History

/-!
# Positions grow only with consent

What each operation owes to sentence 6 of the never page (`GrowthOpStep`). The sentence is proved from it in
`GrowthRows.lean`: the table of the operations that keep `Sane` stands after the trades, which need this file.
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

end Percolator.Core.Proofs.Never
