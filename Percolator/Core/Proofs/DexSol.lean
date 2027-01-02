import Percolator.Core.Audit.Positions
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.PromiseHandler

/-!
# The DEX keeps its SOL, and no market has the number 0

`Sane` says that the DEX account holds SOL. A call that writes only other accounts keeps that. `numbered` reads the
market's number from `Sane`.
-/

namespace Percolator.DexSol

open LeanSVM LeanSVM.Verify Percolator.Core.Audit

/-- An account of this size is no DEX. -/
theorem ne_dex_size {c : Chain} {pid k w : Pubkey} {n : Nat} (isDex : DexOf c pid k)
    (size : (c.acctOrEmpty w).data.size = n) (other : n ≠ Rec.Dex.size.toNat) : k ≠ w := fun e =>
  other (size.symm.trans (e ▸ isDex.2.1))

/-- The DEX line of `Sane` for a DEX account that the call did not change. -/
theorem dex_rich {c c' : Chain} {pid dex k : Pubkey} {P : Prop}
    (rich : k = dex ∧ DexOf c pid k ∨ P → (c.acctOrEmpty k).lamports ≠ 0) (e : k = dex) (isDex : DexOf c' pid k)
    (same : c'.acctOrEmpty k = c.acctOrEmpty k) : (c'.acctOrEmpty k).lamports ≠ 0 := by
  rw [same]
  exact rich (.inl ⟨e, by unfold DexOf at isDex ⊢; rwa [same] at isDex⟩)

/-- No market has the number 0. -/
theorem numbered {c : Chain} {pid dex k : Pubkey} (sane : Positions.Sane c pid dex)
    (is : MarketOf c pid dex k) : (marketAt c k).marketId ≠ 0 :=
  (sane.2.2.1 k is).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A call does not turn back the clock: so no premium is set in the future after it either. -/
theorem later {entry : LeanSVM.Ptr → LeanSVM.SolanaM Unit} {op : UInt8} {n : Nat}
    (d : LeanSVM.Verify.Attempt entry op n) (ok : d.ok) : d.c.slot.toNat ≤ d.after.slot.toNat := by
  rw [d.after_eq ok]
  unfold LeanSVM.Verify.Attempt.committed
  obtain ⟨post, run, accepted⟩ := ok
  rw [d.result_of_run run accepted]
  exact Nat.le_refl _

theorem committed_later {entry : LeanSVM.Ptr → LeanSVM.SolanaM Unit} {op : UInt8} {n : Nat}
    (d : LeanSVM.Verify.Attempt entry op n) (ok : d.ok) : d.c.slot.toNat ≤ d.committed.slot.toNat := by
  unfold LeanSVM.Verify.Attempt.committed
  obtain ⟨post, run, accepted⟩ := ok
  rw [d.result_of_run run accepted]
  exact Nat.le_refl _

theorem after_committed {entry : LeanSVM.Ptr → LeanSVM.SolanaM Unit} {op : UInt8} {n : Nat}
    (d : LeanSVM.Verify.Attempt entry op n) (ok : d.ok) : d.after.slot.toNat ≤ d.committed.slot.toNat := by
  rw [d.after_eq ok]
  exact Nat.le_refl _

end Percolator.DexSol

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.DexSol."

namespace Percolator
export DexSol (ne_dex_size dex_rich numbered)
end Percolator
