import Percolator.Core.Audit.Positions
import LeanSVM.Verify.Hygiene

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
theorem numbered {c : Chain} {pid dex k : Pubkey} (sane : Audit.Positions.Sane c pid dex)
    (is : Audit.MarketOf c pid dex k) : (Audit.marketAt c k).marketId ≠ 0 :=
  (sane.2.2.1 k is).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Percolator.DexSol

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.DexSol."

namespace Percolator
export DexSol (ne_dex_size dex_rich numbered)
end Percolator
