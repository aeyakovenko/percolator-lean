import Percolator.Core.Audit.Positions

/-!
# The DEX keeps its SOL

`Sane` says that the DEX account holds SOL. A call that writes only other accounts keeps that.
-/

namespace Percolator

open LeanSVM LeanSVM.Verify Percolator.Core.Audit

/-- A DEX account is not an account of another size. -/
theorem ne_of_dex {c c' : Chain} {pid k w : Pubkey} {n : Nat} (isDex : DexOf c pid k)
    (size : (c'.acctOrEmpty w).data.size = n) (same : (c'.acctOrEmpty w).data.size = (c.acctOrEmpty w).data.size)
    (other : n ≠ Rec.Dex.size.toNat) : k ≠ w := fun e =>
  other (size.symm.trans (same.trans (e ▸ isDex.2.1)))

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

end Percolator
