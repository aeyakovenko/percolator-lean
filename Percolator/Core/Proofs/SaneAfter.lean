import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.History
import Percolator.Core.Proofs.WithdrawSane

/-!
# From `Sane` right after a call to `Sane` in the history

The lemmas about `Sane` speak of `d.after`, where the accounts that the call emptied are gone already. A history goes on
from `d.committed`. `Sane` sees no difference: what is removed was no market and no portfolio.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Positions (Sane)

/-- What the call leaves without SOL did not change, or it has not the size of a market or a portfolio. -/
theorem sane_committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {pid dex : Pubkey} (clean : ∀ k, (d.committed.acctOrEmpty k).lamports = 0 →
      SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k) ∨
      (d.committed.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat ∧
        (d.committed.acctOrEmpty k).data.size ≠ Rec.Portfolio.accountSize.toNat ∧
        (d.committed.acctOrEmpty k).data.size ≠ Rec.Dex.size.toNat)
    (sane : Sane d.after pid dex) : Sane d.committed pid dex := by
  rw [d.after_eq ok] at sane
  refine Withdraw.sane_records sane fun k is => ?_
  rcases removed d.c d.committed k with same | ⟨-, old, empty, changed⟩
  · exact same.symm
  obtain ⟨noMarket, noPortfolio, noDex⟩ := (clean k empty).resolve_left changed
  rcases is with ⟨-, h⟩ | h | h | h | h
  · exact absurd h.2.1 noDex
  · exact absurd (old.symm.trans h.2.1) (by decide)
  · exact absurd (old.symm.trans h.2.1) (by decide)
  · exact absurd h.2.1 noMarket
  · exact absurd h.2.1 noPortfolio

/-- For a call that leaves no data in an account without SOL. -/
theorem sane_step_of_call {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {pid dex : Pubkey} {sg : List Pubkey} (kept : Kept pid dex sg d.c d.after) (clean : NoRemains d.c d.committed)
    (named : LiveDex d.c pid dex) (sane : ∀ dex, Sane d.after pid dex) :
    Step pid d.c d.committed ∧ ∀ dex, Sane d.committed pid dex := by
  refine ⟨step_of_call d ok kept clean named, fun dex => sane_committed d ok (fun k none => ?_) (sane dex)⟩
  refine (clean k none).imp id fun empty => ?_
  rw [empty]
  decide

/-- For a call that pays from `src` to `dst` and changes one record. A token account without SOL is no record. -/
theorem sane_payment {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {pid dex record src dst mint auth : Pubkey} {amount : UInt64} {keys : List Pubkey} (only : d.OnlyChanges keys)
    (listed : ∀ k ∈ keys, k = record ∨ k = src ∨ k = dst) (held : (d.after.acctOrEmpty record).lamports ≠ 0)
    (moved : Transferred d.c d.committed mint src dst auth amount) (sane : Sane d.after pid dex) :
    Sane d.committed pid dex := by
  refine sane_committed d ok (fun k none => ?_) sane
  by_cases here : k = record
  · subst here
    rw [← d.after_survivor ok held] at none
    exact absurd none held
  by_cases paid : k = src ∨ k = dst
  · have size : (d.committed.acctOrEmpty k).data.size = 165 := by
      rcases paid with rfl | rfl
      · exact moved.sourceBytes.2.1.trans moved.source.2.1
      · exact moved.destinationBytes.2.1.trans moved.destination.2.1
    rw [size]
    exact .inr (by decide)
  · rw [only k fun inside => (listed k inside).elim here paid]
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.Never
