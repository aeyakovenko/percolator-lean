import Percolator.Core.Audit.Positions
import Percolator.Core.Proofs.Words

/-! # Lemmas about written words that the portfolio proofs use -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize
open Percolator Percolator.Core Percolator.Core.Proofs.Words

theorem clear_of {ws : Contract.Words} {offs : List Nat} (h : ws.map (·.1.toNat) = offs) {o n : Nat}
    (c : ∀ a ∈ offs, o + n ≤ a ∨ a + 8 ≤ o) : Clear ws o n :=
  fun w hw => c _ (h ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)

theorem apart_of {ws : Contract.Words} {offs : List Nat} (h : ws.map (·.1.toNat) = offs) {o : Nat}
    (c : ∀ a ∈ offs, a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) : ∀ w ∈ ws, w.1.toNat = o ∨ o + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ o :=
  fun w hw => c _ (h ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)

theorem put_append (d : ByteArray) (a b : Contract.Words) : put d (a ++ b) = put (put d a) b := List.foldl_append

theorem put_cons (d : ByteArray) (w : UInt64 × UInt64) (ws : Contract.Words) :
    put d (w :: ws) = put (patch d w.1.toNat (u64ToLeBytes w.2)) ws := rfl


end Percolator.Core.Proofs.ClearPosition
