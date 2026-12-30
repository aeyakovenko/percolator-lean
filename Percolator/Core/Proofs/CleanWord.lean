import LeanSVM.Verify.ReadBytesInverse
import Percolator.Core.Proofs.ClearPositionRecords

/-! # The owner moves money: the capital and the portfolio's first word, which clears the mark of a bankruptcy -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CleanWord
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Core.Proofs.Words
open Percolator.Core.Proofs.ClearPosition

theorem cleaned {d : ByteArray} (size : 136 ≤ d.size) (v : UInt64) :
    let new := put d [(104, v), (0, Rec.Portfolio.cleanWord)]
    Rec.Portfolio.readBytes new = { Rec.Portfolio.readBytes d with bankrupt := 0, capital := v } ∧
      byteArrayReadU32 new 0 = Rec.Portfolio.marker := by
  intro new
  have offs : ([(104, v), (0, Rec.Portfolio.cleanWord)] : Contract.Words).map (·.1.toNat) = [104, 0] := rfl
  have c (o m : Nat) (h : ∀ a ∈ [104, 0], o + m ≤ a ∨ a + 8 ≤ o) := clear_of offs h
  have at_ (o : Nat) (h : (∀ a ∈ [104, 0], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 136) :=
    u64_put (d := d) (apart_of offs h.1) (Nat.le_trans h.2 size)
  have word : byteArrayReadU64 new 0 = Rec.Portfolio.cleanWord := at_ 0 (by decide)
  have halves := LeanSVM.Verify.ReadBytesInverse.u64Of_inj (lo' := Rec.Portfolio.marker) (hi' := 0) word
  refine ⟨?_, halves.1⟩
  have mark : byteArrayReadU32 new 4 = 0 := halves.2
  have capital : byteArrayReadU64 new 104 = v := at_ 104 (by decide)
  svm_struct_congr
    [mark, key_other (c 8 32 (by decide)) d, key_other (c 40 32 (by decide)) d,
      key_other (c 72 32 (by decide)) d, capital,
      u64_other (c 112 8 (by decide)) d, u64_other (c 120 8 (by decide)) d, u64_other (c 128 8 (by decide)) d]

end Percolator.Core.Proofs.CleanWord
