import Percolator.LimitBook.Fill
import LeanSVM.Verify.PassedWalk

/-!
# The first eight bytes of an order (`percolator-lean#277`)

The loop reads them as one word and changes single bytes of it. These say that the word is `headOf` the order, before
and after.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify LeanSVM.Verify.PassedWalk

/-- Eight bytes, the lowest first. -/
def bytes8 (a b c d e f g h : UInt8) : UInt64 :=
  a.toUInt64 ||| b.toUInt64 <<< 8 ||| c.toUInt64 <<< 16 ||| d.toUInt64 <<< 24 ||| e.toUInt64 <<< 32 |||
  f.toUInt64 <<< 40 ||| g.toUInt64 <<< 48 ||| h.toUInt64 <<< 56

theorem headOf_eq (r : Order) : headOf r =
    bytes8 r.active r.kind r.buys r.flags r.link r.reserved1 r.reserved2 r.reserved3 := rfl

theorem read64_bytes (data : ByteArray) (at_ : Nat) : byteArrayReadU64 data at_ =
    bytes8 (byteArrayRead data at_) (byteArrayRead data (at_ + 1)) (byteArrayRead data (at_ + 2))
      (byteArrayRead data (at_ + 3)) (byteArrayRead data (at_ + 4)) (byteArrayRead data (at_ + 5))
      (byteArrayRead data (at_ + 6)) (byteArrayRead data (at_ + 7)) := by
  unfold byteArrayReadU64 byteArrayReadU32 bytes8
  simp only [Nat.add_assoc, Nat.reduceAdd]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt64]
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt32.toNat_toBitVec, UInt64.toNat_toBitVec,
    UInt32.reduceToNat, UInt64.reduceToNat, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have cases : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases cases with h | h | h | h | h | h | h | h
  all_goals
    simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Nat.sub_sub,
      Nat.reduceAdd]

theorem setByte0 (a b c d e f g h v : UInt8) :
    setByte (bytes8 a b c d e f g h) 0 v = bytes8 v b c d e f g h := by
  have mask : ∀ k < 64, (0xFFFFFFFFFFFFFF00#64).getLsbD k = decide (8 ≤ k) := by decide
  unfold setByte bytes8
  rw [show (0xFFFFFFFFFFFFFFFF : UInt64) - (0xFF : UInt64) <<< (8 * 0) = UInt64.ofBitVec 0xFFFFFFFFFFFFFF00#64 from rfl,
    show (8 : UInt64) * 0 = 0 from rfl]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.reduceToNat, BitVec.reduceToNat,
    Nat.reducePow, Nat.reduceMod, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  rw [mask k hk]
  have cases : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases cases with r | r | r | r | r | r | r | r
  all_goals
    simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Nat.sub_sub,
      Nat.reduceAdd, Nat.sub_zero]

theorem setByte3 (a b c d e f g h v : UInt8) :
    setByte (bytes8 a b c d e f g h) 3 v = bytes8 a b c v e f g h := by
  have mask : ∀ k < 64, (0xFFFFFFFF00FFFFFF#64).getLsbD k = decide (k < 24 ∨ 32 ≤ k) := by decide
  unfold setByte bytes8
  rw [show (0xFFFFFFFFFFFFFFFF : UInt64) - (0xFF : UInt64) <<< (8 * 3) = UInt64.ofBitVec 0xFFFFFFFF00FFFFFF#64 from rfl,
    show (8 : UInt64) * 3 = 24 from rfl]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.reduceToNat, BitVec.reduceToNat,
    Nat.reducePow, Nat.reduceMod, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  rw [mask k hk]
  have cases : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases cases with r | r | r | r | r | r | r | r
  all_goals
    simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Nat.sub_sub,
      Nat.reduceAdd, Nat.sub_zero]

theorem setByte4 (a b c d e f g h v : UInt8) :
    setByte (bytes8 a b c d e f g h) 4 v = bytes8 a b c d v f g h := by
  have mask : ∀ k < 64, (0xFFFFFF00FFFFFFFF#64).getLsbD k = decide (k < 32 ∨ 40 ≤ k) := by decide
  unfold setByte bytes8
  rw [show (0xFFFFFFFFFFFFFFFF : UInt64) - (0xFF : UInt64) <<< (8 * 4) = UInt64.ofBitVec 0xFFFFFF00FFFFFFFF#64 from rfl,
    show (8 : UInt64) * 4 = 32 from rfl]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.reduceToNat, BitVec.reduceToNat,
    Nat.reducePow, Nat.reduceMod, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  rw [mask k hk]
  have cases : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases cases with r | r | r | r | r | r | r | r
  all_goals
    simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Nat.sub_sub,
      Nat.reduceAdd, Nat.sub_zero]

end Percolator.LimitBook
