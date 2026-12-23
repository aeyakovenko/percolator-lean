import Percolator.Oracle.Impl.Feed

/-! The words of a Chainlink ring entry that passed the size check are inside the feed account. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.ChainlinkBounds

open LeanSVM Percolator Percolator.OracleAdapter

theorem ring_index (len cur : UInt32) (h : len ≠ 0) :
    ((cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64).toNat < 2 ^ 32 := by
  have pos : 0 < len.toNat := Nat.pos_of_ne_zero fun z => h (UInt32.toNat_inj.mp z)
  rw [UInt64.toNat_mod, UInt32.toNat_toUInt64]
  exact Nat.lt_trans (Nat.mod_lt _ pos) len.toNat_lt

theorem ring_index_if (len cur : UInt32) :
    (if len = 0 then (0 : UInt64) else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64).toNat < 2 ^ 32 := by
  split
  · decide
  · rename_i h
    exact ring_index len cur h

theorem entry_fits (i : UInt64) (index : i.toNat < 2 ^ 32) {size : UInt64} (off : UInt64)
    (check : size ≥ ChainlinkOff.headerTotal + i * ChainlinkOff.entrySize + ChainlinkOff.entrySize)
    (inside : off.toNat + 8 ≤ ChainlinkOff.entrySize.toNat) :
    (ChainlinkOff.headerTotal + i * ChainlinkOff.entrySize + off).toNat + 8 ≤ size.toNat := by
  have head : ChainlinkOff.headerTotal.toNat < 1000 := by decide
  have width : ChainlinkOff.entrySize.toNat < 1000 := by decide
  have mul : (i * ChainlinkOff.entrySize).toNat = i.toNat * ChainlinkOff.entrySize.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt index) (Nat.le_of_lt width)) (by decide)
  have small : i.toNat * ChainlinkOff.entrySize.toNat < 2 ^ 32 * 1000 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt width))
      (Nat.mul_lt_mul_of_pos_right index (by decide))
  have add : ∀ d : UInt64, d.toNat < 1000 →
      (ChainlinkOff.headerTotal + i * ChainlinkOff.entrySize + d).toNat =
        ChainlinkOff.headerTotal.toNat + i.toNat * ChainlinkOff.entrySize.toNat + d.toNat := by
    intro d hd
    rw [UInt64.toNat_add, UInt64.toNat_add, mul, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have le := UInt64.le_iff_toNat_le.mp check
  rw [add _ width] at le
  rw [add _ (by omega)]
  omega

end Percolator.Oracles.Proofs.ChainlinkBounds
