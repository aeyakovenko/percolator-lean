import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Proofs.EwmaHandler

/-!
# Percolator.Oracles.Proofs.EwmaCrankSteps

The steps of the mark in 64-bit words are those of the page, in numbers: towards a target, and up or down with the
premium.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankSteps

open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Proofs.EwmaHandler (ite_min)

theorem max_price_small : MAX_PRICE.toNat < 2 ^ 63 := by decide
theorem bps_nat : BPS_DEN.toNat = 10000 := by decide

theorem goesTo (x : Facts) (t a : UInt64) (near : a.toNat = x.allowed) :
    x.GoesTo t (computeSettleStepU64 x.mkt.mark t a x.mkt.empty) := by
  unfold Facts.GoesTo computeSettleStepU64
  rw [← near]
  generalize x.mkt.mark = m
  cases x.mkt.empty
  case true => rfl
  simp only [Bool.false_eq_true, ite_false, ge_iff_le]
  by_cases h : m ≤ t
  · have h' := UInt64.le_iff_toNat_le.mp h
    have hs : (if t - m < a then t - m else a).toNat = min a.toNat (t.toNat - m.toNat) := by
      rw [ite_min, UInt64.toNat_sub_of_le _ _ h, Nat.min_comm]
    simp only [h, h', ite_true]
    have := t.toNat_lt
    rw [UInt64.toNat_add, hs]
    omega
  · have h' := mt UInt64.le_iff_toNat_le.mpr h
    have hle : t ≤ m := UInt64.le_iff_toNat_le.mpr (by omega)
    have hs : (if m - t < a then m - t else a).toNat = min a.toNat (m.toNat - t.toNat) := by
      rw [ite_min, UInt64.toNat_sub_of_le _ _ hle, Nat.min_comm]
    simp only [h, h', ite_false]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hs]
    omega

theorem upCand_toNat {m n : UInt64} (hm : m ≤ MAX_PRICE) :
    (if n <= MAX_PRICE - m then m + n else MAX_PRICE).toNat
      = min (m.toNat + n.toNat) MAX_PRICE.toNat := by
  have hm' := UInt64.le_iff_toNat_le.mp hm
  have hM := max_price_small
  split
  · rename_i h
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_sub_of_le _ _ hm] at h'
    rw [UInt64.toNat_add]
    omega
  · rename_i h
    have h' := mt UInt64.le_iff_toNat_le.mpr h
    rw [UInt64.toNat_sub_of_le _ _ hm] at h'
    omega

theorem downCand_toNat (m n : UInt64) :
    (if m > n && m - n > BPS_DEN then m - n else BPS_DEN).toNat
      = max (m.toNat - n.toNat) BPS_DEN.toNat := by
  have hB := bps_nat
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := UInt64.le_of_lt h.1
    have h2 := UInt64.lt_iff_toNat_lt.mp h.2
    rw [UInt64.toNat_sub_of_le _ _ h1] at h2 ⊢
    omega
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
    by_cases h1 : n < m
    · have h2 := mt UInt64.lt_iff_toNat_lt.mpr (h h1)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)] at h2
      omega
    · have h2 := mt UInt64.lt_iff_toNat_lt.mpr h1
      omega

theorem clamp_up (m cand L d : UInt64) (hc : m ≤ MAX_PRICE → m ≤ cand) (hm : m ≤ MAX_PRICE) :
    (clampToBand m cand L d true).toNat
      = max m.toNat (min cand.toNat (min (L.toNat + d.toNat) MAX_PRICE.toNat)) := by
  have hM := max_price_small
  have hmc := UInt64.le_iff_toNat_le.mp (hc hm)
  unfold clampToBand
  simp only [ite_true]
  have hhi : (if (decide (d ≤ MAX_PRICE) && decide (L ≤ MAX_PRICE - d)) = true then L + d
      else MAX_PRICE).toNat = min (L.toNat + d.toNat) MAX_PRICE.toNat := by
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := UInt64.le_iff_toNat_le.mp h.2
      rw [UInt64.toNat_sub_of_le _ _ h.1] at h2
      have h1 := UInt64.le_iff_toNat_le.mp h.1
      rw [UInt64.toNat_add]
      omega
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      by_cases h1 : d ≤ MAX_PRICE
      · have h2 := mt UInt64.le_iff_toNat_le.mpr (h h1)
        rw [UInt64.toNat_sub_of_le _ _ h1] at h2
        have := UInt64.le_iff_toNat_le.mp h1
        omega
      · have h2 := mt UInt64.le_iff_toNat_le.mpr h1
        omega
  generalize (if (decide (d ≤ MAX_PRICE) && decide (L ≤ MAX_PRICE - d)) = true then L + d
      else MAX_PRICE) = hi at hhi ⊢
  rw [← hhi]
  have hm' := UInt64.le_iff_toNat_le.mp hm
  split
  · rename_i h1
    have := UInt64.le_iff_toNat_le.mp h1
    omega
  · rename_i h1
    have := mt UInt64.le_iff_toNat_le.mpr h1
    split
    · rename_i h2
      have := UInt64.le_iff_toNat_le.mp h2
      omega
    · rename_i h2
      have := mt UInt64.le_iff_toNat_le.mpr h2
      omega

theorem clamp_down (m cand L d : UInt64) (hc : cand.toNat ≤ m.toNat ∨ m.toNat < BPS_DEN.toNat)
    (hm : BPS_DEN ≤ m) :
    (clampToBand m cand L d false).toNat
      = min m.toNat (max cand.toNat (max (L.toNat - d.toNat) BPS_DEN.toNat)) := by
  have hB := bps_nat
  have hm' := UInt64.le_iff_toNat_le.mp hm
  unfold clampToBand
  simp only [Bool.false_eq_true, ite_false]
  have hlo : (if (decide (L > d) && decide (L - d > BPS_DEN)) = true then L - d
      else BPS_DEN).toNat = max (L.toNat - d.toNat) BPS_DEN.toNat := by
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := UInt64.lt_iff_toNat_lt.mp h.2
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h.1)] at h2 ⊢
      omega
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      by_cases h1 : d < L
      · have h2 := mt UInt64.lt_iff_toNat_lt.mpr (h h1)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)] at h2
        omega
      · have h2 := mt UInt64.lt_iff_toNat_lt.mpr h1
        omega
  generalize (if (decide (L > d) && decide (L - d > BPS_DEN)) = true then L - d
      else BPS_DEN) = lo at hlo ⊢
  rw [← hlo]
  split
  · rename_i h1
    have := UInt64.le_iff_toNat_le.mp h1
    omega
  · rename_i h1
    have := mt UInt64.le_iff_toNat_le.mpr h1
    split
    · rename_i h2
      have := UInt64.le_iff_toNat_le.mp h2
      omega
    · rename_i h2
      have := mt UInt64.le_iff_toNat_le.mpr h2
      omega

end Percolator.Oracles.Proofs.EwmaCrankSteps
