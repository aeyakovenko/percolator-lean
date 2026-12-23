import Percolator.Oracles.Audit.EwmaInit

/-!
# Percolator.Oracles.Proofs.EwmaInit
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaInit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.EwmaInit

/-- The accepted choices pass every check. -/
theorem plan_ok {a : InitArgs} {m : InitMkt} {d : UInt64} (h : (initPlan a m).eval = .ok d) :
    ((m.mark = 0 ∨ BPS_DEN ≤ m.mark) ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN) ∧
    (m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN) ∧
    (a.band ≠ 0 ∧ a.band.toUInt64 * (BPS_DEN + m.mmBps) ≤ (m.imBps - m.mmBps) * BPS_DEN) ∧
    (a.mode = MODE_AFTER_HOURS ∨ a.mode = MODE_TERMINAL) ∧ hasHandler a.feedKind = true ∧
    (1 ≤ a.maxAge ∧ a.maxAge ≤ 9000 ∧ a.maxConf ≤ BPS_DEN ∧ 1 ≤ a.horizon ∧
      a.horizon ≤ MAX_MARK_HORIZON_SLOTS) ∧
    a.settleAge ≤ 9000 ∧ (a.mode = MODE_TERMINAL → hasHandler a.settleKind = true ∧
      BPS_DEN ≤ a.minSettle ∧ a.minSettle ≤ a.maxSettle ∧ a.maxSettle ≤ MAX_PRICE) ∧ 1 ≤ d := by
  unfold initPlan at h
  obtain ⟨_, h1, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h2, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h3, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h4, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h5, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h6, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h7, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h8, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h9, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h10, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, _, h⟩ := Scalar.eval_ok_bind.mp h
  have h1 := Scalar.eval_ok_require.mp h1
  have h2 := Scalar.eval_ok_require.mp h2
  have h3 := Scalar.eval_ok_require.mp h3
  have h4 := Scalar.eval_ok_require.mp h4
  have h5 := Scalar.eval_ok_require.mp h5
  have h6 := Scalar.eval_ok_require.mp h6
  have h7 := Scalar.eval_ok_require.mp h7
  have h8 := Scalar.eval_ok_require.mp h8
  have h9 := Scalar.eval_ok_require.mp h9
  have h10 := Scalar.eval_ok_require.mp h10
  have h := Scalar.eval_ok_pure.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ge_iff_le, gt_iff_lt] at h1 h2 h3 h4 h6 h9 h10
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := h1
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h6
  refine ⟨⟨r1, r2, r3, r4⟩, h2, h3, h4, h5, ⟨g1, g2, g3, g4, g5⟩,
    by simpa using h7, fun ht => ?_, ?_⟩
  · simp only [ht, bne_self_eq_false, Bool.false_or] at h8 h9
    rcases h9 with h9 | h9
    · exact absurd rfl h9
    obtain ⟨⟨⟨⟨_, _⟩, s3⟩, s4⟩, s5⟩ := h9
    exact ⟨h8, s3, s4, s5⟩
  · rw [← h]
    exact h10.1.2

theorem crankable : Crankable := by
  intro a m d h
  obtain ⟨⟨h1, h2, h3, h4⟩, _, _, hm, hk, ⟨_, _, _, hz, _⟩, _, ht, hd⟩ := plan_ok h
  exact ⟨h1, h2, h3, h4, hk, hz, hd, hm, ht⟩

theorem band : Band := by
  intro a m d h
  obtain ⟨_, ⟨hm, hi⟩, ⟨hb, hw⟩, _⟩ := plan_ok h
  refine ⟨hm, hi, hb, ?_⟩
  have i := UInt64.le_iff_toNat_le.mp hi
  have mm := UInt64.le_iff_toNat_le.mp hm
  have bps : BPS_DEN.toNat = 10000 := by decide
  have w := UInt64.le_iff_toNat_le.mp hw
  have e : a.band.toUInt64.toNat = a.band.toNat := UInt16.toNat_toUInt64 _
  have small : a.band.toNat < 65536 := a.band.toNat_lt
  have sum : (BPS_DEN + m.mmBps).toNat = 10000 + m.mmBps.toNat := by
    rw [UInt64.toNat_add, bps]; omega
  have left : a.band.toNat * (10000 + m.mmBps.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt small) (by omega : 10000 + m.mmBps.toNat ≤ 20000))
      (by decide)
  have right : (m.imBps.toNat - m.mmBps.toNat) * 10000 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : m.imBps.toNat - m.mmBps.toNat ≤ 10000))
      (by decide)
  rw [UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ hm, sum, e, bps,
    Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at w
  exact w

theorem ages : Ages := by
  intro a m d h
  obtain ⟨_, _, _, _, _, ⟨g1, g2, _⟩, hs, _⟩ := plan_ok h
  exact ⟨g1, g2, hs⟩

theorem initPromises : InitPromises := { crankable, band, ages }

end Percolator.Oracles.Proofs.EwmaInit
