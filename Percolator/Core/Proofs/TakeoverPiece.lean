import Percolator.Core.Proofs.TakeoverHelps

/-! # What an accepted piece does to the position that is taken over -/
namespace Percolator.Core.Proofs.TakeoverPiece

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Takeover Percolator.Core.Proofs.TakeoverHelps

/-- `taken` in plain words. -/
theorem taken_ok {held asks need smallest qty : UInt64} (h : (taken held asks need smallest).eval = .ok qty) :
    qty.toNat ≤ need.toNat ∧ (asks = 0 → qty = need) ∧
      (qty = need ∨ (smallest.toNat ≤ qty.toNat ∧ smallest.toNat ≤ (held - qty).toNat / 2)) := by
  simp only [taken, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at h
  obtain ⟨_, ok, rfl⟩ := h
  refine ⟨?_, fun z => by rw [ite_eq_left z], ?_⟩
  · split
    · exact Nat.le_refl _
    · rw [least_toNat]
      exact Nat.min_le_right _ _
  · simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_div,
      show (2 : UInt64).toNat = 2 from rfl] using ok

/-- `needed` in plain words: everything, or at least enough and the smallest piece, and more than that is left. -/
theorem needed_ok {t : Terms} {feeBps held short smallest need : UInt64} {s : Side}
    (h : (needed t feeBps s held short smallest).eval = .ok need) : need = held ∨
      ∃ enough, (enoughFor t feeBps s short).eval = .ok enough ∧ enough.toNat ≤ need.toNat ∧
        smallest.toNat ≤ need.toNat ∧ smallest.toNat + need.toNat < held.toNat := by
  simp only [needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨enough, h1, rfl⟩ := h
  split
  · exact .inl rfl
  · rename_i more
    rw [UInt64.le_iff_toNat_le, excess_toNat] at more
    have := greatest_toNat smallest enough
    exact .inr ⟨enough, h1, by omega, by omega, by omega⟩

/-- **What an accepted piece does.** `s` is the side before and `s'` after; `mm` is the margin before. -/
theorem piece_ok {t : Terms} {feeBps had held asks lock mm smallest need qty fee took added : UInt64} {s s' : Side}
    (hC : s.contracts ≤ s.units) (hHad : had ≤ s.units)
    (hHeld : held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) (few : held.toNat ≤ 10 ^ 13)
    (mark : 0 < t.mark.toNat ∧ t.mark.toNat ≤ 10 ^ 12) (bps : t.mmBps.toNat ≤ 10 ^ 4)
    (hmm : mm.toNat = marginNat t.toTerms s had t.mmBps) (short : lock.toNat < mm.toNat)
    (h1 : (smallestPiece t feeBps s).eval = .ok smallest)
    (h2 : (needed t feeBps s held (mm - lock) smallest).eval = .ok need)
    (h3 : (taken held asks need smallest).eval = .ok qty)
    (h4 : (feeFor t feeBps s had held lock qty).eval = .ok fee)
    (h5 : (move s had held qty qty).eval = .ok (s', took, added)) :
    qty ≤ held ∧ fee.toNat ≤ lock.toNat ∧ (had - took = 0 ∨
      (marginNat t.toTerms s' (had - took) t.mmBps + fee.toNat < mm.toNat ∧
        (qty = need → marginNat t.toTerms s' (had - took) t.mmBps + fee.toNat ≤ lock.toNat))) := by
  obtain ⟨a1, -, a2⟩ := taken_ok h3
  have b := needed_ok h2
  have le : qty ≤ held := by
    rw [UInt64.le_iff_toNat_le]
    rcases b with rfl | ⟨_, -, -, -, b⟩ <;> omega
  have m := TradeSides.move_ok hC hHad hHeld le h5
  obtain ⟨units, u1, pos, u2⟩ := feeFor_ok h4
  -- the fee fits in the lock
  have feeFits : fee.toNat ≤ lock.toNat := by
    have : units.toNat ≤ had.toNat := by
      by_cases e : qty = held
      · rw [ite_eq_left e] at u1
        rw [u1]
        exact Nat.le_refl _
      · rw [ite_eq_right e] at u1
        simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h5
        obtain ⟨_, -, _, c, -, -, -, -, -, -, -, rfl, -⟩ := h5
        rw [Scalar.eval_ite, decide_eq_false e] at c
        rw [Except.ok.inj (u1.symm.trans c)]
        exact m.enough
    have : lock.toNat * units.toNat / had.toNat ≤ lock.toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm had.toNat]; exact Nat.mul_le_mul_left _ this)
    omega
  refine ⟨le, feeFits, ?_⟩
  by_cases whole : qty = held
  · left
    rw [m.all (by rw [whole, hHeld])]
    exact UInt64.sub_self _
  right
  have less : qty.toNat < held.toNat :=
    Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp le) fun e => whole (UInt64.toNat_inj.mp e)
  have left_ := sub_toNat (UInt64.le_iff_toNat_le.mp le)
  -- neither the piece nor the rest is too small
  have parts : smallest.toNat ≤ qty.toNat ∧ (1 ≤ smallest.toNat → smallest.toNat + qty.toNat < held.toNat) := by
    rcases a2 with e | ⟨p1, p2⟩
    · subst e
      rcases b with e | ⟨_, -, -, b1, b2⟩
      · exact absurd e whole
      · exact ⟨b1, fun _ => b2⟩
    · exact ⟨p1, fun _ => by omega⟩
  have small := smallestPiece_ok mark.1 mark.2 h1 (by omega)
  have rest := parts.2 small.some
  -- what is left is worth at least the smallest piece
  have r1 := m.remover.1
  have r2 := contracts_left hC m
  have r3 := (contractsNat_worth s' (had - took)).2
  have r4 := (contractsNat_worth s had).1
  have r5 := sub_toNat m.enough
  rw [r5] at r3
  rw [← hHeld] at r1 r4
  have r6 : (if s.contracts < s.units then 2 else 0) ≤ 2 := by split <;> decide
  have one := small.some
  have some : had - took ≠ 0 := fun e => by
    rw [← r5, e] at r1
    have : TradeSides.worth s'.units.toNat s'.contracts.toNat (0 : UInt64).toNat = 0 := by
      unfold TradeSides.worth
      split
      · rfl
      · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]
    omega
  have byValue := small.byValue (contractsNat s' (had - took)) (by omega) (by omega)
  have hFee : fee.toNat ≤ valueFee t.mark.toNat feeBps.toNat qty.toNat := by
    unfold valueFee
    omega
  constructor
  · rw [hmm]
    have := piece_helps (short := 0) hC m bps (Nat.le_of_lt small.more) some
      (by rw [Nat.zero_add]; exact small.helps _ parts.1 (by omega)) byValue hFee
    omega
  · intro e
    subst e
    rcases b with e | ⟨enough, b0, b1, -, -⟩
    · exact absurd e whole
    · have := piece_helps hC m bps (Nat.le_of_lt small.more) some
        (enoughFor_ok mark.1 mark.2 small.more b0 b1 (by omega)) byValue hFee
      rw [← hmm, sub_toNat (Nat.le_of_lt short)] at this
      omega

end Percolator.Core.Proofs.TakeoverPiece
