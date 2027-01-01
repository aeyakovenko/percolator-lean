import Percolator.Core.Proofs.TakeoverPiece

/-! # Nobody is blocked: the parts of a takeover that must succeed -/
namespace Percolator.Core.Proofs.TakeoverWorks

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side shareUp shareDown shareOfValue most excess greatest least contractsDown partsAt)
open Percolator.Core.Impl.TradeStep (Terms movePremium)
open Percolator.Core.Impl.TradeMoney (Split split pay)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks

/-! ### How much, and the fee -/

/-- `shareUp` never refuses, not even for a share of nothing. -/
theorem shareUp_always (a b d : UInt64) : ∃ q, (shareUp a b d).eval = .ok q := by
  by_cases hd : 0 < d.toNat
  · exact shareUp_works a b hd
  · have z : d = 0 := UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
    simp only [shareUp, shareDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    refine ⟨_, most, ?_, rfl⟩
    rw [Scalar.eval_ite, z, decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))]
    rfl

theorem enoughFor_works {t : Terms} {feeBps short : UInt64} {s : Side} (mark : t.mark.toNat ≤ 10 ^ 12)
    (hs : short.toNat ≤ 2 ^ 57) : ∃ n, (enoughFor t feeBps s short).eval = .ok n := by
  have r : (rounding t.mark s).toNat ≤ 2 ^ 57 := by
    rw [TakeoverHelps.rounding_eq]
    unfold TakeoverHelps.roundingNat
    split <;> omega
  obtain ⟨v, h2⟩ := shareUp_always (short + rounding t.mark s) BPS_DEN (excess t.mmBps feeBps)
  obtain ⟨n, h3⟩ := shareUp_always v POS_SCALE t.mark
  simp only [enoughFor, Scalar.eval_ok_bind]
  exact ⟨n, _, add_works (by omega) _, v, h2, h3⟩

theorem smallestPiece_works {t : Terms} {feeBps : UInt64} {s : Side} (mark : t.mark.toNat ≤ 10 ^ 12) :
    ∃ n, (smallestPiece t feeBps s).eval = .ok n := by
  obtain ⟨v, h1⟩ := shareUp_always t.minMargin BPS_DEN t.mmBps
  obtain ⟨n, h2⟩ := shareUp_always v POS_SCALE t.mark
  obtain ⟨k, h3⟩ := enoughFor_works (t := t) (feeBps := feeBps) (short := 0) (s := s) mark (Nat.zero_le _)
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, v, h1, n, h2, k, h3, rfl⟩

theorem needed_works {t : Terms} {feeBps held short smallest : UInt64} {s : Side} (mark : t.mark.toNat ≤ 10 ^ 12)
    (hs : short.toNat ≤ 2 ^ 57) : ∃ n, (needed t feeBps s held short smallest).eval = .ok n := by
  obtain ⟨k, h⟩ := enoughFor_works (t := t) (feeBps := feeBps) (s := s) mark hs
  simp only [needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, k, h, rfl⟩

/-- Asking for everything needed is never refused. -/
theorem taken_all {held asks need smallest : UInt64} (all : need ≤ asks) :
    (taken held asks need smallest).eval = .ok need := by
  have e : least asks need = need := UInt64.toNat_inj.mp (by
    rw [least_toNat]
    exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp all))
  simp only [taken, e, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  exact ⟨(), by simp⟩

/-! ### The sides -/

/-- A hand-over works: the loser takes `qty` of his contracts off and the taker adds them. The two positions together
    are within the side's count. -/
theorem hand_works {s : Side} {xQty xFactor yQty yFactor held qty : UInt64} (oi : s.contracts.toNat ≤ 10 ^ 13)
    (hx : Within s xQty xFactor)
    (both : TradeSides.partsNat s.factor xQty xFactor + TradeSides.partsNat s.factor yQty yFactor ≤
      s.contracts.toNat * PARTS.toNat)
    (hHeld : (contractsDown s.factor xQty xFactor).eval = .ok held) (hr : qty ≤ held) :
    ∃ s' x y, (move s xQty xFactor held qty yQty yFactor qty).eval = .ok (s', x, y) := by
  have eP : PARTS.toNat = 1000000 := rfl
  have few := move_few hx hHeld
  rw [UInt64.le_iff_toNat_le] at hr
  have whole : s.contracts.toNat * PARTS.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul oi (Nat.le_of_eq eP)) (by decide)
  have parts (q f : UInt64) (h : TradeSides.partsNat s.factor q f ≤ s.contracts.toNat * PARTS.toNat) :
      ∃ parts, (partsAt s.factor q f).eval = .ok parts ∧ parts.toNat = TradeSides.partsNat s.factor q f := by
    have g := greatest_toNat f 1
    have o : (1 : UInt64).toNat = 1 := rfl
    have e : TradeSides.partsNat s.factor q f = q.toNat * s.factor.toNat / (greatest f 1).toNat := by
      unfold TradeSides.partsNat
      rw [g, o]
    obtain ⟨r, hr⟩ := floor_works (a := q) (b := s.factor) (d := greatest f 1) (by omega)
      (Nat.lt_of_le_of_lt (e ▸ h) whole)
    exact ⟨r, hr, by rw [(mulDivFloor_exact hr).2.2.1, e]⟩
  obtain ⟨xParts, h1, ex⟩ := parts xQty xFactor (Nat.le_trans (Nat.le_add_right _ _) both)
  obtain ⟨yParts, h2, ey⟩ := parts yQty yFactor (Nat.le_trans (Nat.le_add_left _ _) both)
  have eHeld : held.toNat = xParts.toNat / PARTS.toNat := by
    simp only [contractsDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at hHeld
    obtain ⟨parts, h, rfl⟩ := hHeld
    rw [show parts = xParts from Except.ok.inj (h.symm.trans h1), UInt64.toNat_div]
  have gone : qty.toNat * PARTS.toNat ≤ xParts.toNat := by
    have := Nat.div_mul_le_self xParts.toNat PARTS.toNat
    have := Nat.mul_le_mul_right PARTS.toNat hr
    rw [eHeld] at this
    omega
  have fits : qty.toNat * PARTS.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt gone xParts.toNat_lt
  obtain ⟨off, h3⟩ : ∃ off, (checkedMul qty PARTS).eval = .ok off :=
    ⟨_, (checkedMul_eval_ok_iff ..).mpr ⟨fits, rfl, ofNat_toNat fits⟩⟩
  have eOff := (checkedMul_exact h3).2.2
  obtain ⟨x, h4⟩ : ∃ x, (Scalar.ite (qty = held) (Scalar.pure 0) (checkedSub xParts off)).eval = .ok x := by
    rw [Scalar.eval_ite]
    split
    · exact ⟨0, rfl⟩
    · exact ⟨_, sub_works (by omega) _⟩
  have h6 := fun err => add_works (a := yParts) (b := off) (by omega) err
  have bc := s.contracts.toNat_lt
  have s1 := sub_toNat (a := s.contracts) (b := qty) (by omega)
  have h7 := fun err => add_works (a := s.contracts - qty) (b := qty) (by omega) err
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, _, xParts, h1, off, h3, x, h4, yParts, h2, off, h3, _, h6 _, _, h7 _, rfl⟩

/-- Whoever takes the contracts over needs no larger margin for them than the position had. -/
theorem taker_margin {t : Impl.Settle.Terms} {s s' : Side} {xQty xFactor held qty added bps : UInt64}
    (written : Written xQty xFactor) (hHeld : (contractsDown s.factor xQty xFactor).eval = .ok held)
    (hr : qty ≤ held) (_factor : s'.factor = s.factor) (is : added.toNat = qty.toNat * PARTS.toNat) :
    marginNat t s' added s'.factor bps ≤ marginNat t s xQty xFactor bps := by
  by_cases none_ : added = 0
  · unfold marginNat
    rw [ite_eq_left none_]
    exact Nat.zero_le _
  have eP : PARTS.toNat = 1000000 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  have isHeld := contractsDown_ok written hHeld
  rw [UInt64.le_iff_toNat_le] at hr
  have pos : 0 < qty.toNat := Nat.pos_of_ne_zero fun e => none_ (UInt64.toNat_inj.mp (by
    rw [is, e, Nat.zero_mul, z]))
  have some' : xQty ≠ 0 := fun e => by
    rw [e, z, Nat.zero_mul, Nat.zero_div] at isHeld
    omega
  have contracts : contractsNat s' added s'.factor ≤ contractsNat s xQty xFactor := by
    have own : contractsNat s' added s'.factor ≤ qty.toNat := by
      unfold contractsNat
      rw [is]
      by_cases cut : s'.factor.toNat = 0
      · simp [cut, Percolator.Core.Impl.ceilDiv]
      refine TakeoverHelps.ceil_le (Nat.mul_pos (Nat.pos_of_ne_zero cut) (by decide)) (Nat.le_of_eq ?_)
      ac_rfl
    have up : held.toNat ≤ contractsNat s xQty xFactor := by
      have positive : 0 < xFactor.toNat := written.resolve_left some'
      have d : 0 < xFactor.toNat * PARTS.toNat := Nat.mul_pos positive (by decide)
      have c := (TakeoverHelps.ceil_bounds (xQty.toNat * s.factor.toNat) d).1
      unfold contractsNat
      rw [isHeld]
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (xFactor.toNat * PARTS.toNat)]; exact c)
    omega
  have mono {a b d : Nat} (hd : 0 < d) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
    ceilDiv_le hd hd (Nat.mul_le_mul_right d h)
  have value := mono (d := BPS_DEN.toNat) (by decide) (Nat.mul_le_mul_right bps.toNat
    (mono (d := POS_SCALE.toNat) (by decide) (Nat.mul_le_mul_right t.mark.toNat contracts)))
  unfold marginNat
  rw [ite_eq_right none_, ite_eq_right some']
  omega

end Percolator.Core.Proofs.TakeoverWorks
