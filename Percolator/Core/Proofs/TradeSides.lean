import Percolator.Core.Impl.TradeSides
import Percolator.Core.Proofs.Settle

/-! # What one fill does to the positions on a side, proved for every fill that is accepted

This is the arithmetic of the trade sentences 2, 7 and 10. A position is written in millionths of a contract at the factor
of its side, and `move` writes only the two positions of the trade, so nobody else's position can change. -/
namespace Percolator.Core.Proofs.TradeSides

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.TradeSides Percolator.Core.Proofs.Settle
open Percolator.Core.Impl.Settle (Side partsAt)

/-- A position at the side's factor, in millionths of a contract, rounded down. -/
def partsNat (sideFactor qty factor : UInt64) : Nat := qty.toNat * sideFactor.toNat / max factor.toNat 1

theorem partsAt_ok {sideFactor qty factor r : UInt64} (h : (partsAt sideFactor qty factor).eval = .ok r) :
    r.toNat = partsNat sideFactor qty factor := by
  unfold partsAt at h
  have e := (mulDivFloor_exact h).2.2.1
  rw [greatest_toNat, show (1 : UInt64).toNat = 1 from rfl] at e
  exact e

/-- What an accepted fill did to one side. `s` is before and `s'` after. `x` is written for the one who takes off and
    `y` for the one who adds. -/
structure Moved (s s' : Side) (xQty xFactor held removes yQty yFactor adds x y : UInt64) : Prop where
  index : s'.k = s.k
  factor : s'.factor = s.factor
  /-- Exact, cut or not. -/
  contracts : s'.contracts.toNat + removes.toNat = s.contracts.toNat + adds.toNat
  /-- Who takes all his whole contracts off has nothing left. -/
  all : removes = held → x = 0
  /-- Who takes off less keeps the rest to a millionth. -/
  rest : removes ≠ held → x.toNat + removes.toNat * PARTS.toNat = partsNat s.factor xQty xFactor
  added : y.toNat = partsNat s.factor yQty yFactor + adds.toNat * PARTS.toNat

theorem move_ok {s s' : Side} {xQty xFactor held removes yQty yFactor adds x y : UInt64}
    (hr : removes.toNat ≤ s.contracts.toNat)
    (h : (move s xQty xFactor held removes yQty yFactor adds).eval = .ok (s', x, y)) :
    Moved s s' xQty xFactor held removes yQty yFactor adds x y := by
  simp only [move, Scalar.eval_ok_bind] at h
  obtain ⟨xParts, h1, off, h2, x', h3, yParts, h4, on, h5, y', h6, contracts, h7, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have e1 := partsAt_ok h1
  have e2 := (checkedMul_exact h2).2.2
  have e4 := partsAt_ok h4
  have e5 := (checkedMul_exact h5).2.2
  have e6 := (checkedAdd_exact h6).2.2
  have e7 := (checkedAdd_exact h7).2.2
  rw [sub_toNat hr] at e7
  rw [Scalar.eval_ite] at h3
  refine ⟨rfl, rfl, by dsimp only; omega, fun a => ?_, fun a => ?_, by omega⟩
  · rw [decide_eq_true a] at h3
    exact (Except.ok.inj h3).symm
  · rw [decide_eq_false a] at h3
    obtain ⟨le, e, -⟩ := checkedSub_exact h3
    subst e
    rw [sub_toNat le, e2, e1]
    omega

end Percolator.Core.Proofs.TradeSides
