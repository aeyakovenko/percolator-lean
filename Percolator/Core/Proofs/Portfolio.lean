import Percolator.Core.Impl.Portfolio
import Percolator.Core.Proofs.Settle

/-! # What bringing a whole portfolio up to date does, proved for every input that it accepts -/
namespace Percolator.Core.Proofs.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

/-! ### Order -/

/-- Two positions settle to the same result in either order. -/
theorem settleOne_swap {w w1 w2 : Purse} {a a' b b' : Position} (h1 : (settleOne w a).eval = .ok (w1, a'))
    (h2 : (settleOne w1 b).eval = .ok (w2, b')) :
    ∃ v, (settleOne w b).eval = .ok (v, b') ∧ (settleOne v a).eval = .ok (w2, a') := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h1 h2
  obtain ⟨⟨m1, y1, o1⟩, a1, x1, a2, ⟨r1, g1⟩, a3, p1, a4, f1, a5, e1, a6, d1, a7, rfl, rfl⟩ := h1
  obtain ⟨⟨m2, y2, o2⟩, b1, x2, b2, ⟨r2, g2⟩, b3, p2, b4, f2, b5, e2, b6, d2, b7, rfl, rfl⟩ := h2
  dsimp only at *
  obtain ⟨-, -, n5⟩ := checkedAdd_exact a5
  obtain ⟨-, -, n6⟩ := checkedAdd_exact a6
  obtain ⟨-, -, n7⟩ := checkedAdd_exact a7
  obtain ⟨i5, -, m5⟩ := checkedAdd_exact b5
  obtain ⟨i6, -, m6⟩ := checkedAdd_exact b6
  obtain ⟨i7, -, m7⟩ := checkedAdd_exact b7
  have add {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) : (checkedAdd x y).eval = .ok (x + y) :=
    (checkedAdd_eval_ok_iff _ _ _ _).mpr ⟨h, rfl, add_toNat h⟩
  have c5 := add (x := w.free) (y := x2.cash - least x2.cash x2.mm) (by omega)
  have k5 := (checkedAdd_exact c5).2.2
  have c6 := add (x := w.free + (x2.cash - least x2.cash x2.mm)) (y := g2.cash) (by omega)
  have k6 := (checkedAdd_exact c6).2.2
  have c7 := add (x := w.debt) (y := o2) (by omega)
  have k7 := (checkedAdd_exact c7).2.2
  have r5 := add (x := w.free + (x2.cash - least x2.cash x2.mm) + g2.cash)
    (y := x1.cash - least x1.cash x1.mm) (by omega)
  have q5 := (checkedAdd_exact r5).2.2
  have r6 := add (x := w.free + (x2.cash - least x2.cash x2.mm) + g2.cash + (x1.cash - least x1.cash x1.mm))
    (y := g1.cash) (by omega)
  have q6 := (checkedAdd_exact r6).2.2
  have r7 := add (x := w.debt + o2) (y := o1) (by omega)
  have q7 := (checkedAdd_exact r7).2.2
  refine ⟨⟨w.free + (x2.cash - least x2.cash x2.mm) + g2.cash, w.debt + o2⟩, ?_, ?_⟩
  · simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    exact ⟨_, b1, x2, b2, _, b3, p2, b4, _, c5, _, c6, _, c7, rfl, rfl⟩
  · simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    refine ⟨_, a1, x1, a2, _, a3, p1, a4, _, r5, _, r6, _, r7, ?_, rfl⟩
    rw [Purse.mk.injEq]
    constructor <;> apply UInt64.toNat_inj.mp <;> omega

/-- In whatever order the positions come, the same money is free, the same debt is left, and every position ends the
    same. -/
theorem settleAll_order {l l2 : List Position} (hp : l.Perm l2) : ∀ {w w' : Purse} {r : List Position},
    (settleAll w l).eval = .ok (w', r) → ∃ r2, (settleAll w l2).eval = .ok (w', r2) ∧ r.Perm r2 := by
  induction hp with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons q _ ih =>
    intro w w' r h
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w1, q1⟩, h1, ⟨w2, r1⟩, h2, rfl, rfl⟩ := h
    obtain ⟨r2, h3, h4⟩ := ih h2
    refine ⟨q1 :: r2, ?_, h4.cons _⟩
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    exact ⟨_, h1, _, h3, rfl, rfl⟩
  | swap a b l =>
    intro w w' r h
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w1, b1⟩, h1, ⟨w2, r1⟩, ⟨⟨w3, a1⟩, h2, ⟨w4, r2⟩, h3, rfl, rfl⟩, rfl, rfl⟩ := h
    obtain ⟨v, h4, h5⟩ := settleOne_swap h1 h2
    refine ⟨a1 :: b1 :: r2, ?_, .swap _ _ _⟩
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    exact ⟨_, h4, _, ⟨_, h5, _, h3, rfl⟩, rfl, rfl⟩
  | trans _ _ ih1 ih2 =>
    intro w w' r h
    obtain ⟨r1, h1, p1⟩ := ih1 h
    obtain ⟨r2, h2, p2⟩ := ih2 h1
    exact ⟨r2, h2, p1.trans p2⟩

/-! ### Locks -/

def locked (l : List Position) : Nat := (l.map (·.trader.cash.toNat)).sum
/-- What the locks lack up to the maintenance margins. -/
def lacking (l : List Position) : Nat := (l.map fun q => q.trader.mm.toNat - q.trader.cash.toNat).sum

/-- Filling the locks only moves free money. It takes what the locks lack, or everything. -/
theorem fillLocks_ok (l : List Position) : ∀ free : UInt64,
    (fillLocks free l).1.toNat = free.toNat - lacking l ∧
    (fillLocks free l).1.toNat + locked (fillLocks free l).2 = free.toNat + locked l := by
  induction l with
  | nil => intro free; simp [fillLocks, lacking, locked]
  | cons q l ih =>
    intro free
    have m := least_toNat free (excess q.trader.mm q.trader.cash)
    rw [excess_toNat] at m
    have s := sub_toNat (a := free) (b := least free (excess q.trader.mm q.trader.cash)) (by omega)
    have b1 := q.trader.mm.toNat_lt
    have b2 := q.trader.cash.toNat_lt
    have a := add_toNat (a := q.trader.cash) (b := least free (excess q.trader.mm q.trader.cash)) (by omega)
    obtain ⟨i1, i2⟩ := ih (free - least free (excess q.trader.mm q.trader.cash))
    simp only [fillLocks, lacking, locked, List.map_cons, List.sum_cons] at i1 i2 ⊢
    omega

theorem locked_perm {l r : List Position} (h : l.Perm r) : locked l = locked r := (h.map _).sum_nat
theorem lacking_perm {l r : List Position} (h : l.Perm r) : lacking l = lacking r := (h.map _).sum_nat

/-- The order of the positions decides neither whether the portfolio is refused as broke, nor how much money is free
    afterwards, nor how much is locked in total. -/
theorem refreshAll_order {free free' : UInt64} {l l2 r : List Position} (hp : l.Perm l2)
    (h : (refreshAll free l).eval = .ok (free', r)) :
    ∃ r2, (refreshAll free l2).eval = .ok (free', r2) ∧ locked r2 = locked r := by
  simp only [refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨w, s⟩, h1, u, h2, h3⟩ := h
  obtain ⟨s2, h4, p⟩ := settleAll_order hp h1
  have a := fillLocks_ok s (w.free - w.debt)
  have b := fillLocks_ok s2 (w.free - w.debt)
  rw [← lacking_perm p, ← locked_perm p] at b
  dsimp only at h3
  rw [h3] at a
  dsimp only at a
  refine ⟨(fillLocks (w.free - w.debt) s2).2, ?_, by omega⟩
  simp only [refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨_, h4, u, h2, ?_⟩
  exact Prod.ext (UInt64.toNat_inj.mp (by dsimp only; omega)) rfl

/-! ### Money -/

/-- What one position did: its market and the trader exchange exactly the booked gain or loss, and the trader's own
    money pays first. -/
theorem settleOne_ok {w w' : Purse} {q q' : Position} (h : (settleOne w q).eval = .ok (w', q')) :
    (w'.free.toNat + q'.trader.cash.toNat + q'.trader.unpaid.toNat : Int) + w.debt.toNat =
      w.free.toNat + q.trader.cash.toNat + q.trader.unpaid.toNat + booked q.side.k q.pool q.trader + w'.debt.toNat ∧
    (w.debt.toNat < w'.debt.toNat → q'.trader.cash.toNat = 0 ∧ q'.trader.unpaid.toNat = 0) ∧
    w.free.toNat ≤ w'.free.toNat ∧ w.debt.toNat ≤ w'.debt.toNat ∧
    q'.trader.cash.toNat ≤ q'.trader.mm.toNat ∧ q'.trader.entryK = q.side.k ∧ q'.trader.units = q.trader.units := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, x2, h2, ⟨p2, x3⟩, h3, p3, h4, f1, h5, f2, h6, d2, h7, rfl, rfl⟩ := h
  dsimp only at *
  obtain ⟨m1, k1, b1⟩ := settle_ok q.terms.lendBps h1
  obtain ⟨e, -, -⟩ := setMargins_ok h2
  obtain ⟨m2, k2, z⟩ := payGains_ok h3
  have hc : x2.cash = x1.cash := by rw [e]
  have hu : x2.unpaid = x1.unpaid := by rw [e]
  have hn : x2.units = x1.units := by rw [e]
  have hk : x2.entryK = x1.entryK := by rw [e]
  have w1 := m1.worth
  have w2 := m2.worth
  have hm : x3.mm = x2.mm := by
    simp only [payGains, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, rfl⟩ := h3
    rfl
  have l1 := least_toNat x2.cash x2.mm
  have s1 := sub_toNat (a := x2.cash) (b := least x2.cash x2.mm) (by omega)
  have a5 := (checkedAdd_exact h5).2.2
  have a6 := (checkedAdd_exact h6).2.2
  have a7 := (checkedAdd_exact h7).2.2
  have z0 : (0 : UInt64).toNat = 0 := rfl
  simp only [worth, hu, z0] at w1 w2
  rw [hc] at s1 l1 a5 ⊢
  refine ⟨by omega, ?_, by omega, by omega, by rw [hm]; omega, k2.trans (hk.trans k1),
    m2.units.trans (hn.trans m1.units)⟩
  intro hd
  have b := b1 (by omega)
  omega

end Percolator.Core.Proofs.Portfolio
