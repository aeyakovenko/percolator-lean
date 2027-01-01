import Percolator.Core.Impl.Portfolio
import Percolator.Core.Proofs.Settle

/-! # What bringing a whole portfolio up to date does, proved for every input that it accepts -/
namespace Percolator.Core.Proofs.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

theorem require_ok {p : Prop} [Decidable p] {e : UInt64} {u : Unit}
    (h : (Scalar.require (decide p) e).eval = .ok u) : p := by
  by_cases hp : p
  · exact hp
  · simp [Scalar.require, hp] at h

/-- A sum of debts that passes is exact. -/
theorem covered {w : Purse} {e : UInt64} {u : Unit}
    (h : (Scalar.require (decide (w.debt ≤ w.free ∧ w.debt ≠ most)) e).eval = .ok u) :
    w.debt.toNat ≤ w.free.toNat ∧ w.debt.toNat < 2 ^ 64 - 1 := by
  obtain ⟨a, b⟩ := require_ok h
  have b := mt UInt64.toNat_inj.mp b
  have := w.debt.toNat_lt
  rw [most_toNat] at b
  exact ⟨UInt64.le_iff_toNat_le.mp a, by omega⟩

theorem capped_toNat (a b : UInt64) : (capped a b).toNat = min (2 ^ 64 - 1) (a.toNat + b.toNat) := by
  have h := a.toNat_lt
  have m := sub_toNat (a := most) (b := a) (by rw [most_toNat]; omega)
  have l := least_toNat b (most - a)
  rw [most_toNat] at m
  rw [capped, add_toNat (by omega)]
  omega

/-! ### Order -/

/-- Two positions settle to the same result in either order. -/
theorem settleOne_swap {w w1 w2 : Purse} {a a' b b' : Position} (h1 : (settleOne w a).eval = .ok (w1, a'))
    (h2 : (settleOne w1 b).eval = .ok (w2, b')) :
    ∃ v, (settleOne w b).eval = .ok (v, b') ∧ (settleOne v a).eval = .ok (w2, a') := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h1 h2
  obtain ⟨⟨m1, y1, o1⟩, a1, x1, a2, ⟨r1, g1⟩, a3, f1, a5, e1, a6, rfl, rfl⟩ := h1
  obtain ⟨⟨m2, y2, o2⟩, b1, x2, b2, ⟨r2, g2⟩, b3, f2, b5, e2, b6, rfl, rfl⟩ := h2
  dsimp only at *
  obtain ⟨-, -, n5⟩ := checkedAdd_exact a5
  obtain ⟨-, -, n6⟩ := checkedAdd_exact a6
  obtain ⟨i5, -, m5⟩ := checkedAdd_exact b5
  obtain ⟨i6, -, m6⟩ := checkedAdd_exact b6
  have add {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) : (checkedAdd x y).eval = .ok (x + y) :=
    (checkedAdd_eval_ok_iff _ _ _ _).mpr ⟨h, rfl, add_toNat h⟩
  have c5 := add (x := w.free) (y := x2.cash - least x2.cash x2.mm) (by omega)
  have k5 := (checkedAdd_exact c5).2.2
  have c6 := add (x := w.free + (x2.cash - least x2.cash x2.mm)) (y := g2.cash) (by omega)
  have k6 := (checkedAdd_exact c6).2.2
  have r5 := add (x := w.free + (x2.cash - least x2.cash x2.mm) + g2.cash)
    (y := x1.cash - least x1.cash x1.mm) (by omega)
  have q5 := (checkedAdd_exact r5).2.2
  have r6 := add (x := w.free + (x2.cash - least x2.cash x2.mm) + g2.cash + (x1.cash - least x1.cash x1.mm))
    (y := g1.cash) (by omega)
  have q6 := (checkedAdd_exact r6).2.2
  refine ⟨⟨w.free + (x2.cash - least x2.cash x2.mm) + g2.cash, capped w.debt o2⟩, ?_, ?_⟩
  · simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    exact ⟨_, b1, x2, b2, _, b3, _, c5, _, c6, rfl, rfl⟩
  · simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    refine ⟨_, a1, x1, a2, _, a3, _, r5, _, r6, ?_, rfl⟩
    rw [Purse.mk.injEq]
    constructor <;> apply UInt64.toNat_inj.mp
    · omega
    · simp only [capped_toNat]
      omega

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

/-! ### Debts -/

def debts (l : List Position) : Nat := (l.map (·.debt.toNat)).sum
theorem debts_perm {l r : List Position} (h : l.Perm r) : debts l = debts r := (h.map _).sum_nat

/-- The purse holds the sum of the debts, up to the largest number. -/
theorem settleAll_debts {l : List Position} : ∀ {w w' : Purse} {r : List Position},
    (settleAll w l).eval = .ok (w', r) → w'.debt.toNat = min (2 ^ 64 - 1) (w.debt.toNat + debts r) := by
  induction l with
  | nil =>
    intro w w' r h
    simp only [settleAll] at h
    obtain ⟨rfl, rfl⟩ := h
    have := w.debt.toNat_lt
    simp only [debts, List.map_nil, List.sum_nil]
    omega
  | cons q l ih =>
    intro w w' r h
    simp only [settleAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨w1, q1⟩, h1, ⟨w2, r1⟩, h2, rfl, rfl⟩ := h
    have i := ih h2
    simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h1
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl, rfl⟩ := h1
    simp only [capped_toNat] at i
    simp only [debts, List.map_cons, List.sum_cons] at i ⊢
    omega

/-- Free money pays one debt, as far as it goes. Nothing else of the position changes except its market's pool. -/
theorem payOne_ok {free free' : UInt64} {q q' : Position} (h : (payOne free q).eval = .ok (free', q')) :
    free'.toNat = free.toNat - q.debt.toNat ∧ q'.debt.toNat = q.debt.toNat - free.toNat ∧
    (collect q.pool (least free q.debt)).eval = .ok q'.pool ∧ q' = { q with pool := q'.pool, debt := q'.debt } := by
  simp only [payOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨p, h1, rfl, rfl⟩ := h
  have m := least_toNat free q.debt
  have a := sub_toNat (a := free) (b := least free q.debt) (by omega)
  have b := sub_toNat (a := q.debt) (b := least free q.debt) (by omega)
  exact ⟨by omega, by dsimp only; omega, h1, rfl⟩

/-- If the free money covers all debts, the order in which they are paid does not matter. -/
theorem payAll_order {l l2 : List Position} (hp : l.Perm l2) : ∀ {free free' : UInt64} {r : List Position},
    debts l ≤ free.toNat → (payAll free l).eval = .ok (free', r) →
    ∃ r2, (payAll free l2).eval = .ok (free', r2) ∧ r.Perm r2 := by
  induction hp with
  | nil => exact fun _ h => ⟨_, h, .refl _⟩
  | cons q _ ih =>
    intro free free' r hd h
    simp only [payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨f1, q1⟩, h1, ⟨f2, r1⟩, h2, rfl, rfl⟩ := h
    simp only [debts, List.map_cons, List.sum_cons] at hd
    obtain ⟨r2, h3, h4⟩ := ih (by have := (payOne_ok h1).1; unfold debts; dsimp only at *; omega) h2
    refine ⟨q1 :: r2, ?_, h4.cons _⟩
    simp only [payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    exact ⟨_, h1, _, h3, rfl, rfl⟩
  | swap a b l =>
    intro free free' r hd h
    simp only [payAll, payOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    simp only [debts, List.map_cons, List.sum_cons] at hd
    obtain ⟨_, ⟨p1, h1, rfl⟩, _, ⟨_, ⟨p2, h2, rfl⟩, ⟨f3, r1⟩, h3, rfl⟩, rfl, rfl⟩ := h
    dsimp only at *
    have full {x y : UInt64} (h : y.toNat ≤ x.toNat) : least x y = y :=
      UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
    have eb := full (x := free) (y := b.debt) (by omega)
    have ea := full (x := free) (y := a.debt) (by omega)
    rw [eb] at h1 h2 h3
    have sb := sub_toNat (a := free) (b := b.debt) (by omega)
    have sa := sub_toNat (a := free) (b := a.debt) (by omega)
    have ea2 := full (x := free - b.debt) (y := a.debt) (by omega)
    have eb2 := full (x := free - a.debt) (y := b.debt) (by omega)
    rw [ea2] at h2 h3
    have t1 := sub_toNat (a := free - b.debt) (b := a.debt) (by omega)
    have t2 := sub_toNat (a := free - a.debt) (b := b.debt) (by omega)
    have same : free - b.debt - a.debt = free - a.debt - b.debt := UInt64.toNat_inj.mp (by omega)
    rw [same] at h3
    refine ⟨{ a with pool := p2, debt := a.debt - a.debt } :: { b with pool := p1, debt := b.debt - b.debt } :: r1,
      ?_, by rw [eb, ea2]; exact .swap _ _ _⟩
    simp only [payAll, payOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
    refine ⟨_, ⟨p2, by rw [ea]; exact h2, rfl⟩, _, ⟨_, ⟨p1, by dsimp only; rw [ea, eb2]; exact h1, rfl⟩, (f3, r1),
      ?_, rfl⟩, rfl, ?_⟩ <;> dsimp only <;> rw [ea, eb2]
    exact h3
  | trans p1 _ ih1 ih2 =>
    intro free free' r hd h
    obtain ⟨r1, h1, q1⟩ := ih1 hd h
    obtain ⟨r2, h2, q2⟩ := ih2 (debts_perm p1 ▸ hd) h1
    exact ⟨r2, h2, q1.trans q2⟩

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
  obtain ⟨⟨w, s⟩, h1, u, h2, ⟨f, t⟩, h3, h4⟩ := h
  have hd := settleAll_debts h1
  have hw := covered h2
  obtain ⟨s2, h5, p⟩ := settleAll_order hp h1
  obtain ⟨t2, h6, p2⟩ := payAll_order p (by have : (0 : UInt64).toNat = 0 := rfl; dsimp only at *; omega) h3
  have a := fillLocks_ok t f
  have b := fillLocks_ok t2 f
  rw [← lacking_perm p2, ← locked_perm p2] at b
  dsimp only at h4
  rw [h4] at a
  dsimp only at a
  refine ⟨(fillLocks f t2).2, ?_, by omega⟩
  simp only [refreshAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨_, h5, u, h2, _, h6, ?_⟩
  exact Prod.ext (UInt64.toNat_inj.mp (by dsimp only; omega)) rfl

/-! ### Money -/

/-- What one position did: its market and the trader exchange exactly the booked gain or loss, and the trader's own
    money pays first. -/
theorem settleOne_ok {w w' : Purse} {q q' : Position} (written : Settle.Written q.trader.qty q.trader.factor)
    (h : (settleOne w q).eval = .ok (w', q')) :
    (w'.free.toNat + q'.trader.cash.toNat + q'.trader.unpaid.toNat : Int) =
      w.free.toNat + q.trader.cash.toNat + q.trader.unpaid.toNat + booked q.side.k q.pool q.trader + q'.debt.toNat ∧
    (0 < q'.debt.toNat → q'.trader.cash.toNat = 0 ∧ q'.trader.unpaid.toNat = 0) ∧
    w.free.toNat ≤ w'.free.toNat ∧ w'.debt = capped w.debt q'.debt ∧
    q'.trader.cash.toNat ≤ q'.trader.mm.toNat ∧ q'.trader.entryK = q.side.k ∧ q'.trader.qty = q.trader.qty ∧ q'.trader.factor = q.trader.factor := by
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, x2, h2, ⟨p2, x3⟩, h3, f1, h5, f2, h6, rfl, rfl⟩ := h
  dsimp only at *
  obtain ⟨m1, k1, b1⟩ := settle_ok q.terms.lendBps q.terms.newMoney written h1
  obtain ⟨e, -, -⟩ := setMargins_ok (x := x1) (by rw [m1.size.1, m1.size.2]; exact written) h2
  obtain ⟨m2, k2, z⟩ := payGains_ok h3
  have hc : x2.cash = x1.cash := by rw [e]
  have hu : x2.unpaid = x1.unpaid := by rw [e]
  have hn : x2.qty = x1.qty ∧ x2.factor = x1.factor := by rw [e]; exact ⟨rfl, rfl⟩
  have hk : x2.entryK = x1.entryK := by rw [e]
  have w1 := m1.worth
  have w2 := m2.worth
  have hm : x3.mm = x2.mm := by
    simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, rfl⟩ := h3
    rfl
  have l1 := least_toNat x2.cash x2.mm
  have s1 := sub_toNat (a := x2.cash) (b := least x2.cash x2.mm) (by omega)
  have a5 := (checkedAdd_exact h5).2.2
  have a6 := (checkedAdd_exact h6).2.2
  have z0 : (0 : UInt64).toNat = 0 := rfl
  simp only [worth, hu, z0] at w1 w2
  rw [hc] at s1 l1 a5 ⊢
  refine ⟨by omega, ?_, by omega, rfl, by rw [hm]; omega, k2.trans (hk.trans k1),
    m2.size.1.trans (hn.1.trans m1.size.1), m2.size.2.trans (hn.2.trans m1.size.2)⟩
  intro hd
  have b := b1 (by omega)
  omega

end Percolator.Core.Proofs.Portfolio
