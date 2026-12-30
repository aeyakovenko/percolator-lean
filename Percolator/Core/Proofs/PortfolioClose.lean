import Percolator.Core.Proofs.Portfolio

/-! # Debts that free money does not pay, and what closing one position does -/
namespace Percolator.Core.Proofs.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle

/-! ### Who is broke -/

/-- What stays unpaid of each debt when `free` pays them one after the other. -/
def missing : Nat → List Position → List Nat
  | _, [] => []
  | free, q :: rest => (q.debt.toNat - free) :: missing (free - q.debt.toNat) rest

/-- Free money pays the debts in the order of the list, as far as it goes. -/
theorem payAll_ok {l : List Position} : ∀ {free free' : UInt64} {r : List Position},
    (payAll free l).eval = .ok (free', r) →
    free'.toNat = free.toNat - debts l ∧ r.map (·.debt.toNat) = missing free.toNat l := by
  induction l with
  | nil =>
    intro free free' r h
    simp only [payAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons q l ih =>
    intro free free' r h
    simp only [payAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨f1, q1⟩, h1, ⟨f2, r1⟩, h2, rfl, rfl⟩ := h
    obtain ⟨a, b, -, -⟩ := payOne_ok h1
    obtain ⟨c, d⟩ := ih h2
    dsimp only at *
    simp only [debts, List.map_cons, List.sum_cons, missing] at c ⊢
    exact ⟨by omega, by rw [b, d, a]⟩

/-! ### What closing one position does to its market -/

/-- Contracts that `units` of a side stand for, rounded down. -/
def contractsDown (s : Side) (units : UInt64) : Nat :=
  if s.units ≤ s.contracts then units.toNat else units.toNat * s.contracts.toNat / s.units.toNat
/-- Contracts are gone while units are left, or fewer than one contract is left for a thousand units. -/
def TooFar (contracts own other : Nat) : Prop :=
  (contracts = 0 ∧ 0 < own) ∨ (0 < contracts ∧ (contracts * 1000 < own ∨ contracts * 1000 < other))

theorem cutTooFar_iff {n u : UInt64} (hn : n.toNat < 2 ^ 50) :
    cutTooFar n u = true ↔ (n.toNat = 0 ∧ 0 < u.toNat) ∨ (0 < n.toNat ∧ n.toNat * 1000 < u.toNat) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have k : (1000 : UInt64).toNat = 1000 := rfl
  have e (x : UInt64) : x = 0 ↔ x.toNat = 0 := UInt64.toNat_inj.symm
  have m : (n * 1000).toNat = n.toNat * 1000 := by rw [UInt64.toNat_mul, k, Nat.mod_eq_of_lt (by omega)]
  unfold cutTooFar
  split
  · rename_i h
    rw [e] at h
    simp only [ne_eq, e, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · rename_i h
    rw [e] at h
    rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, m]
    omega

theorem staysActive_iff {a : Bool} {b had n u v : UInt64} (hn : n.toNat < 2 ^ 50) :
    staysActive a b had n u v = true ↔
      a = true ∧ b.toNat ≠ 0 ∧ ¬ (had.toNat ≠ 0 ∧ TooFar n.toNat u.toNat v.toNat) := by
  have e (x : UInt64) : x = 0 ↔ x.toNat = 0 := UInt64.toNat_inj.symm
  simp only [staysActive, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    ← Bool.not_eq_true, cutTooFar_iff hn, ne_eq, e, TooFar, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- Closing one position. The buffer pays, the pool gets it, the position is gone. The other side keeps its units and
    gives up its contracts only while the market stays active. -/
theorem close_ok {q q' : Position} (hn : q.side.contracts.toNat < 2 ^ 50) (h : (close q).eval = .ok q') :
    let gone := contractsDown q.side q.trader.units
    let left := q.side.contracts.toNat - gone
    let paid := min q.debt.toNat q.rest.buffer.toNat
    q.rest.mayClose = true ∧ q'.trader = ⟨0, 0, 0, 0, 0, 0⟩ ∧ q'.debt.toNat = q.debt.toNat - paid ∧
    q'.rest.buffer.toNat = q.rest.buffer.toNat - paid ∧
    q'.pool.cash.toNat + q'.pool.insurance.toNat = q.pool.cash.toNat + q.pool.insurance.toNat + paid ∧
    q'.pool.lent.toNat = q.pool.lent.toNat - paid ∧ q'.pool.owed = q.pool.owed ∧
    q'.pool.insurance.toNat + q'.pool.lent.toNat = q.pool.insurance.toNat + q.pool.lent.toNat ∧
    gone ≤ q.side.contracts.toNat ∧ q'.side.contracts.toNat = left ∧
    q'.side.units.toNat + q.trader.units.toNat = q.side.units.toNat ∧ q'.side.k = q.side.k ∧
    q'.rest.openPositions.toNat + 1 = q.rest.openPositions.toNat ∧ q'.rest.units = q.rest.units ∧
    (q'.terms.active = true ↔ q.terms.active = true ∧ q'.rest.buffer.toNat ≠ 0 ∧
      ¬ (q.side.contracts.toNat ≠ 0 ∧ TooFar left q'.side.units.toNat q.rest.units.toNat)) ∧
    q'.rest.contracts.toNat + (if q'.terms.active then gone else 0) = q.rest.contracts.toNat := by
  simp only [close, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨u, h1, p, ⟨ins, h2, cash, h3, rfl⟩, c, h4, own, h5, units, h6, open', h7, oth, h8, rfl⟩ := h
  have hc : c.toNat = contractsDown q.side q.trader.units := by
    rw [Scalar.eval_ite] at h4
    unfold contractsDown
    by_cases hh : q.side.units ≤ q.side.contracts
    · simp only [hh, decide_true, ↓reduceIte] at h4 ⊢
      exact congrArg UInt64.toNat (Except.ok.inj h4).symm
    · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
      exact (mulDivFloor_exact h4).2.2.1
  have m1 := least_toNat q.debt q.rest.buffer
  have s1 := sub_toNat (a := q.rest.buffer) (b := least q.debt q.rest.buffer) (by omega)
  have s2 := sub_toNat (a := q.debt) (b := least q.debt q.rest.buffer) (by omega)
  have m2 := least_toNat (least q.debt q.rest.buffer) q.pool.lent
  have s3 := sub_toNat (a := q.pool.lent) (b := least (least q.debt q.rest.buffer) q.pool.lent) (by omega)
  have s4 := sub_toNat (a := least q.debt q.rest.buffer) (b := least (least q.debt q.rest.buffer) q.pool.lent)
    (by omega)
  have a2 := (checkedAdd_exact h2).2.2
  have a3 := (checkedAdd_exact h3).2.2
  obtain ⟨l5, -, a5⟩ := checkedSub_exact h5
  obtain ⟨l6, -, a6⟩ := checkedSub_exact h6
  obtain ⟨l7, -, a7⟩ := checkedSub_exact h7
  obtain ⟨l8, -, a8⟩ := checkedSub_exact h8
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have act := staysActive_iff (a := q.terms.active) (b := q.rest.buffer - least q.debt q.rest.buffer) (u := units)
    (had := q.side.contracts) (v := q.rest.units) (n := own) (by omega)
  generalize staysActive _ _ _ _ _ _ = active at *
  intro gone left paid
  have hg : gone = c.toNat := hc.symm
  have hl : left = own.toNat := by omega
  clear_value gone left
  refine ⟨require_ok h1, rfl, s2.trans (by omega), s1.trans (by omega), ?_, ?_, rfl, ?_, by omega, hl.symm, ?_, rfl,
    ?_, rfl, by rw [hl]; exact act, ?_⟩ <;> dsimp only
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hg]
    cases active <;> simp only [Bool.false_eq_true, ↓reduceIte] at l8 a8 ⊢ <;> omega

end Percolator.Core.Proofs.Portfolio
