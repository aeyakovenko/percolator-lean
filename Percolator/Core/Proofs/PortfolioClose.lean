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

/-- Contracts of the closed position, rounded down. -/
def goneOf (q : Position) : Nat :=
  q.trader.qty.toNat * q.side.factor.toNat / (q.trader.factor.toNat * PARTS.toNat)
/-- The other side's factor after it gave up its share of `left` contracts. -/
def cutOf (q : Position) (left : Nat) : Nat :=
  if q.side.contracts.toNat = 0 then 0 else q.rest.factor.toNat * left / q.side.contracts.toNat

private theorem empty_iff (a b : UInt64) : (a == 0 && b == 0) = true ↔ a.toNat = 0 ∧ b.toNat = 0 := by
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
  exact Iff.rfl

/-! How `close` writes a number of the market: `active`, `empty` and `o` (the factor would be too small) decide. -/

private theorem own_contracts (a e : Bool) (o : Prop) [Decidable o] (x : UInt64) :
    (if a = true then (if (decide o || e) = true then 0 else x) else if e = true then 0 else x).toNat =
      if e = true ∨ (a = true ∧ o) then 0 else x.toNat := by
  by_cases h : o
  all_goals cases a <;> cases e <;> simp [h]

private theorem other_contracts (a e : Bool) (o : Prop) [Decidable o] (x c : UInt64) :
    (if a = true then (if (decide o || e) = true then 0 else x) else if e = true then 0 else c).toNat =
      if e = true ∨ (a = true ∧ o) then 0 else if a = true then x.toNat else c.toNat := by
  by_cases h : o
  all_goals cases a <;> cases e <;> simp [h]

private theorem own_factor (n a : Bool) (o : Prop) [Decidable o] (one f : UInt64) :
    (if n = true then one else if (a && decide o) = true then 0 else f).toNat =
      if n = true then one.toNat else if a = true ∧ o then 0 else f.toNat := by
  by_cases h : o
  all_goals cases n <;> cases a <;> simp [h]

private theorem other_factor (n a : Bool) (o : Prop) [Decidable o] (one f c : UInt64) :
    (if n = true then one else if (!a) = true then f else if o then 0 else c).toNat =
      if n = true then one.toNat else if a = true then if o then 0 else c.toNat else f.toNat := by
  by_cases h : o
  all_goals cases n <;> cases a <;> simp [h]

/-- Closing one position. The bankruptcy buffer pays, the pool gets it, the position is gone. The other side keeps its
    positions; while the market stays active its factor falls by the share of the contracts that it gives up. Where the
    factor would fall below a thousandth, and where no position is left at all, the market counts no contract. -/
theorem close_ok {q q' : Position} (written : Written q.trader.qty q.trader.factor) (h : (close q).eval = .ok q') :
    let gone := goneOf q
    let left := q.side.contracts.toNat - gone
    let paid := min q.debt.toNat q.rest.bankruptcyBuffer.toNat
    let empty := q'.rest.ownHolders.toNat = 0 ∧ q.rest.holders.toNat = 0
    let out := q'.terms.active = true ∧ cutOf q left < FACTOR_FLOOR.toNat
    q.rest.mayClose = true ∧ q'.trader = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ q'.debt.toNat = q.debt.toNat - paid ∧
    q'.rest.bankruptcyBuffer.toNat = q.rest.bankruptcyBuffer.toNat - paid ∧
    q'.pool.cash.toNat + q'.pool.crossMarginBuffer.toNat = q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat + paid ∧
    q'.pool.lent.toNat = q.pool.lent.toNat - paid ∧ q'.pool.owed = q.pool.owed ∧
    q'.pool.crossMarginBuffer.toNat + q'.pool.lent.toNat = q.pool.crossMarginBuffer.toNat + q.pool.lent.toNat ∧
    gone ≤ q.side.contracts.toNat ∧
    q'.rest.ownHolders.toNat + 1 = q.rest.ownHolders.toNat ∧ q'.rest.holders = q.rest.holders ∧
    q'.side.contracts.toNat = (if empty ∨ out then 0 else left) ∧
    q'.rest.contracts.toNat =
      (if empty ∨ out then 0 else if q'.terms.active then left else q.rest.contracts.toNat) ∧
    q'.side.factor.toNat =
      (if q'.rest.ownHolders.toNat = 0 then FACTOR_ONE.toNat else if out then 0 else q.side.factor.toNat) ∧
    q'.rest.factor.toNat = (if q.rest.holders.toNat = 0 then FACTOR_ONE.toNat
      else if q'.terms.active then if cutOf q left < FACTOR_FLOOR.toNat then 0 else cutOf q left
      else q.rest.factor.toNat) ∧
    q'.side.k = q.side.k ∧ q'.rest.openPositions.toNat + 1 = q.rest.openPositions.toNat ∧
    (q'.terms.active = true ↔ q.terms.active = true ∧ q'.rest.bankruptcyBuffer.toNat ≠ 0) := by
  simp only [close, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨u, h1, p, ⟨ins, h2, cash, h3, rfl⟩, c, h4, own, h5, cut, h6, holders, h7, open', h8, rfl⟩ := h
  have hc : c.toNat = goneOf q := contractsDown_ok written h4
  have m1 := least_toNat q.debt q.rest.bankruptcyBuffer
  have s1 := sub_toNat (a := q.rest.bankruptcyBuffer) (b := least q.debt q.rest.bankruptcyBuffer) (by omega)
  have s2 := sub_toNat (a := q.debt) (b := least q.debt q.rest.bankruptcyBuffer) (by omega)
  have m2 := least_toNat (least q.debt q.rest.bankruptcyBuffer) q.pool.lent
  have s3 := sub_toNat (a := q.pool.lent) (b := least (least q.debt q.rest.bankruptcyBuffer) q.pool.lent) (by omega)
  have s4 := sub_toNat (a := least q.debt q.rest.bankruptcyBuffer) (b :=
      least (least q.debt q.rest.bankruptcyBuffer) q.pool.lent)
    (by omega)
  have a2 := (checkedAdd_exact h2).2.2
  have a3 := (checkedAdd_exact h3).2.2
  obtain ⟨l5, -, a5⟩ := checkedSub_exact h5
  obtain ⟨l7, -, a7⟩ := checkedSub_exact h7
  obtain ⟨l8, -, a8⟩ := checkedSub_exact h8
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have hcut : cut.toNat = cutOf q own.toNat := by
    rw [Scalar.eval_ite] at h6
    unfold cutOf
    by_cases none : q.side.contracts = 0
    · simp only [none, decide_true, ↓reduceIte] at h6
      rw [← Except.ok.inj h6, ite_eq_left (show q.side.contracts.toNat = 0 by rw [none]; rfl)]
      rfl
    · simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte] at h6
      rw [ite_eq_right fun z : q.side.contracts.toNat = 0 => none (UInt64.toNat_inj.mp z)]
      exact (mulDivFloor_exact h6).2.2.1
  have act : (q.terms.active && q.rest.bankruptcyBuffer - least q.debt q.rest.bankruptcyBuffer != 0) = true ↔
      q.terms.active = true ∧ (q.rest.bankruptcyBuffer - least q.debt q.rest.bankruptcyBuffer).toNat ≠ 0 := by
    rw [Bool.and_eq_true, bne_iff_ne]
    exact and_congr_right fun _ => not_congr UInt64.toNat_inj.symm
  generalize (q.terms.active && q.rest.bankruptcyBuffer - least q.debt q.rest.bankruptcyBuffer != 0) = active at *
  intro gone left paid
  have hg : gone = c.toNat := hc.symm
  have hl : left = own.toNat := by omega
  clear_value gone left
  intro empty out
  have below : cut < FACTOR_FLOOR ↔ cutOf q left < FACTOR_FLOOR.toNat := by
    rw [hl, ← hcut, UInt64.lt_iff_toNat_lt]
  have isEmpty : (holders == 0 && q.rest.holders == 0) = true ↔ empty := empty_iff _ _
  have noOwn : (holders == 0) = true ↔ holders.toNat = 0 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj]
    exact Iff.rfl
  have noRest : (q.rest.holders == 0) = true ↔ q.rest.holders.toNat = 0 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj]
    exact Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 => exact require_ok h1
  case refine_2 => rfl
  case refine_3 => exact s2.trans (congrArg (q.debt.toNat - ·) m1)
  case refine_4 => exact s1.trans (congrArg (q.rest.bankruptcyBuffer.toNat - ·) m1)
  case refine_5 => dsimp only; omega
  case refine_6 => dsimp only; omega
  case refine_7 => rfl
  case refine_8 => dsimp only; omega
  case refine_9 => omega
  case refine_10 =>
    change holders.toNat + 1 = _
    omega
  case refine_11 => rfl
  case refine_16 => rfl
  case refine_17 => dsimp only; omega
  case refine_18 => exact act
  case refine_12 =>
    dsimp only [out]
    exact (own_contracts ..).trans
      (ite_congr (propext (or_congr isEmpty (and_congr_right fun _ => below))) (fun _ => rfl) fun _ => hl.symm)
  case refine_13 =>
    dsimp only [out]
    refine (other_contracts ..).trans
      (ite_congr (propext (or_congr isEmpty (and_congr_right fun _ => below))) (fun _ => rfl) fun _ => ?_)
    rw [hl]
  case refine_14 =>
    dsimp only [out]
    exact (own_factor ..).trans
      (ite_congr (propext noOwn) (fun _ => rfl) fun _ => ite_congr (propext (and_congr_right fun _ => below))
        (fun _ => rfl) fun _ => rfl)
  case refine_15 =>
    dsimp only
    refine (other_factor ..).trans (ite_congr (propext noRest) (fun _ => rfl) fun _ => ?_)
    refine ite_congr rfl (fun _ => ite_congr (propext below) (fun _ => rfl) fun _ => ?_) fun _ => rfl
    rw [hl, hcut]

end Percolator.Core.Proofs.Portfolio

