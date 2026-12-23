import Percolator.Core.Proofs.TradePurse

/-!
# The purse of an accepted trade, exactly

What `addAll`, `settled` and `topAll` did to the money and the margin sums of one trader, from the fact that they
worked. Only the positions' old numbers have to be inside the purse's sums, which `Sane` gives.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradePurse

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat least_toNat)

theorem addAll_exact {l : List Fill} : ∀ {p r : Purse}, (addAll p l).eval = .ok r →
    total l (·.old.lock) ≤ p.locked.toNat → total l (·.old.mm) ≤ p.allMm.toNat →
    total l (·.old.im) ≤ p.allIm.toNat →
    r.free = p.free ∧
    r.locked.toNat + total l (·.old.lock) = p.locked.toNat + total l (·.new.lock) ∧
    r.allMm.toNat + total l (·.old.mm) = p.allMm.toNat + total l (·.new.mm) ∧
    r.allIm.toNat + total l (·.old.im) = p.allIm.toNat + total l (·.new.im) ∧
    r.sum.debt.toNat = p.sum.debt.toNat + total l (·.tally.debt) ∧
    r.sum.freed.toNat = p.sum.freed.toNat + total l (·.tally.freed) ∧
    r.sum.gets.toNat = p.sum.gets.toNat + total l (·.tally.gets) ∧
    r.sum.pays.toNat = p.sum.pays.toNat + total l (·.tally.pays) ∧
    (r.sum.needsInitial = true ↔ p.sum.needsInitial = true ∨ ∃ x ∈ l, x.tally.needsInitial = true) := by
  induction l with
  | nil =>
    intro p r h _ _ _
    simp only [addAll, Scalar.eval_ok_pure] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  | cons x l ih =>
    intro p r h hl hm hi
    simp only [addAll, Scalar.eval_ok_bind] at h
    obtain ⟨q, one, rest⟩ := h
    simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at one
    obtain ⟨locked, h1, allMm, h2, allIm, h3, debt, h4, freed, h5, gets, h6, pays, h7, rfl⟩ := one
    simp only [total_cons] at hl hm hi ⊢
    have s1 := sub_toNat (a := p.locked) (b := x.old.lock) (by omega)
    have s2 := sub_toNat (a := p.allMm) (b := x.old.mm) (by omega)
    have s3 := sub_toNat (a := p.allIm) (b := x.old.im) (by omega)
    obtain ⟨-, rfl, e1⟩ := checkedAdd_exact h1
    obtain ⟨-, rfl, e2⟩ := checkedAdd_exact h2
    obtain ⟨-, rfl, e3⟩ := checkedAdd_exact h3
    obtain ⟨-, rfl, e4⟩ := checkedAdd_exact h4
    obtain ⟨-, rfl, e5⟩ := checkedAdd_exact h5
    obtain ⟨-, rfl, e6⟩ := checkedAdd_exact h6
    obtain ⟨-, rfl, e7⟩ := checkedAdd_exact h7
    obtain ⟨f, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ih rest (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
    dsimp only at f k1 k2 k3 k4 k5 k6 k7 k8
    refine ⟨f, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [k8, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨y, hy, h⟩)
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_self, h⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl (.inr h)
        · exact .inr ⟨y, hy, h⟩

/-- Filling up the locks moves free money into them and makes none, if the full locks fit. -/
theorem topAll_keeps {l : List Position} : ∀ {p : Purse}, (∀ x ∈ l, x.lock ≤ x.mm) →
    p.locked.toNat + missing l < 2 ^ 64 → let r := (topAll p l).1
    r.free.toNat + r.locked.toNat = p.free.toNat + p.locked.toNat ∧ r.allMm = p.allMm ∧ r.allIm = p.allIm ∧
    r.sum = p.sum := by
  induction l with
  | nil => exact fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | cons x l ih =>
    intro p short fits r
    have le := UInt64.le_iff_toNat_le.mp (short x List.mem_cons_self)
    have s := sub_toNat le
    have m := least_toNat (x.mm - x.lock) p.free
    have cons : missing (x :: l) = x.mm.toNat - x.lock.toNat + missing l := rfl
    rw [cons] at fits
    have s2 := sub_toNat (a := p.free) (b := Impl.Settle.least (x.mm - x.lock) p.free) (by omega)
    have a2 := add_toNat (a := p.locked) (b := Impl.Settle.least (x.mm - x.lock) p.free) (by omega)
    have one : (topUp p x).1.free.toNat + (topUp p x).1.locked.toNat = p.free.toNat + p.locked.toNat := by
      change (p.free - _).toNat + (p.locked + _).toNat = _
      omega
    have room : (topUp p x).1.locked.toNat + missing l < 2 ^ 64 := by
      change (p.locked + _).toNat + missing l < _
      omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (p := (topUp p x).1) (fun y hy => short y (List.mem_cons_of_mem _ hy)) room
    exact ⟨h1.trans one, h2, h3, h4⟩

end Percolator.Core.Proofs.TradePurse
