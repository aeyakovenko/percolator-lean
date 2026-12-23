import Percolator.Core.Impl.TradeSides
import Percolator.Core.Proofs.Settle

/-! # What one fill does to the positions on a side, proved for every fill that is accepted

This is the arithmetic of the trade sentences 1, 8, 10 and 14. Why they hold, for a side of `U` units and `C` contracts,
`C ≤ U`, on which `u` units are worth `u * C / U` contracts, rounded down:

* 10: the contracts are counted, not computed from units. They change by exactly `adds - removes`.
* 14, nobody else shrinks: `adds` contracts bring at most their share of units, and `removes` contracts take at least
  their share. So a unit is never worth less afterwards.
* 14, nobody else grows by more than 2: each of the two roundings is less than one unit or one contract. All that they
  leave over is less than two contracts, for all others together. So it is also true for the units of all others taken
  together. It is NOT true for the sum of their positions: each is rounded down for itself, so many small ones can
  reach their next contract at once (`many_others`).
* 1: the others do not shrink, and the contracts are exact. So the two traders cannot get more than that leaves, and
  they lose less than one contract by the rounding: each is at most 1 off.
* 8: if nobody adds, there is no rounding of `adds`. Then whoever takes off never keeps too much.
* If the side was never cut, `C = U` and nothing is rounded. -/
namespace Percolator.Core.Proofs.TradeSides

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.TradeSides Percolator.Core.Proofs.Settle
open Percolator.Core.Impl.Settle (Side)

/-- The contracts that `u` units of a side are worth. -/
def worth (U C u : Nat) : Nat := if U ≤ C then u else u * C / U

theorem worth_eq {U C u : Nat} (hC : C ≤ U) (hU : 0 < U) : worth U C u = u * C / U := by
  unfold worth
  split
  · obtain rfl : C = U := by omega
    exact (Nat.mul_div_cancel u hU).symm
  · rfl

/-- `n` units are worth less than `k` contracts afterwards, if the others' `V` units leave no more. -/
theorem below {U C U' C' n V k : Nat} (hU' : 0 < U') (all : n + V = U') (up : C * U' ≤ C' * U)
    (h : C' * U < V * C + k * U) : n * C' / U' < k := by
  rw [Nat.div_lt_iff_lt_mul hU']
  refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
  have h1 := Nat.mul_lt_mul_of_pos_left h hU'
  have h2 := Nat.mul_le_mul_left V up
  have e1 : U' * (C' * U) = n * C' * U + V * (C' * U) := by rw [← all]; grind
  have e2 : U' * (V * C + k * U) = V * (C * U') + k * U' * U := by grind
  omega

/-- `n` units are worth at least `k` contracts afterwards, if they were before. -/
theorem least_worth {U C U' C' n k : Nat} (hU : 0 < U) (hU' : 0 < U') (up : C * U' ≤ C' * U)
    (h : k * U ≤ n * C) : k ≤ n * C' / U' := by
  rw [Nat.le_div_iff_mul_le hU']
  refine Nat.le_of_mul_le_mul_right (c := U) ?_ hU
  have h1 := Nat.mul_le_mul_right U' h
  have h2 := Nat.mul_le_mul_left n up
  have e1 : k * U' * U = k * U * U' := by grind
  have e2 : n * C * U' = n * (C * U') := by grind
  have e3 : n * C' * U = n * (C' * U) := by grind
  omega

/-- What an accepted fill did to one side. `s` is before and `s'` after. -/
structure Moved (s s' : Side) (had removes adds taken added : UInt64) : Prop where
  index : s'.k = s.k
  enough : taken.toNat ≤ had.toNat
  units : s'.units.toNat + taken.toNat = s.units.toNat + added.toNat
  /-- Exact, cut or not (10). -/
  contracts : s'.contracts.toNat + removes.toNat = s.contracts.toNat + adds.toNat
  /-- The limits of the side stay (`Limits`). -/
  less : s'.contracts ≤ s'.units
  small : s'.units ≤ MAX_RAW
  /-- Who takes everything off keeps nothing. -/
  all : removes.toNat = worth s.units.toNat s.contracts.toNat had.toNat → taken = had
  /-- The one who takes off is at most 1 off (1), and never keeps too much if nobody adds (8). -/
  remover : let old := worth s.units.toNat s.contracts.toNat had.toNat
    let new := worth s'.units.toNat s'.contracts.toNat (had.toNat - taken.toNat)
    old ≤ new + removes.toNat + 1 ∧ new + removes.toNat ≤ old + 1 ∧ (adds = 0 → new + removes.toNat ≤ old)
  /-- The one who adds is at most 1 off (1). He has `u` units before. -/
  adder : ∀ u, u + had.toNat ≤ s.units.toNat → let old := worth s.units.toNat s.contracts.toNat u
    let new := worth s'.units.toNat s'.contracts.toNat (u + added.toNat)
    old + adds.toNat ≤ new + 1 ∧ new ≤ old + adds.toNat + 1
  /-- Everybody else: nobody shrinks, and nobody grows by more than 2 (14). `w` can be the units of one, or of all
      others together. -/
  others : ∀ w, w + had.toNat ≤ s.units.toNat → let old := worth s.units.toNat s.contracts.toNat w
    let new := worth s'.units.toNat s'.contracts.toNat w
    old ≤ new ∧ new ≤ old + 2
  /-- Never cut: nothing is rounded, and it stays so. -/
  uncut : s.contracts = s.units → s'.contracts = s'.units ∧ taken = removes ∧ added = adds

/-- The same in plain numbers. The two roundings are `ha` and `ht`. -/
theorem numbers {U C had removes adds taken added U' C' : Nat} (hU : 0 < U) (hC : C ≤ U) (hHad : had ≤ U)
    (hr : removes ≤ had * C / U) (cs : C' + removes = C + adds) (us : U' + taken = U + added) (hU' : 0 < U')
    (ha : added * C ≤ adds * U ∧ adds * U < added * C + U ∧ (adds = 0 → added = 0))
    (ht : removes * U ≤ taken * C ∧ taken * C < removes * U + U ∧ taken ≤ had) :
    (had * C / U ≤ (had - taken) * C' / U' + removes + 1 ∧ (had - taken) * C' / U' + removes ≤ had * C / U + 1 ∧
      (adds = 0 → (had - taken) * C' / U' + removes ≤ had * C / U)) ∧
    (∀ u, u + had ≤ U → u * C / U + adds ≤ (u + added) * C' / U' + 1 ∧
      (u + added) * C' / U' ≤ u * C / U + adds + 1) ∧
    ∀ w, w + had ≤ U → w * C / U ≤ w * C' / U' ∧ w * C' / U' ≤ w * C / U + 2 := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨t1, t2, t3⟩ := ht
  have ec : C' * U + removes * U = C * U + adds * U := by rw [← Nat.add_mul, cs, Nat.add_mul]
  have eu : C * U' + taken * C = C * U + added * C := by
    rw [Nat.mul_comm C U', ← Nat.add_mul, us, Nat.add_mul, Nat.mul_comm U C]
  have up : C * U' ≤ C' * U := by omega
  have floor (n : Nat) : n * C / U * U ≤ n * C ∧ n * C < n * C / U * U + U := by
    have := Nat.div_add_mod (n * C) U
    have := Nat.mod_lt (n * C) hU
    rw [Nat.mul_comm (n * C / U)]
    omega
  have comm := Nat.mul_comm U C
  have lift (a b : Nat) (h : b ≤ a) : (a - b) * U + b * U = a * U := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
  have one (k : Nat) : (k + 1) * U = k * U + U := Nat.succ_mul k U
  refine ⟨?_, fun u hu => ?_, fun w hw => ?_⟩
  · obtain ⟨f1, f2⟩ := floor had
    generalize had * C / U = old at *
    have rest : (had - taken) * C + taken * C = had * C := by rw [← Nat.add_mul, Nat.sub_add_cancel t3]
    have V : (had - taken) + (U - had + added) = U' := by omega
    have eV : (U - had + added) * C + had * C = U * C + added * C := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    have l0 := lift _ _ hr
    have low : old - removes - 1 ≤ (had - taken) * C' / U' := by
      by_cases big : removes + 1 ≤ old
      · have l1 := lift _ _ big
        rw [one, ← Nat.sub_sub] at l1
        exact least_worth hU hU' up (by omega)
      · rw [show old - removes - 1 = 0 by omega]
        exact Nat.zero_le _
    have high : (had - taken) * C' / U' < old - removes + 1 + 1 := below hU' V up (by
      rw [one, one]
      omega)
    have exact_ (z : adds = 0) : (had - taken) * C' / U' < old - removes + 1 := below hU' V up (by
      have : adds * U = 0 := by rw [z, Nat.zero_mul]
      rw [one]
      omega)
    generalize (had - taken) * C' / U' = new at *
    exact ⟨by omega, by omega, fun z => by have := exact_ z; omega⟩
  · obtain ⟨f1, f2⟩ := floor u
    generalize u * C / U = old at *
    have V : (u + added) + (U - taken - u) = U' := by omega
    have eV : (U - taken - u) * C + taken * C + u * C = U * C := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    have e : (u + added) * C = u * C + added * C := Nat.add_mul _ _ _
    have sum := Nat.add_mul old adds U
    have low : old + adds - 1 ≤ (u + added) * C' / U' := by
      by_cases z : old + adds = 0
      · rw [z]
        exact Nat.zero_le _
      · have l1 := lift (old + adds) 1 (by omega)
        exact least_worth hU hU' up (by omega)
    have high : (u + added) * C' / U' < old + adds + 1 + 1 := below hU' V up (by
      rw [one, one]
      omega)
    generalize (u + added) * C' / U' = new at *
    exact ⟨by omega, by omega⟩
  · obtain ⟨f1, f2⟩ := floor w
    have low := least_worth hU hU' up f1
    generalize w * C / U = old at *
    have V : w + (U' - w) = U' := by omega
    have eV : (U' - w) * C + w * C = C * U' := by
      rw [← Nat.add_mul, Nat.mul_comm]
      congr 1
      omega
    have high : w * C' / U' < old + 1 + 1 + 1 := below hU' V up (by
      rw [one, one, one]
      omega)
    generalize w * C' / U' = new at *
    exact ⟨low, by omega⟩

/-- There are still at least as many units as contracts. -/
theorem still_less {U C removes adds taken added U' C' : Nat} (hC : C ≤ U) (hr : removes ≤ C) (hU : taken ≤ U)
    (cs : C' + removes = C + adds) (us : U' + taken = U + added) (ha : adds ≤ added)
    (ht : taken * C < removes * U + U) : C' ≤ U' := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hC
  have h1 : (removes + k + 1) * C ≤ taken * C := Nat.mul_le_mul_right C (by omega)
  have h2 : k * C < k * (removes + 1) := by grind
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

theorem move_ok {s s' : Side} {had held removes adds taken added : UInt64} (hC : s.contracts ≤ s.units)
    (hHad : had ≤ s.units) (hHeld : held.toNat = worth s.units.toNat s.contracts.toNat had.toNat)
    (hr : removes ≤ held) (h : (move s had held removes adds).eval = .ok (s', taken, added)) :
    Moved s s' had removes adds taken added := by
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨added', h1, taken', h2, contracts, h3, units, h4, _, h5, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [UInt64.le_iff_toNat_le] at hC hHad hr
  have e3 := (checkedAdd_exact h3).2.2
  have e4 := (checkedAdd_exact h4).2.2
  rw [Scalar.eval_ite] at h1 h2
  have full : removes.toNat = worth s.units.toNat s.contracts.toNat had.toNat → taken' = had := fun e => by
    have : removes = held := UInt64.toNat_inj.mp (e.trans hHeld.symm)
    rw [this, decide_eq_true rfl] at h2
    exact (Except.ok.inj h2).symm
  by_cases empty : s.units.toNat = 0
  · -- Nobody is on this side yet.
    have c0 : s.contracts.toNat = 0 := by omega
    have had0 : had.toNat = 0 := by omega
    have held0 : held.toNat = 0 := by rw [hHeld, empty, c0, had0]; rfl
    have r0 : removes.toNat = 0 := by omega
    have same : s.units = s.contracts := UInt64.toNat_inj.mp (empty.trans c0.symm)
    rw [decide_eq_true (.inr same)] at h1
    obtain rfl := Except.ok.inj h1
    obtain rfl := full (by rw [empty, c0, had0, r0]; rfl)
    rw [sub_toNat (by omega)] at e3 e4
    have id_ (n x : Nat) : worth n n x = x := ite_eq_left (Nat.le_refl n)
    have cu : contracts.toNat = units.toNat := by omega
    refine ⟨rfl, Nat.le_refl _, by dsimp only; omega,
      by dsimp only; omega,
      UInt64.le_iff_toNat_le.mpr (show contracts.toNat ≤ units.toNat by omega), of_decide_eq_true h5,
      full, ?_, fun u hu => ?_, fun w hw => ?_,
      fun _ => ⟨UInt64.toNat_inj.mp cu, UInt64.toNat_inj.mp (had0.trans r0.symm), rfl⟩⟩
    · simp only [cu, id_, empty, c0]
      omega
    · simp only [cu, id_, empty, c0]
      omega
    · simp only [cu, id_, empty, c0]
      omega
  · have hU : 0 < s.units.toNat := Nat.pos_of_ne_zero empty
    rw [worth_eq hC hU] at hHeld full
    have f1 := Nat.div_mul_le_self (had.toNat * s.contracts.toNat) s.units.toNat
    have f2 := Nat.lt_div_mul_add (a := had.toNat * s.contracts.toNat) hU
    rw [← hHeld] at f1 f2
    have heldC : held.toNat ≤ s.contracts.toNat := by
      rw [hHeld]
      refine Nat.div_le_of_le_mul ?_
      exact Nat.mul_le_mul_right _ hHad
    have ha : added'.toNat * s.contracts.toNat ≤ adds.toNat * s.units.toNat ∧
        adds.toNat * s.units.toNat < added'.toNat * s.contracts.toNat + s.units.toNat ∧
        (adds.toNat = 0 → added'.toNat = 0) ∧ adds.toNat ≤ added'.toNat ∧
        (s.contracts = s.units → added' = adds) := by
      by_cases c : adds = 0 ∨ s.units = s.contracts
      · rw [decide_eq_true c] at h1
        obtain rfl := Except.ok.inj h1
        refine ⟨Nat.mul_le_mul_left _ hC, ?_, id, Nat.le_refl _, fun _ => rfl⟩
        rcases c with c | c
        · rw [c]
          simp only [UInt64.toNat_zero, Nat.zero_mul]
          omega
        · rw [c]
          rw [c] at hU
          omega
      · rw [decide_eq_false c] at h1
        obtain ⟨pos, -, -, q1, q2⟩ := mulDivFloor_exact h1
        refine ⟨q1, by rw [Nat.succ_mul] at q2; omega, fun z => absurd (.inl (UInt64.toNat_inj.mp z)) c, ?_,
          fun e => absurd (.inr e.symm) c⟩
        have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left adds.toNat hC) q2)
        omega
    have ht : removes.toNat * s.units.toNat ≤ taken'.toNat * s.contracts.toNat ∧
        taken'.toNat * s.contracts.toNat < removes.toNat * s.units.toNat + s.units.toNat ∧
        taken'.toNat ≤ had.toNat := by
      by_cases c : removes = held
      · rw [decide_eq_true c] at h2
        obtain rfl := Except.ok.inj h2
        rw [c]
        exact ⟨f1, f2, Nat.le_refl _⟩
      · rw [decide_eq_false c] at h2
        obtain ⟨pos, -, -, q1, q2⟩ := mulDivCeil_exact h2
        refine ⟨q1, by omega, ?_⟩
        have h7 := Nat.mul_le_mul_right s.units.toNat (UInt64.le_iff_toNat_le.mp hr)
        have : taken'.toNat * s.contracts.toNat < (had.toNat + 1) * s.contracts.toNat := by
          rw [Nat.succ_mul]
          omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := ha
    obtain ⟨t1, t2, t3⟩ := ht
    rw [sub_toNat (by omega)] at e3 e4
    have cs : contracts.toNat + removes.toNat = s.contracts.toNat + adds.toNat := by omega
    have us : units.toNat + taken'.toNat = s.units.toNat + added'.toNat := by omega
    have less := still_less hC (by omega) (by omega) cs us a4 t2
    have hAdds : adds = 0 → adds.toNat = 0 := fun e => by rw [e]; rfl
    have hUncut (e : s.contracts = s.units) : contracts = units ∧ taken' = removes ∧ added' = adds := by
      have r : taken'.toNat = removes.toNat := by
        rw [e] at t1 t2
        have := Nat.le_of_mul_le_mul_right t1 hU
        rw [← Nat.succ_mul] at t2
        have := Nat.lt_of_mul_lt_mul_right t2
        omega
      have a := a5 e
      have e := congrArg UInt64.toNat e
      rw [a] at us
      exact ⟨UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp r, a⟩
    by_cases gone : units.toNat = 0
    · -- Nobody is left.
      have c0 : contracts.toNat = 0 := by omega
      have r : had.toNat = s.units.toNat := by omega
      have old : had.toNat * s.contracts.toNat / s.units.toNat = s.contracts.toNat := by
        rw [r]
        exact Nat.mul_div_cancel_left _ hU
      have id_ (x : Nat) : worth 0 0 x = x := rfl
      have none_ : 0 * s.contracts.toNat / s.units.toNat = 0 := by rw [Nat.zero_mul, Nat.zero_div]
      refine ⟨rfl, t3, us, cs, UInt64.le_iff_toNat_le.mpr less, of_decide_eq_true h5,
        fun e => full ((worth_eq hC hU) ▸ e), ?_, fun u hu => ?_, fun w hw => ?_, hUncut⟩
      · simp only [gone, c0, id_, worth_eq hC hU, old]
        omega
      · obtain rfl : u = 0 := by omega
        simp only [gone, c0, id_, worth_eq hC hU, none_]
        omega
      · obtain rfl : w = 0 := by omega
        simp only [gone, c0, id_, worth_eq hC hU, none_]
        omega
    · have pos : 0 < units.toNat := Nat.pos_of_ne_zero gone
      obtain ⟨n1, n2, n3⟩ := numbers hU hC hHad (by omega) cs us pos ⟨a1, a2, a3⟩ ⟨t1, t2, t3⟩
      refine ⟨rfl, t3, us, cs, UInt64.le_iff_toNat_le.mpr less, of_decide_eq_true h5,
        fun e => full ((worth_eq hC hU) ▸ e), ?_, fun u hu => ?_, fun w hw => ?_, hUncut⟩
      · dsimp only
        rw [worth_eq hC hU, worth_eq less pos]
        exact ⟨n1.1, n1.2.1, fun z => n1.2.2 (hAdds z)⟩
      · dsimp only
        rw [worth_eq hC hU, worth_eq less pos]
        exact n2 u hu
      · dsimp only
        rw [worth_eq hC hU, worth_eq less pos]
        exact n3 w hw

/-- 999 others hold 2 units each, worth less than one contract each. Somebody closes 1 contract, and now each of them
    has one. All their units together grow by 1 contract only, from 998 to 999. -/
theorem many_others : let s : Side := ⟨0, 1000, 2001⟩; let s' : Side := ⟨0, 999, 1998⟩
    worth 2001 1000 3 = 1 ∧ (move s 3 1 1 0).eval = .ok (s', 3, 0) ∧
    worth 2001 1000 2 = 0 ∧ worth 1998 999 2 = 1 ∧
    worth 2001 1000 (999 * 2) = 998 ∧ worth 1998 999 (999 * 2) = 999 :=
  ⟨by decide, rfl, by decide, by decide, by decide, by decide⟩

end Percolator.Core.Proofs.TradeSides
