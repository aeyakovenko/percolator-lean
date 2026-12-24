import Percolator.Core.Audit.Cranks

/-! # Op 4: the steps of the calculation, and one side of the market -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Impl.NewPrice

/-! ## The steps of the calculation -/

theorem cond_eval {β : Type} (c : Bool) (a b : Scalar β) :
    (condScalar c a b).eval = if c then a.eval else b.eval := rfl

theorem require_ok (b : Bool) (e : UInt64) (u : Unit) : (Scalar.require b e).eval = .ok u ↔ b = true :=
  Scalar.eval_ok_require

theorem mulDiv_ok (a b d r : UInt64) : (Scalar.mulDiv a b d).eval = .ok r ↔
    d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and, ne_eq, not_false_eq_true]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h ⟨c.1, c.2.1⟩

theorem ceil_ok (a b d r : UInt64) : (mulDivCeil a b d).eval = .ok r ↔
    d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r = UInt64.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and, ne_eq, not_false_eq_true]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h ⟨c.1, c.2.1⟩

theorem times_ok (a b e r : UInt64) : (checkedMul a b e).eval = .ok r ↔
    a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h c.1

theorem add_ok (a b r : UInt64) : (Scalar.add a b).eval = .ok r ↔
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h c.1

theorem sub_ok (a b r : UInt64) : (Scalar.sub a b).eval = .ok r ↔ b.toNat ≤ a.toNat ∧ r = a - b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, UInt64.le_iff_toNat_le.mp h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h (UInt64.le_iff_toNat_le.mpr c.1)

theorem ofNat_toNat' {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- The parts of a step: the whole units of index that each unit gets, and what is left of one. -/
private theorem parts_nat (c u s : UInt64) (small : c.toNat * s.toNat / u.toNat < 2 ^ 64) (pos : 0 < u.toNat) :
    (c * s - UInt64.ofNat (c.toNat * s.toNat / u.toNat) * u).toNat = c.toNat * s.toNat % u.toNat := by
  have split := Nat.div_add_mod (c.toNat * s.toNat) u.toNat
  have less : c.toNat * s.toNat % u.toNat < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ pos) (UInt64.toNat_lt u)
  have : c * s - UInt64.ofNat (c.toNat * s.toNat / u.toNat) * u = UInt64.ofNat (c.toNat * s.toNat % u.toNat) := by
    have whole : c * s = UInt64.ofNat (c.toNat * s.toNat % u.toNat) +
        UInt64.ofNat (c.toNat * s.toNat / u.toNat) * u := by
      refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, ofNat_toNat' less, ofNat_toNat' small,
        Nat.add_mod_mod, Nat.mul_comm (c.toNat * s.toNat / u.toNat), Nat.add_comm, split]
    rw [whole, UInt64.add_sub_cancel]
  rw [this, ofNat_toNat' less]

/-- The number of a side, divided by its units: index and left over. -/
theorem quotient {t : Int} {u : Nat} {q : Int} {r : Nat} (pos : 0 < u) (less : r < u)
    (is : t = (u : Int) * q + r) : t / (u : Int) = q ∧ t % (u : Int) = r :=
  (Int.ediv_emod_unique (by omega)).mpr ⟨by omega, by omega, by omega⟩

/-- One side of the handler is one side of the text: it works when the new index fits its field. -/
theorem side_iff (d : Price) (fits : Fits d.step) (wins : Bool) (oi raw k rem : UInt64) (r : UInt64 × UInt64)
    (t u : Int) (tIs : t = d.exact wins oi raw k rem) (unitsIs : u = (max 1 raw.toNat : Nat)) :
    (Impl.NewPrice.side wins (UInt64.ofNat d.step) oi raw k rem).eval = .ok r ↔
      0 ≤ t / u ∧ Fits (t / u).toNat ∧ r = (UInt64.ofNat (t / u).toNat, UInt64.ofNat (t % u).toNat) := by
  have value : (UInt64.ofNat d.step).toNat = d.step := ofNat_toNat' fits
  have topRaw := UInt64.toNat_lt raw
  have topK := UInt64.toNat_lt k
  have topRem := UInt64.toNat_lt rem
  -- the units, the contracts and what was left over, as words
  have partsIs : (Impl.NewPrice.choose (raw == 0) 1 raw).toNat = max 1 raw.toNat := by
    unfold Impl.NewPrice.choose
    by_cases none : raw = 0
    · subst none
      rfl
    · rw [ite_eq_right (by rw [beq_iff_eq]; exact none)]
      have : raw.toNat ≠ 0 := fun z => none (UInt64.toNat_inj.mp z)
      omega
  generalize parts : Impl.NewPrice.choose (raw == 0) 1 raw = p at partsIs
  have contractsIs : (Impl.NewPrice.choose (raw == 0 || (wins && decide (raw < oi))) p oi).toNat =
      if raw = 0 ∨ (wins = true ∧ raw < oi) then max 1 raw.toNat else oi.toNat := by
    unfold Impl.NewPrice.choose
    by_cases full : raw = 0 ∨ (wins = true ∧ raw < oi)
    · rw [ite_eq_left (by simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using full),
        ite_eq_left full, partsIs]
    · rw [ite_eq_right (by simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using full),
        ite_eq_right full]
  generalize contracts : Impl.NewPrice.choose (raw == 0 || (wins && decide (raw < oi))) p oi = c at contractsIs
  have pos : 0 < p.toNat := by omega
  have leftIs : (Impl.NewPrice.choose (decide (rem < p)) rem (p - 1)).toNat = min rem.toNat (max 1 raw.toNat - 1) := by
    unfold Impl.NewPrice.choose
    by_cases under : rem < p
    · rw [ite_eq_left (decide_eq_true under)]
      have := UInt64.lt_iff_toNat_lt.mp under
      omega
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact under),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (1 : UInt64).toNat ≤ p.toNat from pos))]
      have := mt UInt64.lt_iff_toNat_lt.mpr under
      change p.toNat - 1 = _
      omega
  generalize carried : Impl.NewPrice.choose (decide (rem < p)) rem (p - 1) = o at leftIs
  have under : o.toNat < p.toNat := by omega
  -- the text's number
  have number : t = ((p.toNat : Int) * k.toNat + o.toNat) +
      (if wins = true then 1 else -1) * ((c.toNat : Int) * d.step) := by
    rw [tIs]
    change ((max 1 raw.toNat * k.toNat + min rem.toNat (max 1 raw.toNat - 1) : Nat) : Int) +
      (if wins = true then 1 else -1) *
        (((if raw = 0 ∨ (wins = true ∧ raw < oi) then max 1 raw.toNat else oi.toNat) * d.step : Nat) : Int) = _
    rw [← contractsIs, ← leftIs, ← partsIs]
    simp only [Int.natCast_add, Int.natCast_mul]
  have uIs : u = (p.toNat : Int) := by rw [unitsIs, partsIs]
  have winnerLess : wins = true → c.toNat ≤ p.toNat := fun won => by
    rw [contractsIs, partsIs]
    split
    · exact Nat.le_refl _
    · rename_i h
      have := mt (fun l => Or.inr (a := raw = 0) (And.intro won (UInt64.lt_iff_toNat_lt.mpr l))) h
      omega
  -- unfold the handler
  unfold Impl.NewPrice.side
  simp only [parts, contracts, carried, Scalar.eval_ok_bind, mulDiv_ok, add_ok, require_ok, Scalar.eval_ok_pure,
    decide_eq_true_eq, value]
  have division := Nat.div_add_mod (c.toNat * d.step) p.toNat
  have modLess := Nat.mod_lt (c.toNat * d.step) pos
  generalize whole : c.toNat * d.step / p.toNat = q at division ⊢
  generalize rest : c.toNat * d.step % p.toNat = m at division modLess
  have product : (c.toNat : Int) * d.step = (p.toNat : Int) * q + m := by
    have := congrArg Int.ofNat division
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at this
    omega
  have one : ∀ b : Bool, (Impl.NewPrice.choose b 1 0).toNat = b.toNat := fun b => by cases b <;> rfl
  have mIs : q < 2 ^ 64 → (c * UInt64.ofNat d.step - UInt64.ofNat q * p).toNat = m := fun small => by
    have := parts_nat c p (UInt64.ofNat d.step) (by rw [value, whole]; exact small) pos
    rwa [value, whole, rest] at this
  cases wins
  · -- the side that pays
    simp only [Bool.false_eq_true, ↓reduceIte] at number ⊢
    by_cases small : q < 2 ^ 64
    rotate_left
    · have negative : ¬ 0 ≤ t / u := by
        rw [uIs]
        intro nonneg
        have low : 0 ≤ t := by
          have := (Int.le_ediv_iff_mul_le (show (0 : Int) < p.toNat by omega)).mp nonneg
          omega
        rw [number, product] at low
        have bigQ : (p.toNat : Int) * (k.toNat + 1) ≤ (p.toNat : Int) * q :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_add, Int.mul_one] at bigQ
        omega
      exact ⟨fun ⟨_, h, _⟩ => absurd h.2.1 small, fun h => absurd h.1 negative⟩
    have m_ := mIs small
    generalize word : c * UInt64.ofNat d.step - UInt64.ofNat q * p = mw at m_
    have borrow : decide (o < mw) = decide (o.toNat < m) := by
      rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, m_]
    have leftValue : (Impl.NewPrice.choose (decide (o < mw)) (p - (mw - o)) (o - mw)).toNat =
        if o.toNat < m then p.toNat - (m - o.toNat) else o.toNat - m := by
      rw [borrow]
      unfold Impl.NewPrice.choose
      by_cases b : o.toNat < m
      · have le : o ≤ mw := UInt64.le_iff_toNat_le.mpr (by omega)
        have le' : mw - o ≤ p := UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_sub_of_le _ _ le]
          omega)
        rw [ite_eq_left (decide_eq_true b), ite_eq_left b, UInt64.toNat_sub_of_le _ _ le',
          UInt64.toNat_sub_of_le _ _ le, m_]
      · have le : mw ≤ o := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [ite_eq_right (by rw [decide_eq_true_eq]; exact b), ite_eq_right b, UInt64.toNat_sub_of_le _ _ le, m_]
    have leftLess : (if o.toNat < m then p.toNat - (m - o.toNat) else o.toNat - m) < p.toNat := by
      split <;> omega
    have result := quotient (t := t) (q := (k.toNat : Int) - (q + (decide (o.toNat < m)).toNat : Nat)) pos leftLess (by
      rw [number, product, Int.mul_sub]
      by_cases b : o.toNat < m
      · rw [ite_eq_left b, decide_eq_true b]
        simp only [Bool.toNat_true, Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
        omega
      · rw [ite_eq_right b, decide_eq_false b]
        simp only [Bool.toNat_false, Nat.add_zero]
        omega)
    rw [uIs, result.1, result.2, ← leftValue]
    have small_of : ∀ n : Nat, n ≤ k.toNat → ((k.toNat : Int) - n).toNat < 2 ^ 64 := fun n h => by omega
    have index : ∀ n : Nat, n ≤ k.toNat → n < 2 ^ 64 →
        UInt64.ofNat ((k.toNat : Int) - n).toNat = k - UInt64.ofNat n := fun n h fit => by
      refine UInt64.toNat_inj.mp ?_
      rw [ofNat_toNat' (small_of n h), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [ofNat_toNat' fit]; exact h)), ofNat_toNat' fit]
      omega
    have ofNatLeft : ∀ x : UInt64, UInt64.ofNat (x.toNat : Int).toNat = x := fun x => by
      rw [Int.toNat_natCast, UInt64.ofNat_toNat]
    have carryIs : decide (mw > o) = decide (o.toNat < m) := borrow
    have moved : ∀ v : UInt64, v = UInt64.ofNat q + Impl.NewPrice.choose (decide (o < mw)) 1 0 →
        (UInt64.ofNat q).toNat + (Impl.NewPrice.choose (decide (o < mw)) 1 0).toNat < 2 ^ 64 →
        v.toNat = q + (decide (o.toNat < m)).toNat := fun v is sum => by
      rw [is, UInt64.toNat_add, Nat.mod_eq_of_lt sum, ofNat_toNat' small, one, borrow]
    simp only [Impl.NewPrice.choose, Bool.false_eq_true, ↓reduceIte] at moved ⊢
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, v, ⟨sum, is⟩, u', below, rfl⟩
      simp only [word] at sum is below ⊢
      have vIs := moved v is sum
      have below' := UInt64.le_iff_toNat_le.mp below
      rw [vIs] at below'
      have vWord : v = UInt64.ofNat (q + (decide (o.toNat < m)).toNat) :=
        UInt64.toNat_inj.mp (by rw [vIs, ofNat_toNat' (by omega)])
      refine ⟨by omega, small_of _ below', ?_⟩
      rw [index _ below' (by omega), ← vWord]
      exact congrArg _ (by rw [ofNatLeft])
    · rintro ⟨low, -, rfl⟩
      have below : q + (decide (o.toNat < m)).toNat ≤ k.toNat := by omega
      have sum : (UInt64.ofNat q).toNat + (Impl.NewPrice.choose (decide (o < mw)) 1 0).toNat < 2 ^ 64 := by
        rw [ofNat_toNat' small, one, borrow]
        omega
      simp only [Impl.NewPrice.choose] at sum
      refine ⟨_, ⟨fun z => Nat.lt_irrefl 0 (by rw [z] at pos; exact pos), small, rfl⟩, _,
        ⟨by rw [word]; exact sum, rfl⟩, (), ?_, ?_⟩
      all_goals simp only [word]
      · rw [UInt64.le_iff_toNat_le, moved _ rfl sum]
        exact below
      · have vWord := UInt64.toNat_inj.mp ((moved _ rfl sum).trans (ofNat_toNat' (by omega)).symm)
        rw [index _ below (by omega), ← vWord]
        exact Prod.ext rfl (by rw [ofNatLeft])
  · -- the side that wins
    have less := winnerLess rfl
    simp only [↓reduceIte, Int.one_mul] at number ⊢
    have bound : q + (decide (p.toNat ≤ o.toNat + m)).toNat ≤ d.step := by
      have most : c.toNat * d.step ≤ p.toNat * d.step := Nat.mul_le_mul_right _ less
      have le : q ≤ d.step := by
        rw [← whole]
        exact Nat.div_le_of_le_mul most
      by_cases carry : p.toNat ≤ o.toNat + m
      · rw [decide_eq_true carry, Bool.toNat_true]
        refine Nat.lt_of_le_of_ne le fun same => ?_
        rw [same] at division
        have : m = 0 := by omega
        omega
      · rw [decide_eq_false carry, Bool.toNat_false, Nat.add_zero]
        exact le
    have stepTop : d.step < 2 ^ 64 := fits
    have small : q < 2 ^ 64 := by omega
    have m_ := mIs small
    generalize word : c * UInt64.ofNat d.step - UInt64.ofNat q * p = mw at m_
    have gap : (p - o).toNat = p.toNat - o.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt under))
    have borrow : decide (p - o ≤ mw) = decide (p.toNat ≤ o.toNat + m) := by
      rw [decide_eq_decide, UInt64.le_iff_toNat_le, gap, m_]
      omega
    have leftValue : (Impl.NewPrice.choose (decide (p - o ≤ mw)) (mw - (p - o)) (mw + o)).toNat =
        if p.toNat ≤ o.toNat + m then m - (p.toNat - o.toNat) else m + o.toNat := by
      rw [borrow]
      unfold Impl.NewPrice.choose
      by_cases b : p.toNat ≤ o.toNat + m
      · have le : p - o ≤ mw := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [ite_eq_left (decide_eq_true b), ite_eq_left b, UInt64.toNat_sub_of_le _ _ le, gap, m_]
      · have topP := UInt64.toNat_lt p
        rw [ite_eq_right (by rw [decide_eq_true_eq]; exact b), ite_eq_right b, UInt64.toNat_add, m_,
          Nat.mod_eq_of_lt (by omega)]
    have leftLess : (if p.toNat ≤ o.toNat + m then m - (p.toNat - o.toNat) else m + o.toNat) < p.toNat := by
      split <;> omega
    have result := quotient (t := t) (q := (k.toNat : Int) + (q + (decide (p.toNat ≤ o.toNat + m)).toNat : Nat)) pos
      leftLess (by
      rw [number, product, Int.mul_add]
      by_cases b : p.toNat ≤ o.toNat + m
      · rw [ite_eq_left b, decide_eq_true b]
        simp only [Bool.toNat_true, Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
        omega
      · rw [ite_eq_right b, decide_eq_false b]
        simp only [Bool.toNat_false, Nat.add_zero]
        omega)
    rw [uIs, result.1, result.2, ← leftValue]
    have index : ∀ n : Nat, k.toNat + n < 2 ^ 64 → n < 2 ^ 64 →
        UInt64.ofNat ((k.toNat : Int) + n).toNat = k + UInt64.ofNat n := fun n h fit => by
      refine UInt64.toNat_inj.mp ?_
      rw [show ((k.toNat : Int) + n).toNat = k.toNat + n by omega, ofNat_toNat' h, UInt64.toNat_add, ofNat_toNat' fit,
        Nat.mod_eq_of_lt h]
    have ofNatLeft : ∀ x : UInt64, UInt64.ofNat (x.toNat : Int).toNat = x := fun x => by
      rw [Int.toNat_natCast, UInt64.ofNat_toNat]
    have room : (0xFFFFFFFFFFFFFFFF - k : UInt64).toNat = 2 ^ 64 - 1 - k.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show k.toNat ≤ 2 ^ 64 - 1 by omega))
    have sum : (UInt64.ofNat q).toNat + (Impl.NewPrice.choose (decide (p - o ≤ mw)) 1 0).toNat < 2 ^ 64 := by
      rw [ofNat_toNat' small, one, borrow]
      omega
    have moved : (UInt64.ofNat q + Impl.NewPrice.choose (decide (p - o ≤ mw)) 1 0).toNat =
        q + (decide (p.toNat ≤ o.toNat + m)).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt sum, ofNat_toNat' small, one, borrow]
    have vWord : UInt64.ofNat q + Impl.NewPrice.choose (decide (p - o ≤ mw)) 1 0 =
        UInt64.ofNat (q + (decide (p.toNat ≤ o.toNat + m)).toNat) :=
      UInt64.toNat_inj.mp (by rw [moved, ofNat_toNat' (by omega)])
    have topQ : ((k.toNat : Int) + (q + (decide (p.toNat ≤ o.toNat + m)).toNat : Nat)).toNat =
        k.toNat + (q + (decide (p.toNat ≤ o.toNat + m)).toNat) := by omega
    unfold Fits
    simp only [Impl.NewPrice.choose, ↓reduceIte] at moved vWord sum ⊢
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, v, ⟨_, is⟩, u', below, rfl⟩
      simp only [word] at is below ⊢
      subst is
      have below' := UInt64.le_iff_toNat_le.mp below
      rw [moved, room] at below'
      have fit : k.toNat + (q + (decide (p.toNat ≤ o.toNat + m)).toNat) < 2 ^ 64 := by omega
      refine ⟨by omega, by rw [topQ]; exact fit, ?_⟩
      rw [index _ fit (by omega), ← vWord]
      exact Prod.ext rfl (by rw [ofNatLeft])
    · rintro ⟨-, high, rfl⟩
      rw [topQ] at high
      refine ⟨_, ⟨fun z => Nat.lt_irrefl 0 (by rw [z] at pos; exact pos), small, rfl⟩, _,
        ⟨by rw [word]; exact sum, rfl⟩, (), ?_, ?_⟩
      all_goals simp only [word]
      · rw [UInt64.le_iff_toNat_le, moved, room]
        omega
      · rw [index _ high (by omega), ← vWord]
        exact Prod.ext rfl (by rw [ofNatLeft])

/-- A step of 0 moves nothing, whoever wins. -/
private theorem still (d : Price) (zero : d.gain = 0) (v w : Bool) (oi raw k rem : UInt64) :
    d.exact v oi raw k rem = d.exact w oi raw k rem := by
  have step : d.step = 0 := by
    unfold Price.step
    rw [zero]
    rfl
  unfold Price.exact
  simp only [step, Nat.mul_zero, Int.natCast_zero, Int.mul_zero]

/-- Both sides of the handler: the indices stay in their fields, and are those of the text. -/
theorem sides (d : Price) (fits : Fits d.step) (wins : Bool) (sign : if wins = true then 0 ≤ d.gain else d.gain ≤ 0)
    (owed : UInt64) (r : Impl.NewPrice.Moved) :
    let m := d.mkt.before
    (do
      let long ← Impl.NewPrice.side wins (UInt64.ofNat d.step) m.oiLong m.rawBasisLong m.kLong m.remLong
      let short ← Impl.NewPrice.side (!wins) (UInt64.ofNat d.step) m.oiShort m.rawBasisShort m.kShort m.remShort
      Pure.pure (⟨long.1, short.1, long.2, short.2, owed⟩ : Impl.NewPrice.Moved) : Scalar _).eval = .ok r ↔
    (0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat) ∧
      r = ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, UInt64.ofNat d.remLong.toNat,
        UInt64.ofNat d.remShort.toNat, owed⟩ := by
  intro m
  have long : d.exact wins m.oiLong m.rawBasisLong m.kLong m.remLong = d.long := by
    unfold Price.long
    cases wins
    · by_cases h : 0 ≤ d.gain
      · exact still d (by simp only [Bool.false_eq_true, ↓reduceIte] at sign; omega) _ _ _ _ _ _
      · rw [decide_eq_false h]
    · rw [decide_eq_true (show 0 ≤ d.gain by simpa only [↓reduceIte] using sign)]
  have short : d.exact (!wins) m.oiShort m.rawBasisShort m.kShort m.remShort = d.short := by
    unfold Price.short
    cases wins
    · by_cases h : d.gain < 0
      · rw [decide_eq_true h]
        rfl
      · exact still d (by simp only [Bool.false_eq_true, ↓reduceIte] at sign; omega) _ _ _ _ _ _
    · have h : ¬ d.gain < 0 := by
        simp only [↓reduceIte] at sign
        omega
      rw [decide_eq_false h]
      rfl
  simp only [Scalar.eval_ok_bind, side_iff d fits _ _ _ _ _ _ _ _ rfl rfl, long, short, Scalar.eval_ok_pure]
  change (∃ a, (0 ≤ d.kLong ∧ Fits d.kLong.toNat ∧
      a = (UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.remLong.toNat)) ∧ ∃ b, (0 ≤ d.kShort ∧ Fits d.kShort.toNat ∧
      b = (UInt64.ofNat d.kShort.toNat, UInt64.ofNat d.remShort.toNat)) ∧
      (⟨a.1, b.1, a.2, b.2, owed⟩ : Impl.NewPrice.Moved) = r) ↔ _
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, _, ⟨c, e, rfl⟩, rfl⟩
    exact ⟨⟨a, c, b, e⟩, rfl⟩
  · rintro ⟨⟨a, c, b, e⟩, rfl⟩
    exact ⟨_, ⟨a, b, rfl⟩, _, ⟨c, e, rfl⟩, rfl⟩

end Percolator.Core.Audit.Cranks
