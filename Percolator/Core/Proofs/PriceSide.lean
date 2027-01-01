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

theorem one_nat : Percolator.FACTOR_ONE.toNat = FACTOR_ONE := by decide

/-- What one side of the handler gives, from the whole units `n` that the index moves by and what is left over. -/
private theorem moved_ok (k q c left : UInt64) (n : Nat) (wins : Bool) (small : q.toNat + c.toNat = n)
    (fits : n < 2 ^ 64) (r : UInt64 × UInt64) :
    (∃ v, (q.toNat + c.toNat < 2 ^ 64 ∧ v = q + c) ∧
        ∃ _ : Unit, decide (v ≤ Impl.NewPrice.choose wins (0xFFFFFFFFFFFFFFFF - k) k) = true ∧
          (Impl.NewPrice.choose wins (k + v) (k - v), left) = r) ↔
      (if wins then k.toNat + n < 2 ^ 64 else n ≤ k.toNat) ∧
        r = (UInt64.ofNat (if wins then k.toNat + n else k.toNat - n), left) := by
  have topK := UInt64.toNat_lt k
  have value : (q + c).toNat = n := by
    rw [UInt64.toNat_add, small, Nat.mod_eq_of_lt fits]
  have room : (0xFFFFFFFFFFFFFFFF - k : UInt64).toNat = 2 ^ 64 - 1 - k.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show k.toNat ≤ 2 ^ 64 - 1 by omega))
  have may : (q + c ≤ Impl.NewPrice.choose wins (0xFFFFFFFFFFFFFFFF - k) k) ↔
      (if wins then k.toNat + n < 2 ^ 64 else n ≤ k.toNat) := by
    rw [UInt64.le_iff_toNat_le, value]
    unfold Impl.NewPrice.choose
    cases wins
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, room]
      omega
  have index : (if wins then k.toNat + n < 2 ^ 64 else n ≤ k.toNat) →
      Impl.NewPrice.choose wins (k + (q + c)) (k - (q + c)) =
        UInt64.ofNat (if wins then k.toNat + n else k.toNat - n) := fun h => by
    refine UInt64.toNat_inj.mp ?_
    unfold Impl.NewPrice.choose
    cases wins
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [ofNat_toNat' (by omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [value]; exact h)),
        value]
    · simp only [↓reduceIte] at h ⊢
      rw [ofNat_toNat' h, UInt64.toNat_add, value, Nat.mod_eq_of_lt h]
  constructor
  · rintro ⟨v, ⟨_, rfl⟩, _, below, rfl⟩
    have h := may.mp (of_decide_eq_true below)
    exact ⟨h, by rw [index h]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨by omega, rfl⟩, (), decide_eq_true (may.mpr h), by rw [index h]⟩

/-- One side of the handler is one side of the text: it works when the new index fits its field. A side's factor is at
most one, and what was left over is less than one unit. -/
theorem side_iff (d : Price) (fits : Fits d.step) (wins : Bool) (factor k rem : UInt64) (r : UInt64 × UInt64)
    (cut : factor.toNat ≤ FACTOR_ONE) (under : rem.toNat < FACTOR_ONE)
    (t : Int) (tIs : t = d.exact wins factor k rem) :
    (Impl.NewPrice.side wins (UInt64.ofNat d.step) factor k rem).eval = .ok r ↔
      0 ≤ t / (FACTOR_ONE : Int) ∧ Fits (t / (FACTOR_ONE : Int)).toNat ∧
        r = (UInt64.ofNat (t / (FACTOR_ONE : Int)).toNat, UInt64.ofNat (t % (FACTOR_ONE : Int)).toNat) := by
  have value : (UInt64.ofNat d.step).toNat = d.step := ofNat_toNat' fits
  have stepTop : d.step < 2 ^ 64 := fits
  have unit := one_nat
  have pos : 0 < FACTOR_ONE := by decide
  have wide : FACTOR_ONE < 2 ^ 63 := by decide
  have topK := UInt64.toNat_lt k
  have division := Nat.div_add_mod (factor.toNat * d.step) FACTOR_ONE
  have modLess := Nat.mod_lt (factor.toNat * d.step) pos
  have most : factor.toNat * d.step ≤ FACTOR_ONE * d.step := Nat.mul_le_mul_right _ cut
  have le : factor.toNat * d.step / FACTOR_ONE ≤ d.step := Nat.div_le_of_le_mul most
  generalize whole : factor.toNat * d.step / FACTOR_ONE = q at division le
  generalize rest : factor.toNat * d.step % FACTOR_ONE = m at division modLess
  -- a unit that is left over leaves room for the carry
  have below : 0 < m → q < d.step := fun some => by
    refine Nat.lt_of_le_of_ne le fun same => ?_
    rw [same] at division
    omega
  have small : q < 2 ^ 64 := by omega
  have m_ : (factor * UInt64.ofNat d.step - UInt64.ofNat q * Percolator.FACTOR_ONE).toNat = m := by
    have := parts_nat factor Percolator.FACTOR_ONE (UInt64.ofNat d.step) (by rw [value, unit, whole]; exact small)
      (by rw [unit]; exact pos)
    rwa [value, unit, whole, rest] at this
  have product : (factor.toNat : Int) * d.step = (FACTOR_ONE : Int) * q + m := by
    have := congrArg Int.ofNat division
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at this
    omega
  have number : t = (FACTOR_ONE : Int) * k.toNat + rem.toNat +
      (if wins = true then 1 else -1) * ((FACTOR_ONE : Int) * q + m) := by
    rw [tIs, ← product]
    change ((FACTOR_ONE * k.toNat + rem.toNat : Nat) : Int) +
      (if wins = true then 1 else -1) * ((factor.toNat * d.step : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul]
  have nonzero : Percolator.FACTOR_ONE ≠ 0 := by decide
  have one : ∀ b : Bool, (Impl.NewPrice.choose b 1 0).toNat = b.toNat := fun b => by cases b <;> rfl
  unfold Impl.NewPrice.side
  simp only [Scalar.eval_ok_bind, mulDiv_ok, add_ok, require_ok, Scalar.eval_ok_pure, value, unit, whole]
  have split : ∀ P : UInt64 → Prop, (∃ a, (Percolator.FACTOR_ONE ≠ 0 ∧ q < 2 ^ 64 ∧ a = UInt64.ofNat q) ∧ P a) ↔
      P (UInt64.ofNat q) := fun P =>
    ⟨fun ⟨_, ⟨_, _, is⟩, h⟩ => is ▸ h, fun h => ⟨_, ⟨nonzero, small, rfl⟩, h⟩⟩
  rw [split]
  generalize word : factor * UInt64.ofNat d.step - UInt64.ofNat q * Percolator.FACTOR_ONE = mw at m_
  have remWord : (Percolator.FACTOR_ONE - rem).toNat = FACTOR_ONE - rem.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [unit]; omega)), unit]
  have qWord : (UInt64.ofNat q).toNat = q := ofNat_toNat' small
  cases wins
  · -- the side that pays
    have borrow : decide (rem < mw) = decide (rem.toNat < m) := by
      rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, m_]
    have choice : ∀ a b : UInt64, Impl.NewPrice.choose false a b = b := fun _ _ => rfl
    simp only [choice, Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.one_mul] at number ⊢
    rw [borrow]
    have leftValue : (Impl.NewPrice.choose (decide (rem.toNat < m)) (Percolator.FACTOR_ONE - (mw - rem))
        (rem - mw)).toNat = if rem.toNat < m then FACTOR_ONE - (m - rem.toNat) else rem.toNat - m := by
      unfold Impl.NewPrice.choose
      by_cases b : rem.toNat < m
      · have le' : rem ≤ mw := UInt64.le_iff_toNat_le.mpr (by omega)
        have gap : (mw - rem).toNat = m - rem.toNat := by rw [UInt64.toNat_sub_of_le _ _ le', m_]
        have le'' : mw - rem ≤ Percolator.FACTOR_ONE := UInt64.le_iff_toNat_le.mpr (by rw [gap, unit]; omega)
        rw [ite_eq_left (decide_eq_true b), ite_eq_left b, UInt64.toNat_sub_of_le _ _ le'', gap, unit]
      · have le' : mw ≤ rem := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [ite_eq_right (by rw [decide_eq_true_eq]; exact b), ite_eq_right b, UInt64.toNat_sub_of_le _ _ le', m_]
    have leftLess : (if rem.toNat < m then FACTOR_ONE - (m - rem.toNat) else rem.toNat - m) < FACTOR_ONE := by
      split <;> omega
    have carryRoom : q + (decide (rem.toNat < m)).toNat < 2 ^ 64 := by
      by_cases b : rem.toNat < m
      · have := below (by omega)
        rw [decide_eq_true b, Bool.toNat_true]
        omega
      · rw [decide_eq_false b, Bool.toNat_false]
        exact small
    have result := quotient (t := t) (q := (k.toNat : Int) - (q + (decide (rem.toNat < m)).toNat : Nat)) pos leftLess (by
      rw [number]
      by_cases b : rem.toNat < m
      · rw [ite_eq_left b, decide_eq_true b]
        simp only [Bool.toNat_true, Int.natCast_add, Int.mul_sub, Int.mul_add, Int.natCast_one, Int.mul_one]
        omega
      · rw [ite_eq_right b, decide_eq_false b]
        simp only [Bool.toNat_false, Nat.add_zero, Int.mul_sub]
        omega)
    have ran := moved_ok k (UInt64.ofNat q) (Impl.NewPrice.choose (decide (rem.toNat < m)) 1 0)
      (Impl.NewPrice.choose (decide (rem.toNat < m)) (Percolator.FACTOR_ONE - (mw - rem)) (rem - mw)) _ false
      (by rw [qWord, one]) carryRoom r
    simp only [choice, Bool.false_eq_true, ↓reduceIte] at ran
    rw [ran, result.1, result.2, ← leftValue, Int.toNat_natCast, UInt64.ofNat_toNat]
    unfold Fits
    generalize q + (decide (rem.toNat < m)).toNat = n
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨by omega, by omega, by rw [show ((k.toNat : Int) - n).toNat = k.toNat - n by omega]⟩
    · rintro ⟨low, -, rfl⟩
      exact ⟨by omega, by rw [show ((k.toNat : Int) - n).toNat = k.toNat - n by omega]⟩
  · -- the side that wins
    have borrow : decide (Percolator.FACTOR_ONE - rem ≤ mw) = decide (FACTOR_ONE ≤ rem.toNat + m) := by
      rw [decide_eq_decide, UInt64.le_iff_toNat_le, remWord, m_]
      omega
    have choice : ∀ a b : UInt64, Impl.NewPrice.choose true a b = a := fun _ _ => rfl
    simp only [choice, ↓reduceIte, Int.one_mul] at number ⊢
    rw [borrow]
    have leftValue : (Impl.NewPrice.choose (decide (FACTOR_ONE ≤ rem.toNat + m)) (mw - (Percolator.FACTOR_ONE - rem))
        (mw + rem)).toNat = if FACTOR_ONE ≤ rem.toNat + m then m - (FACTOR_ONE - rem.toNat) else m + rem.toNat := by
      unfold Impl.NewPrice.choose
      by_cases b : FACTOR_ONE ≤ rem.toNat + m
      · have le' : Percolator.FACTOR_ONE - rem ≤ mw := UInt64.le_iff_toNat_le.mpr (by rw [remWord]; omega)
        rw [ite_eq_left (decide_eq_true b), ite_eq_left b, UInt64.toNat_sub_of_le _ _ le', remWord, m_]
      · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact b), ite_eq_right b, UInt64.toNat_add, m_,
          Nat.mod_eq_of_lt (by omega)]
    have leftLess : (if FACTOR_ONE ≤ rem.toNat + m then m - (FACTOR_ONE - rem.toNat) else m + rem.toNat) <
        FACTOR_ONE := by
      split <;> omega
    have carryRoom : q + (decide (FACTOR_ONE ≤ rem.toNat + m)).toNat < 2 ^ 64 := by
      by_cases b : FACTOR_ONE ≤ rem.toNat + m
      · have := below (by omega)
        rw [decide_eq_true b, Bool.toNat_true]
        omega
      · rw [decide_eq_false b, Bool.toNat_false]
        exact small
    have result := quotient (t := t) (q := (k.toNat : Int) + (q + (decide (FACTOR_ONE ≤ rem.toNat + m)).toNat : Nat)) pos
      leftLess (by
      rw [number]
      by_cases b : FACTOR_ONE ≤ rem.toNat + m
      · rw [ite_eq_left b, decide_eq_true b]
        simp only [Bool.toNat_true, Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
        omega
      · rw [ite_eq_right b, decide_eq_false b]
        simp only [Bool.toNat_false, Nat.add_zero, Int.mul_add]
        omega)
    have ran := moved_ok k (UInt64.ofNat q) (Impl.NewPrice.choose (decide (FACTOR_ONE ≤ rem.toNat + m)) 1 0)
      (Impl.NewPrice.choose (decide (FACTOR_ONE ≤ rem.toNat + m)) (mw - (Percolator.FACTOR_ONE - rem)) (mw + rem)) _ true
      (by rw [qWord, one]) carryRoom r
    simp only [choice, ↓reduceIte] at ran
    rw [ran, result.1, result.2, ← leftValue, Int.toNat_natCast, UInt64.ofNat_toNat]
    unfold Fits
    generalize q + (decide (FACTOR_ONE ≤ rem.toNat + m)).toNat = n
    have topQ : ((k.toNat : Int) + n).toNat = k.toNat + n := by omega
    rw [topQ]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨by omega, h, rfl⟩
    · rintro ⟨-, h, rfl⟩
      exact ⟨h, rfl⟩

/-- A step of 0 moves nothing, whoever wins. -/
private theorem still (d : Price) (zero : d.gain = 0) (v w : Bool) (factor k rem : UInt64) :
    d.exact v factor k rem = d.exact w factor k rem := by
  have step : d.step = 0 := by
    unfold Price.step
    rw [zero]
    rfl
  unfold Price.exact
  simp only [step, Nat.mul_zero, Int.natCast_zero, Int.mul_zero]

/-- Both sides of the handler: the indices stay in their fields, and are those of the text. -/
theorem sides (d : Price) (lim : Positions.Limits d.mkt.before) (fits : Fits d.step) (wins : Bool)
    (sign : if wins = true then 0 ≤ d.gain else d.gain ≤ 0) (owed : UInt64) (r : Impl.NewPrice.Moved) :
    let m := d.mkt.before
    (do
      let long ← Impl.NewPrice.side wins (UInt64.ofNat d.step) m.factorLong m.kLong m.remLong
      let short ← Impl.NewPrice.side (!wins) (UInt64.ofNat d.step) m.factorShort m.kShort m.remShort
      Pure.pure (⟨long.1, short.1, long.2, short.2, owed⟩ : Impl.NewPrice.Moved) : Scalar _).eval = .ok r ↔
    (0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat) ∧
      r = ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, UInt64.ofNat d.remLong.toNat,
        UInt64.ofNat d.remShort.toNat, owed⟩ := by
  intro m
  obtain ⟨_, _, _, cutLong, cutShort, underLong, underShort, _⟩ := lim
  have long : d.exact wins m.factorLong m.kLong m.remLong = d.long := by
    unfold Price.long
    cases wins
    · by_cases h : 0 ≤ d.gain
      · exact still d (by simp only [Bool.false_eq_true, ↓reduceIte] at sign; omega) _ _ _ _ _
      · rw [decide_eq_false h]
    · rw [decide_eq_true (show 0 ≤ d.gain by simpa only [↓reduceIte] using sign)]
  have short : d.exact (!wins) m.factorShort m.kShort m.remShort = d.short := by
    unfold Price.short
    cases wins
    · by_cases h : d.gain < 0
      · rw [decide_eq_true h]
        rfl
      · exact still d (by simp only [Bool.false_eq_true, ↓reduceIte] at sign; omega) _ _ _ _ _
    · have h : ¬ d.gain < 0 := by
        simp only [↓reduceIte] at sign
        omega
      rw [decide_eq_false h]
      rfl
  have long' := fun r => side_iff d fits wins m.factorLong m.kLong m.remLong r cutLong underLong _ rfl
  have short' := fun r => side_iff d fits (!wins) m.factorShort m.kShort m.remShort r cutShort underShort _ rfl
  rw [long] at long'
  rw [short] at short'
  simp only [Scalar.eval_ok_bind, long', short', Scalar.eval_ok_pure]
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
