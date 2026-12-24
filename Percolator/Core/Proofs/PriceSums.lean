import Percolator.Core.Proofs.Price

/-! # Op 4 over several calls: down and up again, and two updates against one -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.PriceArith Percolator.Core.Proofs.FundingArith

/-- One side there and back: the second step takes off what the first one put on, from the same number. -/
private theorem side_back (d e : Price) (w w' : Bool) (oi raw k rem : UInt64) (within : oi ≤ raw)
    (opposite : (if w then 1 else -1) * (d.step : Int) + (if w' then 1 else -1) * (e.step : Int) = 0)
    (same : e.step = d.step) :
    let t := d.exact w oi raw k rem
    let u : Int := (max 1 raw.toNat : Nat)
    0 ≤ t / u → Fits (t / u).toNat →
    let again := e.exact w' oi raw (UInt64.ofNat (t / u).toNat) (UInt64.ofNat (t % u).toNat)
    again / u = k.toNat ∧ again % u = (min rem.toNat (max 1 raw.toNat - 1) : Nat) := by
  intro t u nonneg fits again
  have le := UInt64.le_iff_toNat_le.mp within
  have top := UInt64.toNat_lt raw
  have pos : 0 < max 1 raw.toNat := by omega
  have uPos : (0 : Int) < u := Int.ofNat_lt.mpr pos
  have low : 0 ≤ t % u := Int.emod_nonneg _ (by omega)
  have high : t % u < u := Int.emod_lt_of_pos _ uPos
  have uIs : u = ((max 1 raw.toNat : Nat) : Int) := rfl
  -- the contracts do not depend on who wins, since a side never has more contracts than units
  have contracts : ∀ b : Bool, (if raw = 0 ∨ (b = true ∧ raw < oi) then max 1 raw.toNat else oi.toNat) =
      if raw = 0 then max 1 raw.toNat else oi.toNat := fun b => by
    have never : ¬ raw < oi := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    simp only [never, and_false, or_false]
  generalize cIs : (if raw = 0 then max 1 raw.toNat else oi.toNat) = c at contracts
  have first : t = ((max 1 raw.toNat * k.toNat + min rem.toNat (max 1 raw.toNat - 1) : Nat) : Int) +
      (if w then 1 else -1) * ((c * d.step : Nat) : Int) := by
    change ((_ : Nat) : Int) + (if w = true then 1 else -1) *
      (((if raw = 0 ∨ (w = true ∧ raw < oi) then max 1 raw.toNat else oi.toNat) * d.step : Nat) : Int) = _
    rw [contracts w]
  have rest : (t % u).toNat < 2 ^ 64 := by omega
  have second : again = u * (t / u) + t % u + (if w' then 1 else -1) * ((c * e.step : Nat) : Int) := by
    change ((max 1 raw.toNat * (UInt64.ofNat (t / u).toNat).toNat +
      min (UInt64.ofNat (t % u).toNat).toNat (max 1 raw.toNat - 1) : Nat) : Int) + (if w' = true then 1 else -1) *
      (((if raw = 0 ∨ (w' = true ∧ raw < oi) then max 1 raw.toNat else oi.toNat) * e.step : Nat) : Int) = _
    have small : min (t % u).toNat (max 1 raw.toNat - 1) = (t % u).toNat := by omega
    rw [contracts w', UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' rest, small, Int.natCast_add,
      Int.natCast_mul, Int.toNat_of_nonneg nonneg, Int.toNat_of_nonneg low, ← uIs]
  have whole := Int.mul_ediv_add_emod t u
  have cancel : (if w then 1 else -1) * ((c * d.step : Nat) : Int) +
      (if w' then 1 else -1) * ((c * e.step : Nat) : Int) = 0 := by
    rw [same] at opposite ⊢
    rw [Int.natCast_mul, Int.mul_left_comm, Int.mul_left_comm (if w' then (1 : Int) else -1), ← Int.mul_add, opposite,
      Int.mul_zero]
  have back : again = u * k.toNat + (min rem.toNat (max 1 raw.toNat - 1) : Nat) := by
    rw [second, whole, first]
    rw [Int.natCast_add, Int.natCast_mul, ← uIs]
    omega
  refine quotient pos (by omega) ?_
  rw [back]

theorem price_down_up : Price.DownAndUpCancel := by
  intro d e lim lim' ok ok' opposite m n a long short ⟨oiL, oiS, rawL, rawS, kL, kS, remL, remS⟩
  have allowed := (price_works d lim).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  have now := (price_effect d lim ok).1
  have now' := (price_effect e lim' ok').1
  have same : e.step = d.step := by
    unfold Price.step
    rw [opposite, Int.natAbs_neg]
  have values : n.oiLong = m.oiLong ∧ n.oiShort = m.oiShort ∧ n.rawBasisLong = m.rawBasisLong ∧
      n.rawBasisShort = m.rawBasisShort ∧ n.kLong = UInt64.ofNat d.kLong.toNat ∧
      n.kShort = UInt64.ofNat d.kShort.toNat ∧ n.remLong = UInt64.ofNat d.remLong.toNat ∧
      n.remShort = UInt64.ofNat d.remShort.toNat := by
    simp only [n, m, now, and_self]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := values
  -- the two signs take each other out
  have signs : ∀ (p q : Prop) [Decidable p] [Decidable q], (d.gain ≠ 0 → (p ↔ ¬ q)) →
      (if decide p then 1 else -1) * (d.step : Int) + (if decide q then 1 else -1) * (e.step : Int) = 0 := by
    intro p q _ _ flips
    rw [same]
    by_cases zero : d.gain = 0
    · have : d.step = 0 := by
        unfold Price.step
        rw [zero]
        rfl
      rw [this]
      simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    · have flip := flips zero
      by_cases yes : q
      · rw [decide_eq_true yes, decide_eq_false (show ¬ p from fun h => flip.mp h yes)]
        simp only [↓reduceIte, Bool.false_eq_true]
        omega
      · rw [decide_eq_false yes, decide_eq_true (flip.mpr yes)]
        simp only [↓reduceIte, Bool.false_eq_true]
        omega
  have longs := side_back d e _ (decide (0 ≤ e.gain)) m.oiLong m.rawBasisLong m.kLong m.remLong long
    (signs (0 ≤ d.gain) (0 ≤ e.gain) (by omega)) same nonneg fitsL
  have shorts := side_back d e _ (decide (e.gain < 0)) m.oiShort m.rawBasisShort m.kShort m.remShort short
    (signs (d.gain < 0) (e.gain < 0) (by omega)) same nonnegS fitsS
  have eLong : e.long = e.exact (decide (0 ≤ e.gain)) m.oiLong m.rawBasisLong (UInt64.ofNat d.kLong.toNat)
      (UInt64.ofNat d.remLong.toNat) := by
    unfold Price.long
    change e.exact _ a.oiLong a.rawBasisLong a.kLong a.remLong = _
    rw [oiL, rawL, kL, remL, v1, v3, v5, v7]
  have eShort : e.short = e.exact (decide (e.gain < 0)) m.oiShort m.rawBasisShort (UInt64.ofNat d.kShort.toNat)
      (UInt64.ofNat d.remShort.toNat) := by
    unfold Price.short
    change e.exact _ a.oiShort a.rawBasisShort a.kShort a.remShort = _
    rw [oiS, rawS, kS, remS, v2, v4, v6, v8]
  have eRawL : e.mkt.before.rawBasisLong = m.rawBasisLong := rawL.trans v3
  have eRawS : e.mkt.before.rawBasisShort = m.rawBasisShort := rawS.trans v4
  dsimp only at longs shorts
  have kLongAfter : e.kLong = m.kLong.toNat := by
    unfold Price.kLong
    rw [eRawL, eLong]
    exact longs.1
  have kShortAfter : e.kShort = m.kShort.toNat := by
    unfold Price.kShort
    rw [eRawS, eShort]
    exact shorts.1
  have remLongAfter : e.remLong = (min m.remLong.toNat (max 1 m.rawBasisLong.toNat - 1) : Nat) := by
    unfold Price.remLong
    rw [eRawL, eLong]
    exact longs.2
  have remShortAfter : e.remShort = (min m.remShort.toNat (max 1 m.rawBasisShort.toNat - 1) : Nat) := by
    unfold Price.remShort
    rw [eRawS, eShort]
    exact shorts.2
  have topL := UInt64.toNat_lt m.remLong
  have topS := UInt64.toNat_lt m.remShort
  rw [now']
  refine ⟨?_, ?_, ?_, ?_⟩
  · change UInt64.ofNat e.kLong.toNat = _
    rw [kLongAfter, Int.toNat_natCast, UInt64.ofNat_toNat]
  · change UInt64.ofNat e.kShort.toNat = _
    rw [kShortAfter, Int.toNat_natCast, UInt64.ofNat_toNat]
  · change (UInt64.ofNat e.remLong.toNat).toNat = _
    rw [remLongAfter, Int.toNat_natCast, ofNat_toNat' (by omega)]
  · change (UInt64.ofNat e.remShort.toNat).toNat = _
    rw [remShortAfter, Int.toNat_natCast, ofNat_toNat' (by omega)]

/-! ## Two updates against one -/

theorem price_add_up : Price.UpdatesAddUp := by
  intro d e f lim ok ok' _ held before price after slot _ wait old whole
  have allowed := (price_works d lim).mp ok
  obtain ⟨-, -, -, -, -, -, -, -, later, -⟩ := allowed
  have lim' : Limits e.mkt.before := after ▸ limits_after d lim ok
  have allowed' := (price_works e lim').mp ok'
  obtain ⟨-, -, -, -, -, -, -, -, later', -⟩ := allowed'
  have now := (price_effect d lim ok).1
  rw [← after] at now
  have left := left_le d
  have stored := stored_owed d.left (Nat.le_trans left (cap_le_word lim))
  have eOwed : Funding.owed e.mkt.before = d.left := by
    rw [now]
    exact stored
  have eLast : e.mkt.before.lastOracleSlot = d.c.slot := by rw [now]
  have eEmpty : ¬ e.empty := by
    unfold Price.empty at held ⊢
    rw [now]
    exact held
  have fEmpty : ¬ f.empty := by
    unfold Price.empty at held ⊢
    rw [before]
    exact held
  have start : d.mkt.before.lastOracleSlot.toNat ≤ d.c.slot.toNat := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp later)
  have next : d.c.slot.toNat ≤ f.c.slot.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp later'
    rw [eLast, slot] at this
    exact Nat.le_of_lt this
  -- what the premium adds after the first update
  have premium : Funding.premium e.mkt.before = Funding.premium d.mkt.before := by
    rw [now]
    rfl
  have more : added e.mkt.before e.c.slot.toNat =
      added { d.mkt.before with lastOracleSlot := d.c.slot } f.c.slot.toNat := by
    rw [now, slot]
    rfl
  have split := added_split d.mkt.before d.c.slot f.c.slot start next wait
  have within_ : ((Funding.premium d.mkt.before).sign *
      (added { d.mkt.before with lastOracleSlot := d.c.slot } f.c.slot.toNat : Int)).natAbs ≤
      Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) :=
    added_within { d.mkt.before with lastOracleSlot := d.c.slot } f.c.slot.toNat (within lim).1.1
  generalize s : (Funding.premium d.mkt.before).sign *
    (added { d.mkt.before with lastOracleSlot := d.c.slot } f.c.slot.toNat : Int) = added_ at within_
  have took : d.left = d.owed - d.owed.sign * d.charged := by
    have both := took_left d.owed d.charged _ (charged_le d) old
    unfold Price.left
    rw [ite_eq_right held]
    omega
  have eNow : e.owed = d.owed - d.owed.sign * d.charged + added_ := by
    unfold Price.owed
    rw [owedAt_added, eOwed, premium, more, s, took]
    rfl
  have fNow : f.owed = d.owed + added_ := by
    unfold Price.owed
    rw [before, owedAt_added, owedAt_added, split, Int.natCast_add, Int.mul_add, s, Int.add_assoc]
  have top : Funding.top e.mkt.before = Funding.top d.mkt.before := by
    rw [now]
    rfl
  have second := charged_le e
  rw [eNow] at second
  rw [fNow] at whole
  have sum := two_updates d.owed added_ d.charged e.charged _ (charged_le d) old whole within_ second
  have one := took_left f.owed f.charged _ (charged_le f) (show f.owed.natAbs ≤
    Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) by rw [fNow]; exact whole)
  unfold Price.took
  unfold Price.left
  rw [ite_eq_right held, ite_eq_right eEmpty, ite_eq_right fEmpty, ite_eq_right eEmpty, ite_eq_right fEmpty, eNow, top,
    before, one, fNow]
  exact sum

end Percolator.Core.Audit.Cranks
