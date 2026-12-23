import Percolator.Matchers.Audit.LimitBook
import Percolator.LimitBook.FillView

/-!
# `answer` does what the promise says (`percolator-lean#277`)

`fill` against the promise's `Eligible` and `filled`, and the answers of one request against `Answers`.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator
open Percolator.LimitBook.Audit

theorem le_nat (a b : UInt64) : (a ≤ b) = (a.toNat ≤ b.toNat) := propext UInt64.le_iff_toNat_le
theorem lt_nat (a b : UInt64) : (a < b) = (a.toNat < b.toNat) := propext UInt64.lt_iff_toNat_lt

theorem mulDivE_ok {a b v : UInt64} (h : mulDivE a b 10000 = .ok v) : v.toNat = bps a b := by
  unfold mulDivE at h
  split at h
  · next fits =>
    injection h with h
    rw [← h, UInt64.toNat_ofNat_of_lt' (by exact fits.2)]
    rfl
  · cases h

theorem stepE_ok {a b v : UInt64} (h : stepE a b = .ok v) : v.toNat = (a.toNat * b.toNat + 9999) / 10000 := by
  unfold stepE at h
  split at h
  · next fits =>
    injection h with h
    rw [← h, UInt64.toNat_ofNat_of_lt' (by exact fits)]
  · cases h

/-- The same market price, for every price that an order may trade at. -/
theorem marketPrice_eq (buys : Bool) (mark limit slip : UInt64) (p : Nat) (positive : 0 < p)
    (bounded : p ≤ MAX_PRICE.toNat) :
    marketPrice buys mark limit slip.toNat = p ↔ (marketPriceOf buys mark limit slip).toNat = p := by
  have top : MAX_PRICE.toNat < 2 ^ 63 := by decide
  have m := mark.toNat_lt
  have l := limit.toNat_lt
  have s := slip.toNat_lt
  have max : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have zero : (limit = 0) = (limit.toNat = 0) := propext UInt64.toNat_inj.symm
  have sum : (mark + slip).toNat = (mark.toNat + slip.toNat) % 2 ^ 64 := UInt64.toNat_add ..
  unfold marketPrice marketPriceOf
  cases buys
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, zero, le_nat, lt_nat]
    by_cases below : slip.toNat < mark.toNat
    · have sub : (mark - slip).toNat = mark.toNat - slip.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      simp only [below, ↓reduceIte, sub]
      repeat' split
      all_goals simp only [sub, UInt64.toNat_zero] at *
      all_goals omega
    · simp only [below, ↓reduceIte]
      repeat' split
      all_goals simp only [UInt64.toNat_zero, UInt64.toNat_one] at *
      all_goals omega
  · simp only [↓reduceIte, beq_iff_eq, zero, le_nat, lt_nat, sum]
    by_cases wraps : (mark.toNat + slip.toNat) % 2 ^ 64 < mark.toNat
    · simp only [wraps, ↓reduceIte, max]
      repeat' split
      all_goals simp only [max, UInt64.toNat_zero] at *
      all_goals omega
    · have exact_ : (mark.toNat + slip.toNat) % 2 ^ 64 = mark.toNat + slip.toNat := by omega
      simp only [exact_]
      repeat' split
      all_goals simp only [sum, exact_, UInt64.toNat_zero] at *
      all_goals omega

/-- A price that `priceE` gives is the one price of the promise; 0 and a price out of range mean none. -/
theorem price_iff {now : UInt64} {r : Order} {o : Offer} {v : UInt64} (h : priceE now r o = .ok v) (p : Nat)
    (positive : 0 < p) (bounded : p ≤ MAX_PRICE.toNat) : Audit.Price now r o p ↔ v.toNat = p := by
  have zero : ∀ x : UInt64, (x = 0) = (x.toNat = 0) := fun x => propext UInt64.toNat_inj.symm
  have none_ : (0 : UInt64).toNat ≠ p := by rw [UInt64.toNat_zero]; omega
  unfold Audit.Price
  unfold priceE at h
  dsimp only at h ⊢
  by_cases limit : r.kind = LIMIT
  · simp only [limit, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h ⊢
    by_cases unset : r.limit = 0
    · simp only [unset, beq_self_eq_true, ↓reduceIte] at h
      subst h
      exact iff_of_false (fun c => c.1 unset) none_
    have unset' : (r.limit == 0) = false := beq_eq_false_iff_ne.mpr unset
    simp only [unset', Bool.false_eq_true, ↓reduceIte] at h
    have value : (if r.flags &&& BETTER_PRICE ≠ 0 then
        (if r.buys ≠ 0 then min o.mark r.limit else max o.mark r.limit).toNat else r.limit.toNat) = v.toNat := by
      rw [← h]
      by_cases better : r.flags &&& BETTER_PRICE = 0
      · simp [better]
      have better' : (r.flags &&& BETTER_PRICE != 0) = true := bne_iff_ne.mpr better
      simp only [better, ne_eq, not_false_eq_true, ↓reduceIte, better']
      by_cases buys : r.buys = 0
      · simp only [buys, not_true_eq_false, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
        rfl
      have buys' : (r.buys != 0) = true := bne_iff_ne.mpr buys
      simp only [buys, not_false_eq_true, ↓reduceIte, buys']
      rfl
    rw [value]
    exact ⟨fun c => c.2.symm, fun c => ⟨unset, c.symm⟩⟩
  have limit' : (r.kind == LIMIT) = false := beq_eq_false_iff_ne.mpr limit
  simp only [limit, limit', Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases stop : r.kind = STOP ∨ r.kind = TAKE
  · have stop' : (r.kind == STOP || r.kind == TAKE) = true := by
      rcases stop with s | s
      all_goals simp [s]
    simp only [stop, stop', ↓reduceIte] at h ⊢
    have trigger : Triggered r o.mark ↔ ((r.flags &&& FIRED) != 0 ||
        decide (if ((r.kind == STOP) != (r.buys != 0)) = true then o.mark ≤ r.trigger
          else r.trigger ≤ o.mark)) = true := by
      unfold Triggered
      rw [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
      refine or_congr Iff.rfl ?_
      rcases stop with s | s
      · rw [ite_eq_left s, s]
        by_cases buys : r.buys = 0
        all_goals simp [buys, STOP]
      · have other : r.kind ≠ STOP := by rw [s]; decide
        rw [ite_eq_right other, ite_eq_left s, beq_eq_false_iff_ne.mpr other]
        by_cases buys : r.buys = 0
        all_goals simp [buys]
    rw [trigger]
    cases met' : ((r.flags &&& FIRED) != 0 ||
        decide (if ((r.kind == STOP) != (r.buys != 0)) = true then o.mark ≤ r.trigger else r.trigger ≤ o.mark))
    · simp only [met', Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact iff_of_false (fun c => Bool.false_ne_true c.1) none_
    · simp only [met', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases w : mulDivE o.mark o.band 10000 with
      | error e => rw [w] at h; cases h
      | ok widest =>
      cases a : mulDivE o.mark r.param 10000 with
      | error e => rw [w, a] at h; cases h
      | ok asked =>
      rw [w, a] at h
      injection h with h
      have slip : (if asked ≤ widest then asked else widest).toNat = min (bps o.mark r.param) (bps o.mark o.band) := by
        rw [← mulDivE_ok w, ← mulDivE_ok a]
        split
        · next c => exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp c)).symm
        · next c => exact (Nat.min_eq_right (Nat.le_of_lt (Nat.not_le.mp (c ∘ UInt64.le_iff_toNat_le.mpr)))).symm
      rw [← slip, ← h]
      constructor
      · intro c
        exact (marketPrice_eq _ _ _ _ p positive bounded).mp c.2.symm
      · intro c
        exact ⟨rfl, ((marketPrice_eq _ _ _ _ p positive bounded).mpr c).symm⟩
  have stop' : (r.kind == STOP || r.kind == TAKE) = false := by
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    exact not_or.mp stop
  simp only [stop, stop', Bool.false_eq_true, ↓reduceIte] at h ⊢
  have market : ∀ buys : Bool, (p = marketPrice buys o.mark r.limit 0 ↔
      (marketPriceOf buys o.mark r.limit 0).toNat = p) := fun buys =>
    eq_comm.trans (marketPrice_eq buys o.mark r.limit 0 p positive bounded)
  by_cases trail : r.kind = TRAILING
  · simp only [trail, beq_self_eq_true, ↓reduceIte] at h ⊢
    by_cases unset : r.trigger = 0 ∨ r.param = 0
    · have unset' : (r.trigger == 0 || r.param == 0) = true := by
        rcases unset with u | u
        all_goals simp [u]
      simp only [unset', ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine iff_of_false (fun c => ?_) none_
      rcases unset with u | u
      · exact c.1 u
      · exact c.2.1 u
    · have unset' : (r.trigger == 0 || r.param == 0) = false := by
        rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        exact not_or.mp unset
      simp only [unset', Bool.false_eq_true, ↓reduceIte] at h
      cases st : stepE r.trigger r.param with
      | error e => rw [st] at h; cases h
      | ok step =>
      rw [st] at h
      injection h with h
      have size := stepE_ok st
      have trigger : Triggered r o.mark ↔ ((r.flags &&& FIRED) != 0 ||
          (if (r.buys != 0) = true then decide (r.trigger ≤ o.mark) && decide (step ≤ o.mark - r.trigger)
            else decide (step < r.trigger) && decide (o.mark ≤ r.trigger - step))) = true := by
        unfold Triggered
        have no1 : r.kind ≠ STOP := by rw [trail]; decide
        have no2 : r.kind ≠ TAKE := by rw [trail]; decide
        rw [Bool.or_eq_true, bne_iff_ne, ite_eq_right no1, ite_eq_right no2]
        refine or_congr Iff.rfl ?_
        dsimp only
        rw [← size]
        by_cases buys : r.buys = 0
        · simp only [buys, ne_eq, not_true_eq_false, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          all_goals
            intro c
            have sub : (r.trigger - step).toNat = r.trigger.toNat - step.toNat :=
              UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
                have := c.1
                try rw [lt_nat] at this
                omega))
            simp only [le_nat, lt_nat, sub] at c ⊢
            omega
        · have buys' : (r.buys != 0) = true := bne_iff_ne.mpr buys
          simp only [buys, ne_eq, not_false_eq_true, ↓reduceIte, buys', Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · intro c
            have above : r.trigger.toNat ≤ o.mark.toNat := by omega
            have sub : (o.mark - r.trigger).toNat = o.mark.toNat - r.trigger.toNat :=
              UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr above)
            simp only [le_nat, sub]
            omega
          · intro c
            have above : r.trigger.toNat ≤ o.mark.toNat := UInt64.le_iff_toNat_le.mp c.1
            have sub : (o.mark - r.trigger).toNat = o.mark.toNat - r.trigger.toNat :=
              UInt64.toNat_sub_of_le _ _ c.1
            simp only [le_nat, sub] at c
            omega
      have has : r.trigger ≠ 0 ∧ r.param ≠ 0 := not_or.mp unset
      rw [trigger, ← h]
      cases met : ((r.flags &&& FIRED) != 0 ||
          (if (r.buys != 0) = true then decide (r.trigger ≤ o.mark) && decide (step ≤ o.mark - r.trigger)
            else decide (step < r.trigger) && decide (o.mark ≤ r.trigger - step)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact iff_of_false (fun c => c.2.2.1) none_
      · simp only [↓reduceIte, market]
        exact ⟨fun c => c.2.2.2, fun c => ⟨has.1, has.2, trivial, c⟩⟩
  have trail' : (r.kind == TRAILING) = false := beq_eq_false_iff_ne.mpr trail
  simp only [trail, trail', Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases twap : r.kind = TWAP
  · simp only [twap, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, true_and] at h ⊢
    by_cases unset : r.trigger = 0
    · simp only [unset, beq_self_eq_true, ↓reduceIte] at h
      subst h
      exact iff_of_false (fun c => c.1 unset) none_
    have unset' : (r.trigger == 0) = false := beq_eq_false_iff_ne.mpr unset
    simp only [unset', Bool.false_eq_true, ↓reduceIte] at h
    have due : (r.lastFill = 0 ∨ r.lastFill.toNat + r.param.toNat ≤ now.toNat) ↔
        (r.lastFill == 0 || decide (r.lastFill ≤ now) && decide (r.param ≤ now - r.lastFill)) = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]
      refine or_congr Iff.rfl ?_
      constructor
      · intro c
        have le : r.lastFill ≤ now := UInt64.le_iff_toNat_le.mpr (by omega)
        have sub : (now - r.lastFill).toNat = now.toNat - r.lastFill.toNat := UInt64.toNat_sub_of_le _ _ le
        exact ⟨le, UInt64.le_iff_toNat_le.mpr (by omega)⟩
      · intro c
        have sub : (now - r.lastFill).toNat = now.toNat - r.lastFill.toNat := UInt64.toNat_sub_of_le _ _ c.1
        have := UInt64.le_iff_toNat_le.mp c.1
        have := UInt64.le_iff_toNat_le.mp c.2
        omega
    rw [due, ← h]
    split
    · next met =>
      rw [market]
      exact ⟨fun c => c.2.2, fun c => ⟨unset, met, c⟩⟩
    · next met => exact iff_of_false (fun c => met c.2.1) none_
  have twap' : (r.kind == TWAP) = false := beq_eq_false_iff_ne.mpr twap
  simp only [twap', Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
  subst h
  exact iff_of_false (fun c => twap c.1) none_

end Percolator.LimitBook
