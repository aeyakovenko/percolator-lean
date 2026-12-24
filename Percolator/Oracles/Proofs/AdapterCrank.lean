import Percolator.Oracles.Audit.AdapterCrank
import Percolator.Oracles.Proofs.AdapterRecord

/-!
# Percolator.Oracles.Proofs.AdapterCrank

The price that a crank decides (`Facts`), and two things that follow from the page: before the first publication of a
feed there is no price, and a first mark is exactly the price.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrank

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Oracle
open Percolator.Oracles.Audit.AdapterRecord Percolator.Oracles.Audit.AdapterCrank
open Percolator.Oracles.Proofs.AdapterRecord (bps maxp)

theorem mulDiv_ok {a b d r : UInt64} (h : (Scalar.mulDiv a b d).eval = .ok r) :
    r.toNat = a.toNat * b.toNat / d.toNat := by
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
      Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
    else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · rename_i hc
    cases h
    exact UInt64.toNat_ofNat_of_lt' hc.2
  · cases h

theorem pos : POS_SCALE.toNat = 1000000 := by decide

/-- The program's test of an age is what the page says. -/
theorem young (x : Facts) (pyth : Bool) (time : UInt64) :
    freshAt pyth x.now time x.limits.maxAge = true ↔ x.Young pyth time := by
  have past : ∀ a b m : UInt64, (decide (a ≥ b) && decide (a - b ≤ m)) = true ↔
      b.toNat ≤ a.toNat ∧ a.toNat - b.toNat ≤ m.toNat := by
    intro a b m
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h, k⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h] at k
      exact ⟨UInt64.le_iff_toNat_le.mp h, k⟩
    · rintro ⟨h, k⟩
      have h' : b ≤ a := UInt64.le_iff_toNat_le.mpr h
      exact ⟨h', by rwa [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h']⟩
  obtain ⟨-, -, -, -, ⟨maxAge, -, -, -, -⟩, -, -, now⟩ := x
  unfold freshAt Facts.Young
  cases pyth
  · simpa using past now.slot time maxAge
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have t30 : (30 : UInt64).toNat = 30 := by decide
    by_cases h : time > now.time
    · have h' := UInt64.lt_iff_toNat_lt.mp h
      rw [ite_eq_left h, ite_eq_left h, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), t30, UInt64.toNat_zero]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
      rw [gt_iff_lt, UInt64.not_lt] at h
      have h' := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h, t30,
        UInt64.toNat_zero]
      omega

theorem good_of {x : Facts} {quote : Bool}
    (h : liveNow (x.side quote) (x.pyth quote) x.limits x.now = true) : x.Good quote := by
  simp only [liveNow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨looked, live⟩, fresh⟩, nz⟩, le⟩, conf⟩, narrow⟩ := h
  have le' := UInt64.le_iff_toNat_le.mp le
  have conf' := UInt64.le_iff_toNat_le.mp conf
  have nz' : (x.side quote).price.toNat ≠ 0 := fun e => nz (UInt64.toNat_inj.mp e)
  rw [maxp] at le'
  rw [bps] at conf'
  have prod : (x.side quote).price.toNat * x.limits.maxConf.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul le' conf') (by decide)
  refine ⟨looked, live, (young x _ _).mp fresh, ⟨by omega, le⟩, ?_⟩
  have h := UInt64.le_iff_toNat_le.mp narrow
  rwa [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps] at h

theorem base_of {x : Facts} {b : UInt64}
    (h : (basePrice (x.side false) (x.pyth false) x.average x.limits x.now).eval = .ok b) : x.Base b := by
  unfold basePrice at h
  unfold Facts.Base
  dsimp only
  cases hy : x.limits.hybrid
  · rw [hy] at h
    rw [ite_eq_right (by simp)]
    change (Scalar.bind _ _).eval = .ok b at h
    obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
    exact ⟨good_of (Scalar.eval_ok_require.mp hr), (Scalar.eval_ok_pure.mp h).symm⟩
  · rw [hy] at h
    rw [ite_eq_left rfl]
    change (Scalar.bind _ _).eval = .ok b at h
    obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
    have hr := Scalar.eval_ok_require.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le] at hr
    obtain ⟨⟨⟨looked, nz⟩, past⟩, near⟩ := hr
    exact ⟨looked, (Scalar.eval_ok_pure.mp h).symm, nz, past, near⟩

/-- A product that fits its word. -/
theorem mul_fits {a b e : UInt64} (small : a.toNat * b.toNat < 2 ^ 64) : (checkedMul a b e).eval = .ok (a * b) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _
  rw [ite_eq_left small]

theorem mul_nat {a b e r : UInt64} (h : (checkedMul a b e).eval = .ok r) : r.toNat = a.toNat * b.toNat := by
  change (if _ then _ else _ : Except UInt64 UInt64) = _ at h
  split at h
  · rename_i small
    rw [← Except.ok.inj h, UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt small
  · exact nomatch h

/-- What the market's rate allows since the last update. -/
theorem marketCap {x : Facts} {delta : UInt64}
    (hd : (Scalar.ite
        ((if (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0) < SLOTS_PER_8H * 10
          then (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0)
          else SLOTS_PER_8H * 10) == 0)
        (Scalar.pure 0)
        (Scalar.mulDiv x.market.mark ((((x.market.fundCfg >>> 32) &&& 0xFFFF) * 100) *
          (if (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0) < SLOTS_PER_8H * 10
            then (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0)
            else SLOTS_PER_8H * 10) * K_SCALE)
          (POS_SCALE * SLOTS_PER_8H))).eval = .ok delta) :
    delta.toNat = x.market.mark.toNat * (x.rateCap * min (x.now.slot.toNat - x.market.lastSlot.toNat) 720000 * 10000) /
      72000000000 := by
  have most : (((x.market.fundCfg >>> 32) &&& 0xFFFF) * 100).toNat = x.rateCap := by
    rw [UInt64.toNat_mul, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight,
      show (100 : UInt64).toNat = 100 by decide]
    unfold Facts.rateCap
    rw [show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have window : (SLOTS_PER_8H * 10).toNat = 720000 := by decide
  have span : (if (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0) < SLOTS_PER_8H * 10
        then (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0)
        else SLOTS_PER_8H * 10).toNat = min (x.now.slot.toNat - x.market.lastSlot.toNat) 720000 := by
    have dt : (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0).toNat =
        x.now.slot.toNat - x.market.lastSlot.toNat := by
      split
      · rename_i gt
        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt gt)
      · rename_i ng
        rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at ng
        rw [UInt64.toNat_zero]
        omega
    generalize (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0) = d at dt ⊢
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · rename_i ge
      rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
      omega
  generalize (((x.market.fundCfg >>> 32) &&& 0xFFFF) * 100) = rate at most hd
  generalize (if (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0) < SLOTS_PER_8H * 10
        then (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0)
        else SLOTS_PER_8H * 10) = capped at span hd
  cases z : (capped == 0)
  · rw [z] at hd
    have := mulDiv_ok hd
    have rateSmall : rate.toNat ≤ 6553500 := by
      rw [most]
      unfold Facts.rateCap
      omega
    have prod : rate.toNat * capped.toNat ≤ 6553500 * 720000 :=
      Nat.mul_le_mul rateSmall (by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_mul, show K_SCALE.toNat = 10000 from rfl,
      Nat.mod_eq_of_lt (show rate.toNat * capped.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show rate.toNat * capped.toNat * 10000 < 2 ^ 64 by omega), most, span,
      show (POS_SCALE * SLOTS_PER_8H).toNat = 72000000000 by decide] at this
    exact this
  · rw [z] at hd
    have zero : delta = 0 := (Except.ok.inj hd).symm
    have c0 : capped = 0 := by simpa using z
    rw [c0, UInt64.toNat_zero] at span
    rw [zero, ← span]
    simp

theorem allowed_nat {x : Facts} {al : UInt64} (ha : (Scalar.mulDiv x.market.mark
    (if x.now.slot == x.market.lastSlot + 1 && x.market.maxMove > 1 then x.market.maxMove >>> 1
      else x.market.maxMove) BPS_DEN).eval = .ok al) :
    al.toNat = x.allowed := by
  rw [mulDiv_ok ha, bps]
  unfold Facts.allowed
  congr 2
  by_cases c : x.now.slot = x.market.lastSlot + 1 ∧ 1 < x.market.maxMove
  · rw [ite_eq_left c, ite_eq_left (by simpa using c), UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [ite_eq_right c, ite_eq_right (by simpa using c)]

theorem gap_nat (mark target : UInt64) : (if target ≥ mark then target - mark else mark - target).toNat =
    target.toNat - mark.toNat + (mark.toNat - target.toNat) := by
  split
  · rename_i up
    have := UInt64.le_iff_toNat_le.mp up
    rw [UInt64.toNat_sub_of_le _ _ up]
    omega
  · rename_i up
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at up
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

/-- The refusal of a crank that cannot move, on the words. -/
theorem goes {x : Facts} {target al : UInt64} (hal : al.toNat = x.allowed) :
    ((if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) == 0 || al != 0) = true ↔
      target = x.market.mark ∨ 0 < x.allowed := by
  have g := gap_nat x.market.mark target
  generalize (if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) = gap at g ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ← hal]
  refine or_congr ?_ ?_
  · rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, g, UInt64.toNat_zero]
    omega
  · rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_zero]
    omega

theorem step_goes {x : Facts} {target : UInt64} {u : Update}
    (h : (step x.market target x.fundingBps x.now.slot).eval = .ok u) :
    x.market.empty = true ∨ target = x.market.mark ∨ 0 < x.allowed := by
  unfold step at h
  cases e : x.market.empty
  rotate_left
  · exact .inl rfl
  rw [e] at h
  change (Scalar.bind _ _).eval = .ok u at h
  obtain ⟨al, ha, h⟩ := Scalar.eval_ok_bind.mp h
  dsimp only at h
  obtain ⟨_, hr, -⟩ := Scalar.eval_ok_bind.mp h
  exact .inr ((goes (allowed_nat ha)).mp (Scalar.eval_ok_require.mp hr))

/-- What the market gets, from the step that the program computes. -/
theorem steps {x : Facts} {target : UInt64} {u : Update}
    (h : (step x.market target x.fundingBps x.now.slot).eval = .ok u) : x.Gets target u := by
  unfold step at h
  unfold Facts.Gets
  dsimp only
  cases e : x.market.empty
  rotate_left
  · rw [e] at h
    rw [ite_eq_left rfl]
    exact (Except.ok.inj h).symm
  rw [e] at h
  rw [ite_eq_right (by simp)]
  change (Scalar.bind _ _).eval = .ok u at h
  obtain ⟨al, ha, h⟩ := Scalar.eval_ok_bind.mp h
  have al_nat : al.toNat = x.allowed := allowed_nat ha
  dsimp only at h
  obtain ⟨_, -, h⟩ := Scalar.eval_ok_bind.mp h
  have gap := gap_nat x.market.mark target
  generalize (if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) = g at gap h
  have s_nat : (if g < al then g else al).toNat = x.moved target := by
    unfold Facts.moved
    dsimp only
    rw [← gap, ← al_nat]
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · rename_i ge
      rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
      omega
  generalize (if g < al then g else al) = s at s_nat h
  have sal : s.toNat ≤ al.toNat := by
    rw [s_nat, al_nat]
    exact Nat.min_le_right _ _
  have sgap : s.toNat ≤ target.toNat - x.market.mark.toNat + (x.market.mark.toNat - target.toNat) := by
    rw [s_nat]
    exact Nat.min_le_left _ _
  have tsmall := target.toNat_lt
  have next : (if target ≥ x.market.mark then x.market.mark + s else x.market.mark - s).toNat =
      if x.market.mark ≤ target then x.market.mark.toNat + x.moved target
      else x.market.mark.toNat - x.moved target := by
    rw [← s_nat]
    by_cases up : x.market.mark ≤ target
    · have := UInt64.le_iff_toNat_le.mp up
      rw [ite_eq_left (show target ≥ x.market.mark from up), ite_eq_left up, UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (show ¬ target ≥ x.market.mark from up), ite_eq_right up]
      rw [UInt64.le_iff_toNat_le] at up
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  generalize (if target ≥ x.market.mark then x.market.mark + s else x.market.mark - s) = nm at next h
  have left : (al - s).toNat = x.allowed - x.moved target := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr sal), al_nat, s_nat]
  generalize al - s = rest at left h
  cases c : (x.market.fundCfg != 0 && decide (x.fundingBps > 0) && target != x.market.mark && decide (rest > 0))
  · rw [c] at h
    cases h
    have none : x.funding target = 0 := by
      unfold Facts.funding
      split
      · rfl
      rename_i ne
      by_cases cfg : x.market.fundCfg = 0
      · simp [Facts.rateCap, cfg]
      by_cases rate : x.fundingBps = 0
      · simp [rate]
      have r0 : rest = 0 := by
        have pos : x.fundingBps > 0 := by
          refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z => rate (UInt64.toNat_inj.mp z))
        rcases Nat.eq_zero_or_pos rest.toNat with z | z
        · exact UInt64.toNat_inj.mp z
        · have : rest > 0 := UInt64.lt_iff_toNat_lt.mpr z
          simp [cfg, pos, ne, this] at c
      rw [← left, r0]
      simp
    exact ⟨next, none.symm ▸ rfl, by rw [ite_eq_left none]⟩
  · rw [c] at h
    change (Scalar.bind _ _).eval = .ok u at h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at c
    obtain ⟨⟨⟨_, _⟩, ne⟩, _⟩ := c
    obtain ⟨delta, hd, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨room, hroom, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨raw, hr, h⟩ := Scalar.eval_ok_bind.mp h
    have h := Scalar.eval_ok_pure.mp h
    subst h
    have least : ∀ x y : UInt64, (if x < y then x else y).toNat = min x.toNat y.toNat := by
      intro x y
      split
      · rename_i lt
        have := UInt64.lt_iff_toNat_lt.mp lt
        omega
      · rename_i ge
        rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
        omega
    have amount : (if raw < (if delta < room then delta else room) then raw
        else (if delta < room then delta else room)).toNat = x.funding target := by
      rw [least, least, mul_nat hr, marketCap hd, mul_nat hroom, left, show K_SCALE.toNat = 10000 from rfl]
      unfold Facts.funding
      rw [ite_eq_right ne]
      omega
    dsimp only
    generalize (if raw < (if delta < room then delta else room) then raw
        else (if delta < room then delta else room)) = f at amount ⊢
    refine ⟨next, amount, ?_⟩
    rw [← amount]
    by_cases z : f = 0
    · subst z
      rfl
    · have nz : f.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.mp e)
      rw [ite_eq_right nz, ite_eq_right (show ¬ (f == 0) = true by simpa using z)]

theorem thePrice : ThePrice := by
  intro x u h
  unfold Facts.decides adapterCrank at h
  obtain ⟨target, ht, hs⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, hf, hs⟩ := Scalar.eval_ok_bind.mp hs
  have floor : x.market.mark = 0 → x.market.empty = true ∧ BPS_DEN ≤ target := fun z => by
    have := Scalar.eval_ok_require.mp hf
    simpa [z] using this
  refine ⟨target, ?_, ⟨floor, step_goes hs⟩, steps hs⟩
  unfold targetPrice at ht
  obtain ⟨b, hb, ht⟩ := Scalar.eval_ok_bind.mp ht
  obtain ⟨_, hz, ht⟩ := Scalar.eval_ok_bind.mp ht
  have hz := Scalar.eval_ok_require.mp hz
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hz
  obtain ⟨bz, bm⟩ := hz
  have bpos : 0 < b.toNat := Nat.pos_of_ne_zero fun e => bz (UInt64.toNat_inj.mp e)
  refine ⟨b, base_of hb, ⟨bpos, bm⟩, ?_⟩
  cases ratio : x.hasQuote
  · rw [ratio] at ht
    have e : b = target := Scalar.eval_ok_pure.mp ht
    subst e
    exact ⟨⟨bpos, bm⟩, by simp⟩
  · rw [ratio] at ht
    change (Scalar.bind _ _).eval = .ok target at ht
    obtain ⟨_, h1, ht⟩ := Scalar.eval_ok_bind.mp ht
    have h1 := good_of (quote := true) (Scalar.eval_ok_require.mp h1)
    obtain ⟨_, h3, ht⟩ := Scalar.eval_ok_bind.mp ht
    have h3 := Scalar.eval_ok_require.mp h3
    have ht := Scalar.eval_ok_pure.mp ht
    have h2 := UInt64.le_iff_toNat_le.mp bm
    rw [maxp] at h2
    have prod : b.toNat * POS_SCALE.toNat < 2 ^ 64 := by
      rw [pos]
      omega
    have value : (b * POS_SCALE / (x.side true).price).toNat = b.toNat * 1000000 / (x.side true).price.toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    subst ht
    refine ⟨⟨UInt64.lt_iff_toNat_lt.mp h3.1, h3.2⟩, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨h1, value⟩

theorem mulDiv_fits {a b d : UInt64} (nz : d ≠ 0) (small : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ r, (Scalar.mulDiv a b d).eval = .ok r ∧ r.toNat = a.toNat * b.toNat / d.toNat := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_, UInt64.toNat_ofNat_of_lt' small⟩
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then _ else _) = _
  rw [ite_eq_left ⟨nz, small⟩]

theorem live_of {x : Facts} {quote : Bool} (conf : x.limits.maxConf ≤ BPS_DEN)
    (g : x.Good quote) : liveNow (x.side quote) (x.pyth quote) x.limits x.now = true := by
  obtain ⟨looked, live, fresh, ⟨priced, le⟩, narrow⟩ := g
  have le' := UInt64.le_iff_toNat_le.mp le
  have conf' := UInt64.le_iff_toNat_le.mp conf
  rw [maxp] at le'
  rw [bps] at conf'
  have prod : (x.side quote).price.toNat * x.limits.maxConf.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul le' conf') (by decide)
  have nz : (x.side quote).price ≠ 0 := fun e => absurd (e ▸ priced) (by decide)
  have n : (x.side quote).conf ≤ (x.side quote).price * x.limits.maxConf / BPS_DEN := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps]
    exact narrow
  simp only [liveNow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨looked, live⟩, (young x _ _).mpr fresh⟩, nz⟩, le⟩, conf⟩, n⟩

theorem step_fits (x : Facts) (target : UInt64) (mark : x.market.mark ≤ MAX_PRICE)
    (move : x.market.maxMove.toNat ≤ 10000) (rate : x.fundingBps.toNat ≤ 10000)
    (go : x.market.empty = true ∨ target = x.market.mark ∨ 0 < x.allowed) :
    ∃ u, (step x.market target x.fundingBps x.now.slot).eval = .ok u := by
  have mk := UInt64.le_iff_toNat_le.mp mark
  rw [maxp] at mk
  unfold step
  cases e : x.market.empty
  rotate_left
  · exact ⟨_, rfl⟩
  have go : target = x.market.mark ∨ 0 < x.allowed := go.resolve_left (by
    rw [e]
    decide)
  have eff : (if x.now.slot == x.market.lastSlot + 1 && x.market.maxMove > 1 then x.market.maxMove >>> 1
      else x.market.maxMove).toNat ≤ 10000 := by
    split
    · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self _ _) move
    · exact move
  obtain ⟨al, ha, hav⟩ := mulDiv_fits (a := x.market.mark)
    (b := if x.now.slot == x.market.lastSlot + 1 && x.market.maxMove > 1 then x.market.maxMove >>> 1
      else x.market.maxMove) (d := BPS_DEN)
    (by decide) (by
      rw [bps]
      have := Nat.mul_le_mul mk eff
      omega)
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, ha, h⟩) ?_
  dsimp only
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr
    ⟨(), Scalar.eval_ok_require.mpr ((goes (allowed_nat ha)).mpr go), h⟩) ?_
  generalize (if target ≥ x.market.mark then target - x.market.mark else x.market.mark - target) = gap
  generalize (if target ≥ x.market.mark then x.market.mark + (if gap < al then gap else al)
    else x.market.mark - (if gap < al then gap else al)) = next
  have leftSmall : (al - (if gap < al then gap else al)).toNat ≤ 1000000000000 := by
    have under : (if gap < al then gap else al) ≤ al := by
      split
      · exact UInt64.le_of_lt ‹_›
      · exact UInt64.le_refl _
    have most : al.toNat ≤ 1000000000000 := by
      rw [hav, bps]
      exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul mk eff) (by decide))
    rw [UInt64.toNat_sub_of_le _ _ under]
    omega
  generalize al - (if gap < al then gap else al) = left at leftSmall ⊢
  cases (x.market.fundCfg != 0 && x.fundingBps > 0 && target != x.market.mark && left > 0)
  · exact ⟨_, rfl⟩
  have most : (((x.market.fundCfg >>> 32) &&& 0xFFFF) * 100).toNat ≤ 6553500 := by
    rw [UInt64.toNat_mul, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (100 : UInt64).toNat = 100 by decide]
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  have window : (SLOTS_PER_8H * 10).toNat = 720000 := by decide
  have span : ∀ d : UInt64, (if d < SLOTS_PER_8H * 10 then d else SLOTS_PER_8H * 10).toNat ≤ 720000 := by
    intro d
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · omega
  generalize (((x.market.fundCfg >>> 32) &&& 0xFFFF) * 100) = most' at most ⊢
  have capped := span (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0)
  generalize (if (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0) < SLOTS_PER_8H * 10
    then (if x.now.slot > x.market.lastSlot then x.now.slot - x.market.lastSlot else 0)
    else SLOTS_PER_8H * 10) = capped' at capped ⊢
  have delta : ∃ delta, (Scalar.ite (capped' == 0) (Scalar.pure 0)
      (Scalar.mulDiv x.market.mark (most' * capped' * K_SCALE) (POS_SCALE * SLOTS_PER_8H))).eval = .ok delta := by
    cases (capped' == 0)
    rotate_left
    · exact ⟨0, rfl⟩
    have prod : (most' * capped' * K_SCALE).toNat ≤ 6553500 * 720000 * 10000 := by
      rw [UInt64.toNat_mul, UInt64.toNat_mul]
      exact Nat.le_trans (Nat.mod_le _ _)
        (Nat.mul_le_mul (Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul most capped)) (Nat.le_refl 10000))
    obtain ⟨r, hr, _⟩ := mulDiv_fits (a := x.market.mark) (b := most' * capped' * K_SCALE)
      (d := POS_SCALE * SLOTS_PER_8H)
      (by decide) (by
        rw [show (POS_SCALE * SLOTS_PER_8H).toNat = 72000000000 by decide]
        have := Nat.mul_le_mul mk prod
        omega)
    exact ⟨r, hr⟩
  obtain ⟨delta, hd⟩ := delta
  have room : (checkedMul left K_SCALE Err.arithmeticOverflow).eval = .ok (left * K_SCALE) :=
    mul_fits (Nat.lt_of_le_of_lt (Nat.mul_le_mul leftSmall (Nat.le_refl 10000)) (by decide))
  have raw : (checkedMul x.market.mark x.fundingBps Err.arithmeticOverflow).eval = .ok (x.market.mark * x.fundingBps) :=
    mul_fits (Nat.lt_of_le_of_lt (Nat.mul_le_mul mk rate) (by decide))
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, hd, h⟩) ?_
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, room, h⟩) ?_
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, raw, h⟩) ?_
  exact ⟨_, rfl⟩

theorem base_ok {x : Facts} {b : UInt64} (conf : x.limits.maxConf ≤ BPS_DEN) (h : x.Base b) :
    (basePrice (x.side false) (x.pyth false) x.average x.limits x.now).eval = .ok b := by
  unfold Facts.Base at h
  dsimp only at h
  unfold basePrice
  cases hy : x.limits.hybrid
  · rw [hy] at h
    rw [ite_eq_right (by simp)] at h
    change (Scalar.bind _ _).eval = .ok b
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (live_of conf h.1), ?_⟩
    exact Scalar.eval_ok_pure.mpr h.2.symm
  · rw [hy] at h
    rw [ite_eq_left rfl] at h
    obtain ⟨looked, rfl, nz, past, near⟩ := h
    change (Scalar.bind _ _).eval = .ok x.average.value
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le]
    exact ⟨⟨⟨looked, nz⟩, past⟩, near⟩

theorem alwaysWhenThereIsOne : AlwaysWhenThereIsOne := by
  intro x target ⟨conf, mark, move, rate⟩ ⟨b, hb, ⟨b0, bm⟩, ⟨t0, tm⟩, hq⟩ ⟨fl, go⟩
  obtain ⟨u, hu⟩ := step_fits x target mark move rate go
  refine ⟨u, ?_⟩
  unfold Facts.decides adapterCrank
  have floor : (x.market.mark != 0 || (x.market.empty && decide (target >= BPS_DEN))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ge_iff_le, decide_eq_true_eq]
    by_cases z : x.market.mark = 0
    · exact .inr (fl z)
    · exact .inl z
  refine Scalar.eval_ok_bind.mpr
    ⟨target, ?_, Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr floor, hu⟩⟩
  unfold targetPrice
  refine Scalar.eval_ok_bind.mpr ⟨b, base_ok conf hb, ?_⟩
  have bz : b ≠ 0 := fun e => absurd (e ▸ b0) (by decide)
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨bz, bm⟩
  revert hq
  cases x.hasQuote
  · intro hq
    rw [ite_eq_right (by simp)] at hq
    exact Scalar.eval_ok_pure.mpr hq.symm
  · intro hq
    rw [ite_eq_left rfl] at hq
    obtain ⟨good, value⟩ := hq
    change (Scalar.bind _ _).eval = .ok target
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (live_of conf good), ?_⟩
    have h2 := UInt64.le_iff_toNat_le.mp bm
    rw [maxp] at h2
    have prod : b.toNat * POS_SCALE.toNat < 2 ^ 64 := by
      rw [pos]
      omega
    have v : (b * POS_SCALE / (x.side true).price).toNat = b.toNat * 1000000 / (x.side true).price.toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, pos]
    have e : b * POS_SCALE / (x.side true).price = target := UInt64.toNat_inj.mp (by rw [v, value])
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr e⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, e]
    exact ⟨UInt64.lt_iff_toNat_lt.mpr t0, tm⟩

/-! ### What follows from the page -/

/-- **No price before the feed's first publication:** with a smoothed or after-hours adapter there is none while the
average is empty, otherwise none while nothing live has been recorded. -/
theorem notBeforeFirstPublication (x : Facts) (u : Update)
    (none_ : if x.limits.hybrid || x.limits.smoothed then x.average.value = 0 else (x.side false).live = false) :
    x.decides ≠ .ok u := by
  intro h
  obtain ⟨_, ⟨b, base, ⟨some_, _⟩, _⟩, _⟩ := thePrice x u h
  unfold Facts.Base at base
  dsimp only at base
  have zero : b ≠ 0 := fun z => absurd (z ▸ some_) (by decide)
  cases hy : x.limits.hybrid
  · rw [hy] at base none_
    rw [ite_eq_right Bool.false_ne_true] at base
    cases sm : x.limits.smoothed
    · rw [sm] at none_
      exact Bool.false_ne_true (none_.symm.trans base.1.2.1)
    · rw [sm] at none_ base
      exact zero (base.2.trans none_)
  · rw [hy] at base none_
    exact base.2.2.1 none_

/-- **The first price of a market is exactly the price of the feed,** without a limit on the move and without funding.
Below $0.01 it is refused, and so is a market with open positions and no price. -/
theorem firstPrice (x : Facts) (u : Update) (first : x.market.mark = 0) (h : x.decides = .ok u) :
    x.market.empty = true ∧ x.Price u.mark ∧ BPS_DEN ≤ u.mark ∧ u.fundSign = 0 ∧ u.fund = 0 := by
  obtain ⟨p, price, ⟨takes, _⟩, gets⟩ := thePrice x u h
  obtain ⟨empty, big⟩ := takes first
  unfold Facts.Gets at gets
  dsimp only at gets
  rw [ite_eq_left empty] at gets
  subst gets
  exact ⟨empty, price, big, rfl, rfl⟩

/-- **A live price is the newest publication that the feed was ever seen to hold.** -/
theorem liveIsNewest (x : Facts) (quote : Bool) (sound : Sound (x.side quote)) (good : x.Good quote) :
    (x.side quote).id = (x.side quote).seen :=
  (sound.2 good.2.1).1

end Percolator.Oracles.Proofs.AdapterCrank
