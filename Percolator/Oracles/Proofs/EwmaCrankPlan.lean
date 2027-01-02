import Percolator.Oracles.Proofs.EwmaCrankSteps

/-!
# Percolator.Oracles.Proofs.EwmaCrankPlan

The price that a crank decides (`Facts`), and what follows from the page: how far one crank can move the mark, that the
mark stays in the range of prices, and that a first mark is exactly the price.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankPlan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Proofs.AdapterCrank (mulDiv_ok)
open Percolator.Oracles.Proofs.EwmaCrankSteps
open Percolator.Oracles.Proofs.EwmaHandler (ite_min)

/-! ### The whole decision -/

section
variable (x : Facts)

def moveOf : UInt64 := if x.slot == x.mkt.lastSlot + 1 then x.mkt.maxMove >>> 1 else x.mkt.maxMove

/-- The size of the sum, and the price unit in premium-slots times the mark. -/
def magOf : UInt64 := if x.mkt.stood >= PREM_ZERO then x.mkt.stood - PREM_ZERO else PREM_ZERO - x.mkt.stood

def partsOf : UInt64 := PREM_FULL * x.cfg.horizon

def partOf (whole : UInt64) : UInt64 := x.mkt.mark * magOf x - whole * partsOf x

/-- The size of what is due, in whole price units: one more than `whole` if the remainder carries. -/
def rawOf (whole : UInt64) : UInt64 :=
  if (if x.mkt.stood >= PREM_ZERO then x.cfg.rem >= partsOf x - partOf x whole else x.cfg.rem < partOf x whole)
  then whole + 1 else whole

/-- What is kept. -/
def remOf (whole : UInt64) : UInt64 :=
  let carry : Prop :=
    if x.mkt.stood >= PREM_ZERO then x.cfg.rem >= partsOf x - partOf x whole else x.cfg.rem < partOf x whole
  if x.mkt.stood >= PREM_ZERO then
    (if carry then x.cfg.rem - (partsOf x - partOf x whole) else x.cfg.rem + partOf x whole)
  else (if carry then partsOf x - (partOf x whole - x.cfg.rem) else x.cfg.rem - partOf x whole)

def driftOf (a whole band : UInt64) : UInt64 :=
  let m := x.mkt
  let push := if rawOf x whole < a then rawOf x whole else a
  let next := if x.mkt.stood >= PREM_ZERO then (if push <= MAX_PRICE - m.mark then m.mark + push else MAX_PRICE)
    else (if m.mark > push && m.mark - push > BPS_DEN then m.mark - push else BPS_DEN)
  clampToBand m.mark next x.cfg.lastLive band (x.mkt.stood >= PREM_ZERO)

def goodOf (limit : UInt64) : Bool := x.feed.fresh && x.feed.price > 0 &&
  (x.feed.conf <= limit || (x.feed.price <= BPS_DEN && x.feed.conf <= BPS_DEN - x.feed.price))

def targetOf : UInt64 := if x.feed.price < BPS_DEN then BPS_DEN else x.feed.price

def outOf (a limit whole band : UInt64) : CrankOut :=
  let next := if goodOf x limit then stepTowardU64 x.mkt.mark (targetOf x) a x.mkt.empty
    else driftOf x a whole band
  ⟨next, if goodOf x limit then Facts.nearest x.cfg.lastLive next (targetOf x) else x.cfg.lastLive,
    if goodOf x limit then x.slot else x.cfg.liveSlot, if goodOf x limit then 0 else remOf x whole⟩

/-- The products of the decision. -/
structure Products (a limit whole band : UInt64) : Prop where
  isAllowed : (Scalar.mulDiv x.mkt.mark (moveOf x) BPS_DEN).eval = .ok a
  isLimit : (Scalar.mulDiv x.feed.price x.cfg.maxConf BPS_DEN).eval = .ok limit
  isWhole : (Scalar.mulDiv x.mkt.mark (magOf x) (partsOf x)).eval = .ok whole
  isBand : (Scalar.mulDiv x.cfg.lastLive x.cfg.band.toUInt64 BPS_DEN).eval = .ok band

/-- The six checks of the decision. -/
structure Checks (a limit whole band : UInt64) : Prop where
  market : ((x.mkt.mark == 0 || x.mkt.mark >= BPS_DEN) && x.mkt.mark <= MAX_PRICE &&
    x.mkt.maxMove >= 2 && x.mkt.maxMove <= BPS_DEN) = true
  first  : (x.mkt.mark != 0 || (x.mkt.empty && x.feed.price >= BPS_DEN)) = true
  once   : decide (x.slot > x.mkt.lastSlot) = true
  floor  : (!(x.mkt.mark == BPS_DEN && x.cfg.lastLive <= BPS_DEN &&
    !(goodOf x limit && x.feed.price >= BPS_DEN))) = true
  settings : (decide (x.cfg.horizon <= MAX_MARK_HORIZON_SLOTS) && decide (x.cfg.rem < partsOf x)) = true
  moves  : (goodOf x limit || (!x.mkt.empty && x.cfg.lastLive != 0 && driftOf x a whole band != x.mkt.mark &&
    decide (x.slot - x.cfg.liveSlot <= x.cfg.maxDrift))) = true

theorem plan_iff {o : CrankOut} : x.decides = .ok o ↔
    ∃ a limit whole band, Products x a limit whole band ∧ Checks x a limit whole band ∧
      outOf x a limit whole band = o := by
  unfold Facts.decides crankPlan
  constructor
  · intro h
    obtain ⟨_, market, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, first, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, once, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨a, h1, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨limit, h2, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, floor, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, settings, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨whole, h3, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨band, h5, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, moves, h⟩ := Scalar.eval_ok_bind.mp h
    exact ⟨a, limit, whole, band, ⟨h1, h2, h3, h5⟩,
      ⟨Scalar.eval_ok_require.mp market, Scalar.eval_ok_require.mp first,
        Scalar.eval_ok_require.mp once, Scalar.eval_ok_require.mp floor, Scalar.eval_ok_require.mp settings,
        Scalar.eval_ok_require.mp moves⟩,
      Scalar.eval_ok_pure.mp h⟩
  · rintro ⟨a, limit, whole, band, ⟨h1, h2, h3, h5⟩, ⟨market, first, once, floor, settings, moves⟩, is⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr market, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr first, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr once, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨a, h1, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨limit, h2, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr floor, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr settings, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨whole, h3, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨band, h5, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr moves, ?_⟩
    exact Scalar.eval_ok_pure.mpr is

variable {x}

theorem allowed_eq {a limit whole band : UInt64} (p : Products x a limit whole band) : a.toNat = x.allowed := by
  rw [mulDiv_ok p.isAllowed, bps_nat]
  unfold Facts.allowed moveOf
  simp only [beq_iff_eq]
  split
  · rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  · rfl

theorem good_iff {a limit whole band : UInt64} (p : Products x a limit whole band) :
    goodOf x limit = true ↔ x.Good := by
  have limit_ : limit.toNat = x.feed.price.toNat * x.cfg.maxConf.toNat / 10000 := mulDiv_ok p.isLimit
  have cheap : (x.feed.price ≤ BPS_DEN ∧ x.feed.conf ≤ BPS_DEN - x.feed.price) ↔
      x.feed.price.toNat + x.feed.conf.toNat ≤ 10000 := by
    have bps : BPS_DEN.toNat = 10000 := by decide
    constructor
    · rintro ⟨low, fits⟩
      have fits := UInt64.le_iff_toNat_le.mp fits
      rw [UInt64.toNat_sub_of_le _ _ low, bps] at fits
      have low := UInt64.le_iff_toNat_le.mp low
      omega
    · intro sum
      have low : x.feed.price ≤ BPS_DEN := UInt64.le_iff_toNat_le.mpr (by omega)
      refine ⟨low, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ low, bps]
      omega
  unfold goodOf Facts.Good
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, cheap, and_assoc]
  simp [UInt64.le_iff_toNat_le, limit_]

theorem target_eq : targetOf x = max x.feed.price BPS_DEN := by
  unfold targetOf
  change _ = if x.feed.price ≤ BPS_DEN then BPS_DEN else x.feed.price
  by_cases h1 : x.feed.price < BPS_DEN
  · rw [ite_eq_left h1, ite_eq_left (UInt64.le_of_lt h1)]
  · rw [ite_eq_right h1]
    split
    · rename_i h2
      exact UInt64.le_antisymm h2 (UInt64.not_lt.mp h1)
    · rfl

/-- The cap on the premium, in parts of `PREM_FULL`. -/
theorem cap {m : UInt64} (small : m ≤ BPS_DEN) :
    (m * 100 * POS_SCALE).toNat = m.toNat * PREM_FULL.toNat / 10000 := by
  have := UInt64.le_iff_toNat_le.mp small
  rw [bps_nat] at this
  rw [UInt64.toNat_mul, UInt64.toNat_mul, show (100 : UInt64).toNat = 100 from rfl,
    show POS_SCALE.toNat = 1000000 by decide, show PREM_FULL.toNat = 1000000000000 by decide]
  omega

theorem mag_eq (x : Facts) : ((magOf x).toNat : Int) = x.sum.natAbs ∧
    (x.mkt.stood >= PREM_ZERO ↔ 0 ≤ x.sum) := by
  have order : x.mkt.stood >= PREM_ZERO ↔ PREM_ZERO.toNat ≤ x.mkt.stood.toNat := UInt64.le_iff_toNat_le
  unfold magOf Facts.sum
  split <;> rename_i h
  · have := order.mp h
    rw [UInt64.toNat_sub_of_le _ _ h]
    exact ⟨by omega, ⟨fun _ => by omega, fun _ => h⟩⟩
  · have := mt order.mpr h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    exact ⟨by omega, ⟨fun u => absurd u h, fun u => absurd u (by omega)⟩⟩

/-- The settings that the crank asks for, in numbers. -/
structure Settings (x : Facts) : Prop where
  parts : (partsOf x).toNat = x.parts
  low : 1000000000000 ≤ x.parts
  high : x.parts ≤ 10000000000000000000
  rem : x.cfg.rem.toNat < x.parts

theorem settings_of (x : Facts) {b c d : UInt64} (_some : (Scalar.mulDiv b c (partsOf x)).eval = .ok d)
    (far : x.cfg.horizon ≤ MAX_MARK_HORIZON_SLOTS) (less : x.cfg.rem < partsOf x) : Settings x := by
  have far := UInt64.le_iff_toNat_le.mp far
  rw [show MAX_MARK_HORIZON_SLOTS.toNat = 10000000 by decide] at far
  have full : PREM_FULL.toNat = 1000000000000 := by decide
  have is : (partsOf x).toNat = x.parts := by
    unfold partsOf Facts.parts
    rw [UInt64.toNat_mul, full]
    exact Nat.mod_eq_of_lt (by omega)
  have less := UInt64.lt_iff_toNat_lt.mp less
  rw [is] at less
  have pos : x.cfg.horizon.toNat ≠ 0 := fun z => by
    unfold Facts.parts at less
    rw [z] at less
    omega
  refine ⟨is, ?_, ?_, less⟩
  all_goals
    unfold Facts.parts
    rw [full]
    omega

/-- The program's whole units, carry and remainder are `due` and `rest` of the page. -/
theorem due_eq (x : Facts) {whole : UInt64} (high : x.mkt.mark ≤ MAX_PRICE) (set : Settings x)
    (is : (Scalar.mulDiv x.mkt.mark (magOf x) (partsOf x)).eval = .ok whole) :
    ((rawOf x whole).toNat : Int) = (if 0 ≤ x.sum then x.due else -x.due) ∧
    ((remOf x whole).toNat : Int) = x.rest ∧
    (0 ≤ x.sum → 0 ≤ x.due) ∧ (¬ 0 ≤ x.sum → x.due ≤ 0) := by
  obtain ⟨parts, low, most, less⟩ := set
  have high := UInt64.le_iff_toNat_le.mp high
  rw [show MAX_PRICE.toNat = 1000000000000 by decide] at high
  obtain ⟨mag, sign⟩ := mag_eq x
  have mag : (magOf x).toNat = x.sum.natAbs := by omega
  have whole_ := mulDiv_ok is
  rw [parts] at whole_
  have pos : 0 < x.parts := by omega
  have le : whole.toNat ≤ (magOf x).toNat := by
    rw [whole_]
    refine Nat.div_le_of_le_mul ?_
    exact Nat.mul_le_mul_right _ (by omega)
  have top : (magOf x).toNat < 18446744073709551615 := by
    have z : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have := x.mkt.stood.toNat_lt
    rw [mag]
    unfold Facts.sum
    omega
  -- the remainder of the product, computed with wrapping words
  have part_ : (partOf x whole).toNat = x.mkt.mark.toNat * (magOf x).toNat % x.parts := by
    have split := Nat.div_add_mod (x.mkt.mark.toNat * (magOf x).toNat) x.parts
    have small := Nat.mod_lt (x.mkt.mark.toNat * (magOf x).toNat) pos
    rw [← whole_, Nat.mul_comm] at split
    unfold partOf
    rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul, parts]
    generalize x.mkt.mark.toNat * (magOf x).toNat = n at split small ⊢
    generalize whole.toNat * x.parts = w at split ⊢
    omega
  have split := Nat.div_add_mod (x.mkt.mark.toNat * (magOf x).toNat) x.parts
  have small := Nat.mod_lt (x.mkt.mark.toNat * (magOf x).toNat) pos
  rw [← whole_, ← part_] at split
  rw [← part_] at small
  have product : (x.mkt.mark.toNat : Int) * (x.sum.natAbs : Int) =
      (x.parts : Int) * whole.toNat + (partOf x whole).toNat := by
    rw [← mag]
    exact_mod_cast split.symm
  have one : (whole + 1).toNat = whole.toNat + 1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by change whole.toNat + 1 < 18446744073709551616; omega)
  -- the floor of a total is what leaves a rest below `parts`
  have unique : ∀ (q r : Int), x.total = r + x.parts * q → 0 ≤ r → r < x.parts → x.due = q ∧ x.rest = r := by
    intro q r eq r0 r1
    unfold Facts.due Facts.rest
    rw [eq]
    refine ⟨?_, ?_⟩
    · rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt r0 r1, Int.zero_add]
    · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt r0 r1]
  have minus : (partsOf x - partOf x whole).toNat = x.parts - (partOf x whole).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), parts]
  by_cases up : 0 ≤ x.sum
  · have is_up : x.mkt.stood >= PREM_ZERO := sign.mpr up
    have total : x.total = x.parts * (whole.toNat : Int) + (partOf x whole).toNat + x.cfg.rem.toNat := by
      unfold Facts.total
      rw [show x.sum = (x.sum.natAbs : Int) by omega, product]
    by_cases c : x.cfg.rem >= partsOf x - partOf x whole
    · have at_ : x.parts - (partOf x whole).toNat ≤ x.cfg.rem.toNat := minus ▸ UInt64.le_iff_toNat_le.mp c
      have raw_ : rawOf x whole = whole + 1 := by
        unfold rawOf
        simp only [ite_eq_left is_up]
        exact ite_eq_left c
      have rem_ : (remOf x whole).toNat = x.cfg.rem.toNat - (x.parts - (partOf x whole).toNat) := by
        unfold remOf
        simp only [ite_eq_left is_up, ite_eq_left c]
        rw [UInt64.toNat_sub_of_le _ _ c, minus]
      obtain ⟨due, rest⟩ := unique ((whole.toNat : Int) + 1) (remOf x whole).toNat
        (by rw [total, rem_, Int.mul_add]; omega) (by omega) (by omega)
      refine ⟨?_, rest.symm, fun _ => by omega, fun n => absurd up n⟩
      rw [raw_, ite_eq_left up, one, due]
      omega
    · have at_ : ¬ x.parts - (partOf x whole).toNat ≤ x.cfg.rem.toNat := minus ▸ mt UInt64.le_iff_toNat_le.mpr c
      have raw_ : rawOf x whole = whole := by
        unfold rawOf
        simp only [ite_eq_left is_up]
        exact ite_eq_right c
      have rem_ : (remOf x whole).toNat = x.cfg.rem.toNat + (partOf x whole).toNat := by
        unfold remOf
        simp only [ite_eq_left is_up, ite_eq_right c]
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨due, rest⟩ := unique (whole.toNat : Int) (remOf x whole).toNat
        (by rw [total, rem_]; omega) (by omega) (by omega)
      refine ⟨?_, rest.symm, fun _ => by omega, fun n => absurd up n⟩
      rw [raw_, ite_eq_left up, due]
  · have is_down : ¬ x.mkt.stood >= PREM_ZERO := mt sign.mp up
    have total : x.total = x.cfg.rem.toNat - (x.parts * (whole.toNat : Int) + (partOf x whole).toNat) := by
      unfold Facts.total
      rw [show x.sum = -(x.sum.natAbs : Int) by omega, Int.mul_neg, product]
      omega
    by_cases c : x.cfg.rem < partOf x whole
    · have at_ := UInt64.lt_iff_toNat_lt.mp c
      have gap : (partOf x whole - x.cfg.rem).toNat = (partOf x whole).toNat - x.cfg.rem.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have raw_ : rawOf x whole = whole + 1 := by
        unfold rawOf
        simp only [ite_eq_right is_down]
        exact ite_eq_left c
      have rem_ : (remOf x whole).toNat = x.parts - ((partOf x whole).toNat - x.cfg.rem.toNat) := by
        unfold remOf
        simp only [ite_eq_right is_down, ite_eq_left c]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), gap, parts]
      obtain ⟨due, rest⟩ := unique (-((whole.toNat : Int) + 1)) (remOf x whole).toNat
        (by rw [total, rem_, Int.mul_neg, Int.mul_add]; omega) (by omega) (by omega)
      refine ⟨?_, rest.symm, fun n => absurd n up, fun _ => by omega⟩
      rw [raw_, ite_eq_right up, one, due]
      omega
    · have at_ := mt UInt64.lt_iff_toNat_lt.mpr c
      have raw_ : rawOf x whole = whole := by
        unfold rawOf
        simp only [ite_eq_right is_down]
        exact ite_eq_right c
      have rem_ : (remOf x whole).toNat = x.cfg.rem.toNat - (partOf x whole).toNat := by
        unfold remOf
        simp only [ite_eq_right is_down, ite_eq_right c]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      obtain ⟨due, rest⟩ := unique (-(whole.toNat : Int)) (remOf x whole).toNat
        (by rw [total, rem_, Int.mul_neg]; omega) (by omega) (by omega)
      refine ⟨?_, rest.symm, fun n => absurd n up, fun _ => by omega⟩
      rw [raw_, ite_eq_right up, due]
      omega

/-- The program's drift is the one of the page. -/
theorem drift_eq (x : Facts) {a limit whole band : UInt64} (p : Products x a limit whole band)
    (low : BPS_DEN ≤ x.mkt.mark) (high : x.mkt.mark ≤ MAX_PRICE) (set : Settings x) :
    (driftOf x a whole band).toNat = x.drift := by
  have hB := bps_nat
  have low' := UInt64.le_iff_toNat_le.mp low
  have band_ : band.toNat = x.cfg.lastLive.toNat * x.cfg.band.toNat / 10000 := by
    rw [mulDiv_ok p.isBand, bps_nat, UInt16.toNat_toUInt64]
  obtain ⟨raw_, _, up0, down0⟩ := due_eq x high set p.isWhole
  have sign := (mag_eq x).2
  unfold driftOf Facts.drift
  dsimp only
  generalize pushed : (if rawOf x whole < a then rawOf x whole else a) = push
  have push_ : push.toNat = min x.allowed (rawOf x whole).toNat := by
    rw [← pushed, ite_min, allowed_eq p, Nat.min_comm]
  by_cases up : 0 ≤ x.sum
  · have is_up : x.mkt.stood >= PREM_ZERO := sign.mpr up
    rw [ite_eq_left up] at raw_ ⊢
    have due_ : x.due.toNat = (rawOf x whole).toNat := by omega
    simp only [is_up, decide_true, ite_true]
    have next := upCand_toNat (n := push) high
    have above : x.mkt.mark ≤ MAX_PRICE → x.mkt.mark ≤
        (if push <= MAX_PRICE - x.mkt.mark then x.mkt.mark + push else MAX_PRICE) := fun high =>
      UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.le_iff_toNat_le.mp high
        rw [next]
        omega)
    rw [clamp_up _ _ _ _ above high, next, push_, band_, due_]
    omega
  · have is_down : ¬ x.mkt.stood >= PREM_ZERO := mt sign.mp up
    rw [ite_eq_right up] at raw_ ⊢
    have due_ : (-x.due).toNat = (rawOf x whole).toNat := by omega
    simp only [is_down, decide_false, ite_false]
    have next := downCand_toNat x.mkt.mark push
    rw [clamp_down _ _ _ _ (.inl (Nat.le_trans (Nat.le_of_eq next) (by omega))) low, next, push_, band_, due_]
    omega

theorem checks_iff (x : Facts) {a limit whole band : UInt64} (p : Products x a limit whole band)
    (set : Settings x) (far : x.cfg.horizon ≤ MAX_MARK_HORIZON_SLOTS) :
    Checks x a limit whole band ↔ x.Takes := by
  have good := good_iff p
  have less : x.cfg.rem < partsOf x := UInt64.lt_iff_toNat_lt.mpr (set.parts ▸ set.rem)
  have moves (market : x.mkt.mark ≤ MAX_PRICE ∧ x.mkt.maxMove ≤ BPS_DEN ∧ x.mkt.lastSlot < x.slot)
      (mark : x.mkt.empty = false → BPS_DEN ≤ x.mkt.mark) :
      (goodOf x limit || (!x.mkt.empty && x.cfg.lastLive != 0 && driftOf x a whole band != x.mkt.mark &&
        decide (x.slot - x.cfg.liveSlot <= x.cfg.maxDrift))) = true ↔
      x.Good ∨ x.mkt.empty = false ∧ x.cfg.lastLive ≠ 0 ∧ x.Recent ∧ x.drift ≠ x.mkt.mark.toNat := by
    rw [Bool.or_eq_true, good]
    refine or_congr_right ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, and_assoc]
    refine and_congr_right fun held => and_congr_right fun _ => Iff.trans ?_ and_comm
    refine and_congr_left' (not_congr ?_)
    rw [← drift_eq x p (mark held) market.1 set, UInt64.toNat_inj]
  have floor : (!(x.mkt.mark == BPS_DEN && x.cfg.lastLive <= BPS_DEN &&
      !(goodOf x limit && x.feed.price >= BPS_DEN))) = true ↔
      (x.mkt.mark = BPS_DEN ∧ x.cfg.lastLive ≤ BPS_DEN → x.Good ∧ BPS_DEN ≤ x.feed.price) := by
    rw [← good, Decidable.imp_iff_not_or, Decidable.not_and_iff_not_or_not, UInt64.not_le]
    simp
  constructor
  · rintro ⟨market, first, once, under, _, last⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le,
      gt_iff_lt] at market first once
    obtain ⟨⟨⟨known, high⟩, two⟩, small⟩ := market
    have mark : x.mkt.mark = 0 ∧ x.mkt.empty = true ∧ BPS_DEN ≤ x.feed.price ∨
        BPS_DEN ≤ x.mkt.mark := by
      rcases known with zero | big
      · exact .inl ⟨zero, first.resolve_left fun n => n zero⟩
      · exact .inr big
    refine ⟨once, high, two, small, mark, (moves ⟨high, small, once⟩ fun held => ?_).mp last, floor.mp under⟩
    exact mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)
  · rintro ⟨once, high, two, small, mark, last, under⟩
    refine ⟨?_, ?_, decide_eq_true once, floor.mpr under, ?_, (moves ⟨high, small, once⟩ fun held => ?_).mpr last⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le]
      exact ⟨⟨⟨mark.imp And.left id, high⟩, two⟩, small⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ge_iff_le]
      rcases mark with zero | big
      · exact .inr zero.2
      · refine .inl fun zero => ?_
        rw [zero] at big
        exact absurd big (by decide)
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨far, less⟩
    · exact mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)

/-- What every taken crank says of the settings. -/
theorem settings_taken (x : Facts) {a limit whole band : UInt64} (p : Products x a limit whole band)
    (c : Checks x a limit whole band) : Settings x ∧ x.cfg.horizon ≤ MAX_MARK_HORIZON_SLOTS := by
  have s := c.settings
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s
  exact ⟨settings_of x p.isWhole s.1 s.2, s.1⟩
end

/-! ### The sentences -/

theorem thePrice : ThePrice := by
  intro x o h
  obtain ⟨a, limit, whole, band, p, checks, rfl⟩ := (plan_iff x).mp h
  obtain ⟨set, far⟩ := settings_taken x p checks
  have takes := (checks_iff x p set far).mp checks
  have good := good_iff p
  refine ⟨takes, fun g => ?_, fun g => ?_⟩
  · have yes : goodOf x limit = true := good.mpr g
    unfold outOf
    simp only [yes, ite_true, target_eq, and_true]
    exact goesTo x _ a (allowed_eq p)
  · have no : goodOf x limit = false := Bool.eq_false_iff.mpr fun h => g (good.mp h)
    unfold outOf
    simp only [no, Bool.false_eq_true, ite_false, true_and]
    obtain ⟨_, high, _, _, mark, last, _⟩ := takes
    have held := (last.resolve_left g).1
    exact ⟨drift_eq x p (mark.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)) high set,
      (due_eq x high set p.isWhole).2.1⟩

/-- A product that fits. -/
theorem mulDiv_some {a b d : UInt64} (some_ : d ≠ 0) (fits : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ r, (Scalar.mulDiv a b d).eval = .ok r := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_⟩
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) else .error Err.arithmeticOverflow) = _
  rw [ite_eq_left ⟨some_, fits⟩]

theorem share_le {a b d : Nat} (le : b ≤ d) : a * b / d ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm d a ▸ Nat.mul_le_mul_left a le)

theorem products {x : Facts} (range : x.InRange) (takes : x.Takes) :
    ∃ a limit whole band, Products x a limit whole band ∧ Settings x := by
  obtain ⟨conf, horizon, far, last, rem⟩ := range
  obtain ⟨_, high, _, small, _⟩ := takes
  have conf := UInt64.le_iff_toNat_le.mp conf
  have last := UInt64.le_iff_toNat_le.mp last
  have high := UInt64.le_iff_toNat_le.mp high
  have small := UInt64.le_iff_toNat_le.mp small
  rw [show MAX_PRICE.toNat = 1000000000000 by decide] at last high
  have bps := bps_nat
  have move : (moveOf x).toNat ≤ x.mkt.maxMove.toNat := by
    unfold moveOf
    split
    · rw [UInt64.toNat_shiftRight]
      exact Nat.shiftRight_le _ _
    · exact Nat.le_refl _
  have far_ := UInt64.le_iff_toNat_le.mp far
  rw [show MAX_MARK_HORIZON_SLOTS.toNat = 10000000 by decide] at far_
  have full : PREM_FULL.toNat = 1000000000000 := by decide
  have pos : x.cfg.horizon.toNat ≠ 0 := fun z => horizon (UInt64.toNat_inj.mp z)
  have is : (partsOf x).toNat = x.parts := by
    unfold partsOf Facts.parts
    rw [UInt64.toNat_mul, full]
    exact Nat.mod_eq_of_lt (by omega)
  have big : 1000000000000 ≤ (partsOf x).toNat := by
    rw [is]
    unfold Facts.parts
    rw [full]
    omega
  have some_ : partsOf x ≠ 0 := fun z => by
    rw [z] at big
    exact absurd big (by decide)
  obtain ⟨a, ha⟩ := mulDiv_some (a := x.mkt.mark) (b := moveOf x) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (share_le (by omega)) x.mkt.mark.toNat_lt)
  obtain ⟨limit, hl⟩ := mulDiv_some (a := x.feed.price) (b := x.cfg.maxConf) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (share_le conf) x.feed.price.toNat_lt)
  obtain ⟨whole, hw⟩ := mulDiv_some (a := x.mkt.mark) (b := magOf x) (d := partsOf x) some_
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))) (magOf x).toNat_lt)
  obtain ⟨band, hb⟩ := mulDiv_some (a := x.cfg.lastLive) (b := x.cfg.band.toUInt64) (d := BPS_DEN) (by decide)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by
      rw [UInt16.toNat_toUInt64]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul last (Nat.le_of_lt x.cfg.band.toNat_lt)) (by decide)))
  exact ⟨a, limit, whole, band, ⟨ha, hl, hw, hb⟩,
    settings_of x hw far (UInt64.lt_iff_toNat_lt.mpr (is.symm ▸ rem))⟩

theorem alwaysWhenItCan : AlwaysWhenItCan := fun x range takes => by
  obtain ⟨a, limit, whole, band, p, set⟩ := products range takes
  exact ⟨_, (plan_iff x).mpr ⟨a, limit, whole, band, p, (checks_iff x p set range.2.2.1).mpr takes, rfl⟩⟩

/-- **Nothing is lost to rounding.** -/
theorem nothingLost : NothingLost := by
  intro x o decided down uncut
  obtain ⟨a, limit, whole, band, p, checks, _⟩ := (plan_iff x).mp decided
  obtain ⟨set, _⟩ := settings_taken x p checks
  obtain ⟨takes, _, gives⟩ := thePrice x o decided
  obtain ⟨_, high, _⟩ := takes
  obtain ⟨_, _, up0, down0⟩ := due_eq x high set p.isWhole
  obtain ⟨mark_, _, _, rem_⟩ := gives down
  obtain ⟨near, above, below⟩ := uncut
  have drift : (x.drift : Int) = x.mkt.mark.toNat + x.due := by
    unfold Facts.drift
    dsimp only
    split <;> rename_i up
    · have := up0 up
      by_cases none_ : x.due = 0
      · rw [none_]
        simp only [Int.toNat_zero, Nat.min_zero]
        omega
      · have := above (by omega)
        omega
    · have := down0 up
      by_cases none_ : x.due = 0
      · rw [none_]
        simp only [Int.neg_zero, Int.toNat_zero, Nat.min_zero]
        omega
      · have := below (by omega)
        omega
  have moved : (o.mark.toNat : Int) = x.mkt.mark.toNat + x.due := by
    rw [mark_]
    exact drift
  refine ⟨moved, ?_⟩
  have split : x.total % x.parts + x.parts * (x.total / x.parts) = x.total := Int.emod_add_mul_ediv _ _
  rw [moved, rem_, show x.mkt.mark.toNat + x.due - (x.mkt.mark.toNat : Int) = x.due by omega]
  unfold Facts.due Facts.rest
  unfold Facts.total at split ⊢
  omega

section
variable {x : Facts} {o : CrankOut} (decided : x.decides = .ok o)
include decided

theorem mark_of_held (held : x.mkt.empty = false) : BPS_DEN ≤ x.mkt.mark :=
  (thePrice x o decided).1.2.2.2.2.1.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2.1)

theorem allowed_pos (held : x.mkt.empty = false) : 1 ≤ x.allowed := by
  have low := UInt64.le_iff_toNat_le.mp (mark_of_held decided held)
  have two : 2 ≤ x.mkt.maxMove.toNat := UInt64.le_iff_toNat_le.mp (thePrice x o decided).1.2.2.1
  rw [bps_nat] at low
  have some_ : 1 ≤ (if x.slot = x.mkt.lastSlot + 1 then x.mkt.maxMove.toNat / 2 else x.mkt.maxMove.toNat) := by
    split
    all_goals omega
  unfold Facts.allowed
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_trans (by decide) (Nat.mul_le_mul low some_))

/-- **The mark stays between $0.01 and `MAX_PRICE`,** as long as the feed's price does. -/
theorem inRange (feed : x.feed.fresh = true → x.feed.price ≤ MAX_PRICE) : BPS_DEN ≤ o.mark ∧ o.mark ≤ MAX_PRICE := by
  obtain ⟨⟨_, high, _, _, _, moves, _⟩, good, down⟩ := thePrice x o decided
  have held := mark_of_held decided
  have high := UInt64.le_iff_toNat_le.mp high
  have order : BPS_DEN.toNat ≤ MAX_PRICE.toNat := by decide
  suffices BPS_DEN.toNat ≤ o.mark.toNat ∧ o.mark.toNat ≤ MAX_PRICE.toNat from
    ⟨UInt64.le_iff_toNat_le.mpr this.1, UInt64.le_iff_toNat_le.mpr this.2⟩
  have steps : ∀ t : UInt64, x.GoesTo t o.mark → BPS_DEN.toNat ≤ t.toNat → t.toNat ≤ MAX_PRICE.toNat →
      BPS_DEN.toNat ≤ o.mark.toNat ∧ o.mark.toNat ≤ MAX_PRICE.toNat := by
    intro t goes h1 h2
    unfold Facts.GoesTo at goes
    dsimp only at goes
    split at goes
    · omega
    · rename_i some_
      have := UInt64.le_iff_toNat_le.mp (held (Bool.eq_false_iff.mpr some_))
      split at goes
      all_goals omega
  by_cases g : x.Good
  · have top := UInt64.le_iff_toNat_le.mp (feed g.1)
    have larger : (max x.feed.price BPS_DEN).toNat = max x.feed.price.toNat BPS_DEN.toNat := by
      change (if x.feed.price ≤ BPS_DEN then BPS_DEN else x.feed.price).toNat = _
      split
      · rename_i h
        have := UInt64.le_iff_toNat_le.mp h
        omega
      · rename_i h
        have := mt UInt64.le_iff_toNat_le.mpr h
        omega
    exact steps _ (good g).1 (by omega) (by omega)
  · have low := UInt64.le_iff_toNat_le.mp (held (moves.resolve_left g).1)
    rw [(down g).1]
    unfold Facts.drift
    dsimp only
    split
    all_goals omega

/-- **A market without a price gets exactly the price of the feed.** -/
theorem firstPrice (none_ : x.mkt.mark = 0) : x.Good ∧ BPS_DEN ≤ x.feed.price ∧ o.mark = x.feed.price := by
  obtain ⟨⟨_, _, _, _, mark, moves, _⟩, good, _⟩ := thePrice x o decided
  obtain ⟨_, empty, low⟩ := mark.resolve_right fun low => by
    rw [none_] at low
    exact absurd low (by decide)
  have g := moves.resolve_right fun d => Bool.noConfusion (empty.symm.trans d.1)
  have at_ := (good g).1
  unfold Facts.GoesTo at at_
  dsimp only at at_
  rw [ite_eq_left empty] at at_
  refine ⟨g, low, (UInt64.toNat_inj.mp at_).trans ?_⟩
  change (if x.feed.price ≤ BPS_DEN then BPS_DEN else x.feed.price) = x.feed.price
  split
  · exact UInt64.le_antisymm low (by assumption)
  · rfl

/-- **One crank moves the mark by at most `allowed`,** in a market with open positions. -/
theorem stepBounded (held : x.mkt.empty = false) :
    o.mark.toNat ≤ x.mkt.mark.toNat + x.allowed ∧ x.mkt.mark.toNat ≤ o.mark.toNat + x.allowed := by
  obtain ⟨_, good, down⟩ := thePrice x o decided
  have steps {t : UInt64} (goes : x.GoesTo t o.mark) :
      o.mark.toNat ≤ x.mkt.mark.toNat + x.allowed ∧ x.mkt.mark.toNat ≤ o.mark.toNat + x.allowed := by
    unfold Facts.GoesTo at goes
    dsimp only at goes
    rw [ite_eq_right (Bool.eq_false_iff.mp held)] at goes
    split at goes
    all_goals omega
  by_cases g : x.Good
  · exact steps (good g).1
  · rw [(down g).1]
    unfold Facts.drift
    dsimp only
    split
    all_goals omega
end

theorem nearest_same (p b : UInt64) : Facts.nearest p b p = p := by
  change (if (if b ≤ p then b else p) ≤ (if p ≤ (if b ≤ p then p else b) then p else (if b ≤ p then p else b))
    then (if p ≤ (if b ≤ p then p else b) then p else (if b ≤ p then p else b)) else (if b ≤ p then b else p)) = p
  by_cases h : b ≤ p
  · simp only [ite_eq_left h, ite_eq_left (UInt64.le_refl p)]
  · have up : p ≤ b := UInt64.le_of_lt (UInt64.not_le.mp h)
    simp only [ite_eq_right h, ite_eq_left up, ite_eq_left (UInt64.le_refl p)]

theorem flatFeedStays : FlatFeedStays := by
  intro x o h same
  obtain ⟨a, limit, whole, band, _, _, rfl⟩ := (plan_iff x).mp h
  unfold outOf
  dsimp only
  split
  · rw [target_eq, ← same, nearest_same]
  · rfl

theorem neverStuck : NeverStuck := by
  intro x o decided held
  obtain ⟨_, good, _⟩ := thePrice x o decided
  have some_ := allowed_pos decided held
  have low := UInt64.le_iff_toNat_le.mp (mark_of_held decided held)
  have moves {t : UInt64} (goes : x.GoesTo t o.mark) (away : x.mkt.mark ≠ t) : o.mark ≠ x.mkt.mark := by
    intro same
    have : x.mkt.mark.toNat ≠ t.toNat := fun c => away (UInt64.toNat_inj.mp c)
    rw [bps_nat] at low
    unfold Facts.GoesTo at goes
    dsimp only at goes
    rw [ite_eq_right (Bool.eq_false_iff.mp held), same] at goes
    split at goes
    all_goals omega
  exact fun g => moves (good g).1
theorem nearest_at (a p : UInt64) : Facts.nearest a p p = p := by
  have min_ (u v : UInt64) : Min.min u v = if u ≤ v then u else v := rfl
  have max_ (u v : UInt64) : Max.max u v = if u ≤ v then v else u := rfl
  simp only [Facts.nearest, min_, max_, ite_eq_left (UInt64.le_refl p)]
  by_cases h : a ≤ p
  · rw [ite_eq_left h]
    split
    · exact UInt64.le_antisymm h (by assumption)
    · rfl
  · rw [ite_eq_right h, ite_eq_left (UInt64.le_refl p)]

theorem underAPenny : UnderAPenny := by
  intro x o h
  have takes := (thePrice x o h).1
  refine ⟨takes.2.2.2.2.2.2, fun g low floor => ?_⟩
  obtain ⟨a, limit, whole, band, p, _, rfl⟩ := (plan_iff x).mp h
  have yes : goodOf x limit = true := (good_iff p).mpr g
  have target : targetOf x = BPS_DEN := ite_eq_left low
  unfold outOf at floor ⊢
  simp only [yes, ite_true] at floor ⊢
  rw [floor, target, nearest_at]

end Percolator.Oracles.Proofs.EwmaCrankPlan
