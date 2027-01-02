import Percolator.Core.Proofs.PriceArith
import Percolator.Core.Proofs.PriceSide
import Percolator.Core.Proofs.NewMoney

/-! # Op 4: the handler's calculation is the page's, for a market within the program's limits -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl
open Percolator.Core.Impl.NewPrice
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.FundingArith Percolator.Core.Proofs.PriceArith

/-- What Op 4 reads. -/
def priceSeen (d : Price) : Impl.NewPrice.Seen :=
  let m := d.mkt.before
  ⟨d.new, m.lastOracleSlot, m.markPrice, m.maxMoveBps, m.fundingCfg,
    m.oiLong, m.oiShort, m.holdersLong, m.holdersShort, m.factorLong, m.factorShort, m.kLong, m.kShort, m.remLong,
    m.remShort, m.premiumEwma,
    m.premiumSlot, m.fundingOwed, Proofs.NewMoney.of m, Positions.hourOf d.c⟩

/-- The arithmetic of `Allowed`. -/
def Price.Calc (d : Price) : Prop :=
  let m := d.mkt.before
  m.lastOracleSlot < d.c.slot ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧
  (d.empty ∨ Fits d.budget ∧ d.diff ≤ d.budget ∧ Fits (d.budget * K_SCALE.toNat)) ∧
  (max m.oiLong.toNat m.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
    MAX_MKT_NOTIONAL.toNat ∧
  Fits d.step ∧ 0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat

/-- What Op 4 leaves. -/
def priceMoved (d : Price) : Impl.NewPrice.Moved :=
  ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, UInt64.ofNat d.remLong.toNat,
    UInt64.ofNat d.remShort.toNat, UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat,
    (Proofs.NewMoney.of d.mkt.before).rolled (Positions.hourOf d.c)⟩

theorem diff_lt (d : Price) : d.diff < 2 ^ 64 := by
  have a := UInt64.toNat_lt d.new
  have b := UInt64.toNat_lt d.mkt.before.markPrice
  unfold Price.diff
  omega

theorem empty_iff (d : Price) : (priceSeen d).empty = true ↔ d.empty := by
  simp only [Impl.NewPrice.Seen.empty, priceSeen, Price.empty, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- The price change in index units, as a word. -/
theorem movedNat (d : Price) (small : d.diff * K_SCALE.toNat < 2 ^ 64) :
    (UInt64.ofNat d.diff * K_SCALE).toNat = d.diff * K_SCALE.toNat := by
  rw [UInt64.toNat_mul, ofNat_toNat' (diff_lt d)]
  exact Nat.mod_eq_of_lt small

/-- What the move left of the budget, in index units. -/
theorem leftIs (d : Price) (small : Fits d.budget) (within : d.diff ≤ d.budget)
    (room : d.budget * K_SCALE.toNat < 2 ^ 64) :
    (UInt64.ofNat d.budget * K_SCALE - UInt64.ofNat d.diff * K_SCALE).toNat = (d.budget - d.diff) * K_SCALE.toNat := by
  have le : d.diff * K_SCALE.toNat ≤ d.budget * K_SCALE.toNat := Nat.mul_le_mul_right _ within
  have moved := movedNat d (Nat.lt_of_le_of_lt le room)
  have most : (UInt64.ofNat d.budget * K_SCALE).toNat = d.budget * K_SCALE.toNat := by
    rw [UInt64.toNat_mul, ofNat_toNat' small]
    exact Nat.mod_eq_of_lt room
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [moved, most]; exact le)), moved, most,
    Nat.sub_mul]

/-- What the move may leave of the budget for funding, in index units. -/
def Price.room (d : Price) : Nat := if d.empty then 0 else (d.budget - d.diff) * K_SCALE.toNat

private theorem ite_eval {β : Type} (c : Bool) (a b : Scalar β) :
    (Scalar.ite c a b).eval = if c = true then a.eval else b.eval := by
  cases c <;> rfl

/-- The handler's budget check is the one of the text, and gives the room. -/
theorem budget_iff (d : Price) (later : d.mkt.before.lastOracleSlot < d.c.slot) (r : UInt64) :
    (Impl.NewPrice.withinBudget (priceSeen d) d.c.slot (UInt64.ofNat d.diff)).eval = .ok r ↔
      (d.empty ∨ Fits d.budget ∧ d.diff ≤ d.budget ∧ Fits (d.budget * K_SCALE.toNat)) ∧
        r = UInt64.ofNat d.room := by
  have later' := UInt64.lt_iff_toNat_lt.mp later
  have next : (d.c.slot == d.mkt.before.lastOracleSlot + 1) = decide (d.dt = 1) := by
    have top := UInt64.toNat_lt d.c.slot
    have after : (d.mkt.before.lastOracleSlot + 1).toNat = d.mkt.before.lastOracleSlot.toNat + 1 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by change _ + 1 < _; omega)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, after]
    unfold Price.dt
    omega
  have half : ∀ x : UInt64, (x >>> 1).toNat = x.toNat / 2 := fun x => by
    rw [UInt64.toNat_shiftRight]
    exact Nat.shiftRight_eq_div_pow _ 1
  have step : (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && decide (d.mkt.before.maxMoveBps > 1)
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps).toNat =
      if d.dt = 1 ∧ 1 < d.mkt.before.maxMoveBps then d.mkt.before.maxMoveBps.toNat / 2
      else d.mkt.before.maxMoveBps.toNat := by
    rw [next]
    by_cases one : d.dt = 1 <;> by_cases big : 1 < d.mkt.before.maxMoveBps <;>
      simp [one, big, half]
  have budget : d.mkt.before.markPrice.toNat *
      (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && decide (d.mkt.before.maxMoveBps > 1)
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps).toNat / BPS_DEN.toNat = d.budget := by
    rw [step]
    rfl
  unfold Impl.NewPrice.withinBudget
  rw [ite_eval]
  unfold Price.room
  by_cases nothing : d.empty
  · rw [ite_eq_left ((empty_iff d).mpr nothing), ite_eq_left nothing]
    change (Pure.pure 0 : Scalar UInt64).eval = _ ↔ _
    rw [Scalar.eval_ok_pure]
    exact ⟨fun h => ⟨.inl nothing, h.symm⟩, fun h => h.2.symm⟩
  rw [ite_eq_right (fun h => nothing ((empty_iff d).mp h)), ite_eq_right nothing]
  dsimp +zetaHave only [priceSeen]
  have fits : (UInt64.ofNat d.diff).toNat = d.diff := ofNat_toNat' (diff_lt d)
  have bps : BPS_DEN ≠ 0 := by decide
  have budgetIs : ∀ r, (Scalar.mulDiv d.mkt.before.markPrice
      (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && decide (d.mkt.before.maxMoveBps > 1)
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps) BPS_DEN).eval = .ok r ↔
      Fits d.budget ∧ r = UInt64.ofNat d.budget := fun r => by
    rw [mulDiv_ok, budget]
    exact ⟨fun h => h.2, fun h => ⟨bps, h⟩⟩
  have word : Fits d.budget → d.diff ≤ d.budget → d.budget * K_SCALE.toNat < 2 ^ 64 →
      UInt64.ofNat d.budget * K_SCALE - UInt64.ofNat d.diff * K_SCALE =
        UInt64.ofNat ((d.budget - d.diff) * K_SCALE.toNat) := fun small within room => by
    refine UInt64.toNat_inj.mp ?_
    rw [leftIs d small within room, ofNat_toNat' (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) room)]
  simp only [Scalar.eval_ok_bind, require_ok, decide_eq_true_eq, Scalar.eval_ok_pure]
  constructor
  · rintro ⟨b, got, _, within, most, times, rfl⟩
    obtain ⟨small, rfl⟩ := (budgetIs b).mp got
    have value : (UInt64.ofNat d.budget).toNat = d.budget := ofNat_toNat' small
    rw [UInt64.le_iff_toNat_le, fits, value] at within
    obtain ⟨room, rfl⟩ := (times_ok _ _ _ _).mp times
    rw [value] at room
    exact ⟨.inr ⟨small, within, room⟩, word small within room⟩
  · rintro ⟨none | ⟨small, within, room⟩, rfl⟩
    · exact absurd none nothing
    have value : (UInt64.ofNat d.budget).toNat = d.budget := ofNat_toNat' small
    exact ⟨_, (budgetIs _).mpr ⟨small, rfl⟩, (), by rw [UInt64.le_iff_toNat_le, fits, value]; exact within,
      _, (times_ok _ _ _ _).mpr ⟨by rw [value]; exact room, rfl⟩, word small within room⟩

/-! ## What is owed, and what is charged -/

/-- What is owed at `now`, as the program stores it. -/
def owedWord (d : Price) : UInt64 :=
  let m := d.mkt.before
  Impl.Funding.owedAt (Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps)) m.premiumEwma
    m.premiumSlot m.fundingOwed m.lastOracleSlot d.c.slot

/-- The size the program charges from: nothing while nobody holds anything. -/
def amountWord (d : Price) : UInt64 :=
  Impl.choose (priceSeen d).empty 0 (Impl.Funding.sizeOf (owedWord d))

theorem owedWord_int (d : Price) (lim : Limits d.mkt.before) :
    ((owedWord d).toNat : Int) - PREM_ZERO.toNat = d.owed :=
  owedAt_int d.mkt.before d.c.slot (within lim).2.1 (within lim).1

theorem owed_small (d : Price) (lim : Limits d.mkt.before) : d.owed.natAbs ≤ 4 * 10 ^ 17 := by
  have largest := top_le d.mkt.before (within lim).2.1
  obtain ⟨premium, owed⟩ := (within lim).1
  have old : (Funding.owed d.mkt.before).natAbs ≤ 150000000000 * 1440000 :=
    Nat.le_trans owed (Nat.mul_le_mul largest (by rw [eighty_page]; omega))
  have more := added_within d.mkt.before d.c.slot.toNat premium
  have cap := cap_le_word lim
  unfold Price.owed
  rw [owedAt_added]
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  omega

theorem amount_nat (d : Price) (lim : Limits d.mkt.before) :
    (amountWord d).toNat = if d.empty then 0 else d.owed.natAbs := by
  have z := zero_nat
  have is := owedWord_int d lim
  have word := (owedWord d).toNat_lt
  unfold amountWord Impl.choose
  by_cases nothing : d.empty
  · rw [ite_eq_left ((empty_iff d).mpr nothing), ite_eq_left nothing]
    rfl
  rw [ite_eq_right (fun h => nothing ((empty_iff d).mp h)), ite_eq_right nothing]
  have a := excess_toNat (owedWord d) PREM_ZERO
  have b := excess_toNat PREM_ZERO (owedWord d)
  unfold Impl.Funding.sizeOf
  rw [add_toNat (by omega), a, b]
  omega

theorem shortsPay_eq (d : Price) (lim : Limits d.mkt.before) :
    (Impl.choose (decide (PREM_ZERO ≤ owedWord d)) 0 1 != 0) = decide (d.owed < 0) := by
  have is := owedWord_int d lim
  unfold Impl.choose
  by_cases h : PREM_ZERO ≤ owedWord d
  · rw [ite_eq_left (decide_eq_true h)]
    have := UInt64.le_iff_toNat_le.mp h
    rw [decide_eq_false (show ¬ d.owed < 0 by omega)]
    rfl
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact h)]
    have := mt UInt64.le_iff_toNat_le.mpr h
    rw [decide_eq_true (show d.owed < 0 by omega)]
    rfl

theorem perUnit_nat : Impl.NewPrice.PER_UNIT.toNat = Price.perUnit := by decide
theorem perUnit_is : Price.perUnit = 7200000000000 := by decide

theorem funding_le (d : Price) : d.funding ≤ d.owed.natAbs * d.mkt.before.markPrice.toNat / Price.perUnit := by
  unfold Price.funding
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem funding_room (d : Price) : d.funding ≤ d.room := by
  unfold Price.funding Price.room
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

theorem funding_none (d : Price) (zero : d.owed = 0) : d.funding = 0 := by
  have := funding_le d
  rw [zero] at this
  simpa using this

/-- What the handler takes before the price move's room cuts it. -/
theorem due_ok (d : Price) (lim : Limits d.mkt.before) (r : UInt64) :
    (Scalar.mulDiv (amountWord d) d.mkt.before.markPrice Impl.NewPrice.PER_UNIT).eval = .ok r ↔
      r = UInt64.ofNat ((amountWord d).toNat * d.mkt.before.markPrice.toNat / Price.perUnit) := by
  have most : (amountWord d).toNat ≤ 4 * 10 ^ 17 := by
    rw [amount_nat d lim]
    have := owed_small d lim
    split <;> omega
  have mark : d.mkt.before.markPrice.toNat ≤ 1000000000000 := (within lim).2.2.1
  have product := Nat.mul_le_mul most mark
  have fits : (amountWord d).toNat * d.mkt.before.markPrice.toNat / Price.perUnit < 2 ^ 64 := by
    rw [perUnit_is]
    omega
  have nonzero : Impl.NewPrice.PER_UNIT ≠ 0 := by decide
  rw [mulDiv_ok, perUnit_nat]
  exact ⟨fun h => h.2.2, fun h => ⟨nonzero, fits, h⟩⟩

theorem funding_word (d : Price) (lim : Limits d.mkt.before) (room : d.room < 2 ^ 64) :
    Impl.choose
      (decide (UInt64.ofNat ((amountWord d).toNat * d.mkt.before.markPrice.toNat / Price.perUnit) ≤
        UInt64.ofNat d.room))
      (UInt64.ofNat ((amountWord d).toNat * d.mkt.before.markPrice.toNat / Price.perUnit))
      (UInt64.ofNat d.room) = UInt64.ofNat d.funding := by
  have most : (amountWord d).toNat ≤ 4 * 10 ^ 17 := by
    rw [amount_nat d lim]
    have := owed_small d lim
    split <;> omega
  have mark : d.mkt.before.markPrice.toNat ≤ 1000000000000 := (within lim).2.2.1
  have product := Nat.mul_le_mul most mark
  have fits : (amountWord d).toNat * d.mkt.before.markPrice.toNat / Price.perUnit < 2 ^ 64 := by
    rw [perUnit_is]
    omega
  have is : d.funding = min ((amountWord d).toNat * d.mkt.before.markPrice.toNat / Price.perUnit) d.room := by
    rw [amount_nat d lim]
    unfold Price.funding Price.room
    split <;> rename_i h
    · simp
    · rfl
  rw [is]
  unfold Impl.choose
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, ofNat_toNat' fits, ofNat_toNat' room]
  split <;> rename_i h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]

theorem charged_ok (d : Price) (lim : Limits d.mkt.before) (room : d.room < 2 ^ 64) (r : UInt64) :
    (mulDivCeil (UInt64.ofNat d.funding) Impl.NewPrice.PER_UNIT
      (Impl.choose (d.mkt.before.markPrice == 0) 1 d.mkt.before.markPrice)).eval = .ok r ↔
      r = UInt64.ofNat d.charged := by
  have small : d.funding < 2 ^ 64 := Nat.lt_of_le_of_lt (funding_room d) room
  have most := charged_le d
  have owed := owed_small d lim
  have fits : d.charged < 2 ^ 64 := by omega
  have value : (mulDivCeil (UInt64.ofNat d.funding) Impl.NewPrice.PER_UNIT
      (Impl.choose (d.mkt.before.markPrice == 0) 1 d.mkt.before.markPrice)).eval = .ok r ↔
      r = UInt64.ofNat d.charged := by
    rw [ceil_ok, ofNat_toNat' small, perUnit_nat]
    have same : (d.funding * Price.perUnit +
        (Impl.choose (d.mkt.before.markPrice == 0) 1 d.mkt.before.markPrice).toNat - 1) /
        (Impl.choose (d.mkt.before.markPrice == 0) 1 d.mkt.before.markPrice).toNat = d.charged ∧
        Impl.choose (d.mkt.before.markPrice == 0) 1 d.mkt.before.markPrice ≠ 0 := by
      unfold Impl.choose Price.charged
      by_cases zero : d.mkt.before.markPrice = 0
      · have none : d.funding = 0 := by
          have := funding_le d
          rw [zero] at this
          simpa using this
        rw [ite_eq_left (by rw [beq_iff_eq]; exact zero)]
        simp [none, zero]
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact zero)]
        exact ⟨rfl, zero⟩
    rw [same.1]
    exact ⟨fun h => h.2.2, fun h => ⟨same.2, fits, h⟩⟩
  exact value

/-- A stored word takes a size with its sign. -/
theorem signed_word (o : Int) (w x : UInt64) (is : (w.toNat : Int) - PREM_ZERO.toNat = o)
    (_most : o.natAbs ≤ 4 * 10 ^ 17) (small : x.toNat ≤ 4 * 10 ^ 17) (zero : o = 0 → x.toNat = 0) :
    Impl.Funding.signed w x = UInt64.ofNat (PREM_ZERO.toNat + o.sign * (x.toNat : Int)).toNat := by
  have z := zero_nat
  have le : (o.sign * (x.toNat : Int)).natAbs ≤ x.toNat := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_eq (Nat.one_mul _))
    rcases Int.lt_trichotomy o 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      decide
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h]
      decide
  refine UInt64.toNat_inj.mp ?_
  rw [ofNat_toNat' (by omega)]
  unfold Impl.Funding.signed
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h
  · rw [add_toNat (by omega)]
    rcases Int.lt_trichotomy o 0 with s | s | s
    · omega
    · simp [s, zero s]
    · rw [Int.sign_eq_one_of_pos s]
      omega
  · have neg : o < 0 := by omega
    rw [sub_toNat (by omega), Int.sign_eq_neg_one_of_neg neg]
    omega

/-- What stays owed, as the program stores it. -/
theorem left_word (d : Price) (lim : Limits d.mkt.before) :
    Impl.Funding.signed (owedWord d)
      (Impl.choose
        (decide (amountWord d - UInt64.ofNat d.charged ≤
          Impl.Funding.top d.mkt.before.fundingCfg d.mkt.before.maxMoveBps * (SLOTS_PER_8H * 10)))
        (amountWord d - UInt64.ofNat d.charged)
        (Impl.Funding.top d.mkt.before.fundingCfg d.mkt.before.maxMoveBps * (SLOTS_PER_8H * 10))) =
      UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat := by
  have z := zero_nat
  have is := owedWord_int d lim
  have owed := owed_small d lim
  have amount := amount_nat d lim
  have charged := charged_le d
  have none : d.empty → d.charged = 0 := fun h => by
    have : d.funding = 0 := by
      unfold Price.funding
      rw [ite_eq_left h]
    unfold Price.charged
    dsimp only
    rw [this, Nat.zero_mul, Nat.zero_add]
    rcases Nat.eq_zero_or_pos d.mkt.before.markPrice.toNat with zero | pos
    · rw [zero]
    · exact Nat.div_eq_of_lt (by omega)
  have le : d.charged ≤ (amountWord d).toNat := by
    rw [amount]
    split
    · rename_i h
      exact Nat.le_of_eq (none h)
    · exact charged
  have most : (amountWord d).toNat ≤ 4 * 10 ^ 17 := by
    rw [amount]
    split <;> omega
  have cap := cap_le_word lim
  rw [eighty_page] at cap
  have capWord : (Impl.Funding.top d.mkt.before.fundingCfg d.mkt.before.maxMoveBps * (SLOTS_PER_8H * 10)).toNat =
      Funding.top d.mkt.before * 720000 := by
    rw [UInt64.toNat_mul, top_toNat, eighty_nat]
    exact Nat.mod_eq_of_lt (by omega)
  have rest : (amountWord d - UInt64.ofNat d.charged).toNat = (amountWord d).toNat - d.charged := by
    have c : (UInt64.ofNat d.charged).toNat = d.charged := ofNat_toNat' (by omega)
    rw [sub_toNat (by rw [c]; exact le), c]
  generalize xIs : Impl.choose _ (amountWord d - UInt64.ofNat d.charged) _ = x
  have value : x.toNat = min ((amountWord d).toNat - d.charged) (Funding.top d.mkt.before * 720000) := by
    rw [← xIs]
    unfold Impl.choose
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, rest, capWord]
    split <;> rename_i h
    · rw [rest, Nat.min_eq_left h]
    · rw [capWord, Nat.min_eq_right (by omega)]
  have left : d.left = d.owed.sign * (x.toNat : Int) := by
    unfold Price.left
    rw [value, amount, eighty_page]
    by_cases h : d.empty
    · rw [ite_eq_left h, ite_eq_left h, none h]
      simp
    · rw [ite_eq_right h, ite_eq_right h]
  have xMost : x.toNat ≤ 4 * 10 ^ 17 := by
    rw [value]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.sub_le _ _) most)
  have zeroed : d.owed = 0 → x.toNat = 0 := fun h => by
    rw [value, amount, h]
    split <;> simp
  rw [left]
  exact signed_word d.owed _ x is owed xMost zeroed

/-! ## The step and who wins it -/

/-- Which way the handler adds the price change and the funding, and the size of the step. -/
theorem gain_facts (d : Price) (mv fw : UInt64) (mvIs : mv.toNat = d.diff * 10000) (fwIs : fw.toNat = d.funding)
    (room : d.diff * 10000 + d.funding < 2 ^ 64) :
    let rises := decide (d.new ≥ d.mkt.before.markPrice)
    let pays := decide (d.owed < 0)
    (if (rises == pays) = true then mv + fw else if mv ≥ fw then mv - fw else fw - mv).toNat = d.gain.natAbs ∧
    (if decide (if (rises == pays) = true then d.new ≥ d.mkt.before.markPrice
          else if d.new ≥ d.mkt.before.markPrice then mv ≥ fw else fw > mv) = true
      then 0 ≤ d.gain else d.gain ≤ 0) := by
  intro rises pays
  have order : d.new ≥ d.mkt.before.markPrice ↔ d.mkt.before.markPrice.toNat ≤ d.new.toNat := UInt64.le_iff_toNat_le
  have gap : d.diff = (d.new.toNat - d.mkt.before.markPrice.toNat) +
      (d.mkt.before.markPrice.toNat - d.new.toNat) := rfl
  have ten : K_SCALE.toNat = 10000 := rfl
  have gain : d.gain = ((d.new.toNat : Int) - d.mkt.before.markPrice.toNat) * 10000 - d.owed.sign * d.funding := by
    unfold Price.gain
    rw [ten]
    rfl
  have paid : d.owed.sign * (d.funding : Int) = if d.owed < 0 then -(d.funding : Int) else d.funding := by
    rcases Int.lt_trichotomy d.owed 0 with s | s | s
    · rw [ite_eq_left s, Int.sign_eq_neg_one_of_neg s]
      omega
    · simp [s, funding_none d s]
    · rw [ite_eq_right (by omega), Int.sign_eq_one_of_pos s]
      omega
  rw [paid] at gain
  have add : (mv + fw).toNat = d.diff * 10000 + d.funding := by
    rw [UInt64.toNat_add, mvIs, fwIs]
    exact Nat.mod_eq_of_lt room
  have down : fw.toNat ≤ mv.toNat → (mv - fw).toNat = d.diff * 10000 - d.funding := fun h => by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h), mvIs, fwIs]
  have up : mv.toNat ≤ fw.toNat → (fw - mv).toNat = d.funding - d.diff * 10000 := fun h => by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h), mvIs, fwIs]
  by_cases u : d.new ≥ d.mkt.before.markPrice <;> by_cases p : d.owed < 0 <;>
    simp only [rises, pays, u, p, decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (true == false) = false from rfl, show (false == true) = false from rfl, ge_iff_le, gt_iff_lt,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, decide_eq_true_eq] <;>
    rw [order] at u <;> rw [gain] <;> simp only [p, ↓reduceIte, mvIs, fwIs]
  · exact ⟨by omega, by omega⟩
  · by_cases le : d.funding ≤ d.diff * 10000
    · rw [ite_eq_left le, down (by omega)]
      exact ⟨by omega, by rw [ite_eq_left le]; omega⟩
    · rw [ite_eq_right le, up (by omega)]
      exact ⟨by omega, by rw [ite_eq_right le]; omega⟩
  · by_cases le : d.funding ≤ d.diff * 10000
    · rw [ite_eq_left le, down (by omega)]
      refine ⟨by omega, ?_⟩
      split <;> omega
    · rw [ite_eq_right le, up (by omega)]
      refine ⟨by omega, ?_⟩
      split <;> omega
  · exact ⟨by omega, by omega⟩

/-! ## The calculation -/

theorem move_iff (d : Price) (lim : Limits d.mkt.before) (r : Impl.NewPrice.Moved) :
    (Impl.NewPrice.move (priceSeen d) d.c.slot).eval = .ok r ↔ d.Calc ∧ r = priceMoved d := by
  have diffIs : ∀ [Decidable (d.new ≥ d.mkt.before.markPrice)],
      (if d.new ≥ d.mkt.before.markPrice then d.new - d.mkt.before.markPrice
        else d.mkt.before.markPrice - d.new) = UInt64.ofNat d.diff := by
    intro _
    refine UInt64.toNat_inj.mp ?_
    rw [ofNat_toNat' (diff_lt d)]
    unfold Price.diff
    split <;> rename_i h
    · have := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.toNat_sub_of_le _ _ h]
      omega
    · have less : d.new ≤ d.mkt.before.markPrice := by
        rw [UInt64.le_iff_toNat_le]
        have := mt UInt64.le_iff_toNat_le.mpr h
        omega
      have := UInt64.le_iff_toNat_le.mp less
      rw [UInt64.toNat_sub_of_le _ _ less]
      omega
  have largest : (if d.mkt.before.oiLong > d.mkt.before.oiShort then d.mkt.before.oiLong
      else d.mkt.before.oiShort).toNat = max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat := by
    split <;> rename_i h <;> rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h <;> omega
  have price : (decide (d.new > 0) && decide (d.new ≤ MAX_PRICE)) = true ↔ 0 < d.new ∧ d.new ≤ MAX_PRICE := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have scale : POS_SCALE ≠ 0 := by decide
  have mark : d.mkt.before.markPrice.toNat ≤ 1000000000000 := (within lim).2.2.1
  -- the price change fits, and the room for funding is what the budget leaves
  have movedFits : d.new ≤ MAX_PRICE → d.diff * K_SCALE.toNat < 2 ^ 64 := fun most => by
    have : d.new.toNat ≤ 1000000000000 := UInt64.le_iff_toNat_le.mp most
    have : d.diff ≤ 1000000000000 := by
      unfold Price.diff
      omega
    rw [show K_SCALE.toNat = 10000 from rfl]
    omega
  have roomFits : (d.empty ∨ Fits d.budget ∧ d.diff ≤ d.budget ∧ Fits (d.budget * K_SCALE.toNat)) →
      d.new ≤ MAX_PRICE → d.room < 2 ^ 64 ∧ d.diff * K_SCALE.toNat + d.room < 2 ^ 64 := fun budget most => by
    have moved := movedFits most
    unfold Price.room
    split <;> rename_i h
    · omega
    obtain none | ⟨-, within, small⟩ := budget
    · exact absurd none h
    unfold Fits at small
    have := Nat.mul_le_mul_right K_SCALE.toNat within
    rw [Nat.sub_mul]
    omega
  have facts : d.room < 2 ^ 64 → d.diff * K_SCALE.toNat + d.room < 2 ^ 64 → d.diff * K_SCALE.toNat < 2 ^ 64 →
      _ := fun room sum moved => gain_facts d (UInt64.ofNat d.diff * K_SCALE) (UInt64.ofNat d.funding)
    (by rw [movedNat d moved]; rfl)
    (ofNat_toNat' (Nat.lt_of_le_of_lt (funding_room d) room))
    (by have := funding_room d; change d.diff * K_SCALE.toNat + _ < _; omega)
  unfold Impl.NewPrice.move
  dsimp +zetaHave +instances only [priceSeen]
  simp only [Scalar.eval_ok_bind, require_ok, diffIs]
  unfold Price.Calc priceMoved
  have owedIs : Impl.Funding.owedAt
      (Impl.Funding.speed d.mkt.before.fundingCfg (Impl.Funding.top d.mkt.before.fundingCfg d.mkt.before.maxMoveBps))
      d.mkt.before.premiumEwma d.mkt.before.premiumSlot d.mkt.before.fundingOwed d.mkt.before.lastOracleSlot
      d.c.slot = owedWord d := rfl
  have amountIs : Impl.choose (priceSeen d).empty 0 (Impl.Funding.sizeOf (owedWord d)) = amountWord d := rfl
  unfold priceSeen at amountIs
  simp only [owedIs, amountIs]
  constructor
  · rintro ⟨_, later, _, priced, room, budget, m, times, q, ceil, _, notional, due, dueIs, charged, chargedIs, rest⟩
    have later := of_decide_eq_true later
    have priced := price.mp priced
    obtain ⟨spent, rfl⟩ := (budget_iff d later room).mp budget
    obtain ⟨moved, rfl⟩ := (times_ok _ _ _ _).mp times
    rw [ofNat_toNat' (diff_lt d)] at moved
    obtain ⟨_, qSmall, rfl⟩ := (ceil_ok _ _ _ _).mp ceil
    have notional := UInt64.le_iff_toNat_le.mp (of_decide_eq_true notional)
    rw [ofNat_toNat' qSmall] at notional
    replace notional : (max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) /
        POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat := by
      rw [← largest]
      exact notional
    obtain ⟨roomSmall, sum⟩ := roomFits spent priced.2
    obtain rfl := (due_ok d lim due).mp dueIs
    erw [funding_word d lim roomSmall] at chargedIs rest
    obtain rfl := (charged_ok d lim roomSmall charged).mp chargedIs
    erw [shortsPay_eq d lim, left_word d lim] at rest
    have facts := facts roomSmall sum moved
    have fits : Fits d.step := by
      unfold Fits Price.step
      rw [← facts.1]
      exact UInt64.toNat_lt _
    have stepIs := UInt64.toNat_inj.mp (facts.1.trans (ofNat_toNat' fits).symm)
    erw [stepIs] at rest
    obtain ⟨⟨a, b, c, e⟩, rfl⟩ := (sides d lim fits _ facts.2 _ _ r).mp
      (by simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at rest ⊢; exact rest)
    exact ⟨⟨later, priced.1, priced.2, spent, notional, fits, a, b, c, e⟩, rfl⟩
  · rintro ⟨⟨later, positive, most, budget, notional, fits, longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
    have moved := movedFits most
    obtain ⟨roomSmall, sum⟩ := roomFits budget most
    have facts := facts roomSmall sum moved
    have qSmall : (max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) /
        POS_SCALE.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt notional (by decide)
    rw [← largest] at qSmall notional
    have budgetOk := (budget_iff d later _).mpr ⟨budget, rfl⟩
    refine ⟨(), decide_eq_true later, (), price.mpr ⟨positive, most⟩, _, budgetOk,
      _, (times_ok _ _ _ _).mpr ⟨by rw [ofNat_toNat' (diff_lt d)]; exact moved, rfl⟩,
      _, (ceil_ok _ _ _ _).mpr ⟨scale, qSmall, rfl⟩, (),
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (ofNat_toNat' qSmall)) notional)),
      _, (due_ok d lim _).mpr rfl, UInt64.ofNat d.charged, ?_⟩
    erw [funding_word d lim roomSmall]
    refine ⟨(charged_ok d lim roomSmall _).mpr rfl, ?_⟩
    erw [shortsPay_eq d lim, left_word d lim]
    have stepIs := UInt64.toNat_inj.mp (facts.1.trans (ofNat_toNat' fits).symm)
    erw [stepIs]
    have done := (sides d lim fits _ facts.2 (UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat)
      ((Proofs.NewMoney.of d.mkt.before).rolled (hourOf d.c)) _).mpr
      ⟨⟨longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at done ⊢
    exact done

end Percolator.Core.Audit.Cranks
