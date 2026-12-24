import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Program

/-! # Proofs of `Percolator.Core.Audit.Cranks`: Op 4 -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl
open Percolator.Core.Impl.NewPrice

/-- What Op 4 reads. -/
def priceSeen (d : Price) : Impl.NewPrice.Seen :=
  let m := d.mkt.before
  ⟨d.new, d.side, byteArrayReadU64 d.ix 10, m.lastOracleSlot, m.markPrice, m.maxMoveBps, m.fundingCfg,
    m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.kLong, m.kShort, m.remLong, m.remShort, m.premiumEwma⟩

/-- The arithmetic of `Allowed`. -/
def Price.Calc (d : Price) : Prop :=
  let m := d.mkt.before
  m.lastOracleSlot < d.c.slot ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧
  (if d.empty then d.side = 0 ∧ d.funding = 0
   else Fits d.budget ∧ d.diff ≤ d.budget ∧
     (if m.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
      else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
        d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) ∧
  (max m.oiLong.toNat m.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
    MAX_MKT_NOTIONAL.toNat ∧
  Fits d.step ∧ 0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat

/-! ## The steps of the calculation -/

private theorem cond_eval {β : Type} (c : Bool) (a b : Scalar β) :
    (condScalar c a b).eval = if c then a.eval else b.eval := rfl

private theorem require_ok (b : Bool) (e : UInt64) (u : Unit) : (Scalar.require b e).eval = .ok u ↔ b = true :=
  Scalar.eval_ok_require

private theorem mulDiv_ok (a b d r : UInt64) : (Scalar.mulDiv a b d).eval = .ok r ↔
    d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and, ne_eq, not_false_eq_true]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h ⟨c.1, c.2.1⟩

private theorem ceil_ok (a b d r : UInt64) : (mulDivCeil a b d).eval = .ok r ↔
    d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r = UInt64.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and, ne_eq, not_false_eq_true]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h ⟨c.1, c.2.1⟩

private theorem times_ok (a b e r : UInt64) : (checkedMul a b e).eval = .ok r ↔
    a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h c.1

private theorem add_ok (a b r : UInt64) : (Scalar.add a b).eval = .ok r ↔
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h c.1

private theorem sub_ok (a b r : UInt64) : (Scalar.sub a b).eval = .ok r ↔ b.toNat ≤ a.toNat ∧ r = a - b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, UInt64.le_iff_toNat_le.mp h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h (UInt64.le_iff_toNat_le.mpr c.1)

private theorem ofNat_toNat' {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem diff_lt (d : Price) : d.diff < 2 ^ 64 := by
  have a := UInt64.toNat_lt d.new
  have b := UInt64.toNat_lt d.mkt.before.markPrice
  unfold Price.diff
  omega

theorem empty_iff (d : Price) : (priceSeen d).empty = true ↔ d.empty := by
  simp only [Impl.NewPrice.Seen.empty, priceSeen, Price.empty, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- A side byte and a funding word that are 0. -/
private theorem noFunding (d : Price) :
    ((priceSeen d).side == 0 && (priceSeen d).funding == 0) = true ↔ d.side = 0 ∧ d.funding = 0 := by
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  refine and_congr Iff.rfl ?_
  show byteArrayReadU64 d.ix 10 = 0 ↔ (byteArrayReadU64 d.ix 10).toNat = 0
  exact UInt64.toNat_inj.symm

/-- The price change in index units, as a word. -/
private theorem movedNat (d : Price) (small : d.diff * K_SCALE.toNat < 2 ^ 64) :
    (UInt64.ofNat d.diff * K_SCALE).toNat = d.diff * K_SCALE.toNat := by
  rw [UInt64.toNat_mul, ofNat_toNat' (diff_lt d)]
  exact Nat.mod_eq_of_lt small

/-- What the move left of the budget, in index units. -/
private theorem leftIs (d : Price) (small : Fits d.budget) (within : d.diff ≤ d.budget)
    (room : d.budget * K_SCALE.toNat < 2 ^ 64) :
    (UInt64.ofNat d.budget * K_SCALE - UInt64.ofNat d.diff * K_SCALE).toNat = (d.budget - d.diff) * K_SCALE.toNat := by
  have le : d.diff * K_SCALE.toNat ≤ d.budget * K_SCALE.toNat := Nat.mul_le_mul_right _ within
  have moved := movedNat d (Nat.lt_of_le_of_lt le room)
  have most : (UInt64.ofNat d.budget * K_SCALE).toNat = d.budget * K_SCALE.toNat := by
    rw [UInt64.toNat_mul, ofNat_toNat' small]
    exact Nat.mod_eq_of_lt room
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [moved, most]; exact le)), moved, most,
    Nat.sub_mul]

/-- The handler's budget check is the one of the text. -/
theorem budget_iff (d : Price) (later : d.mkt.before.lastOracleSlot < d.c.slot) (u : Unit) :
    (Impl.NewPrice.withinBudget (priceSeen d) d.c.slot (UInt64.ofNat d.diff)).eval = .ok u ↔
      (if d.empty then d.side = 0 ∧ d.funding = 0
       else Fits d.budget ∧ d.diff ≤ d.budget ∧
         (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
          else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
            d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) := by
  have later' := UInt64.lt_iff_toNat_lt.mp later
  have passed : (d.c.slot - d.mkt.before.lastOracleSlot).toNat = d.dt := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later)]
    rfl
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
  rw [cond_eval]
  by_cases nothing : d.empty
  · rw [ite_eq_left ((empty_iff d).mpr nothing), ite_eq_left nothing, require_ok, noFunding]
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
  simp only [Scalar.eval_ok_bind, require_ok, decide_eq_true_eq]
  have ten : (SLOTS_PER_8H * 10).toNat = SLOTS_PER_8H.toNat * 10 := by decide
  have counted : (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
        then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10).toNat =
      min d.dt (SLOTS_PER_8H.toNat * 10) := by
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, passed, ten] at h
    · rw [passed]
      omega
    · rw [ten]
      omega
  have scale : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
  have rate : ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  have scaled : (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
        (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
          then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10) * K_SCALE).toNat =
      ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min d.dt (SLOTS_PER_8H.toNat * 10) *
        K_SCALE.toNat := by
    have most : min d.dt (SLOTS_PER_8H.toNat * 10) ≤ 720000 := Nat.min_le_right _ _
    have first : ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 ≤ 6553500 := by omega
    have one : (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100).toNat =
        ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt (show _ * 100 < 2 ^ 64 by omega)
    have both := Nat.mul_le_mul first most
    have two : (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
          (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
            then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10)).toNat =
        ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min d.dt (SLOTS_PER_8H.toNat * 10) := by
      rw [UInt64.toNat_mul, one, counted]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt both (by decide))
    have ten' : K_SCALE.toNat = 10000 := rfl
    rw [UInt64.toNat_mul, two, ten']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 10000 both) (by decide))
  have cap : d.mkt.before.markPrice.toNat *
      (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
        (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
          then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10) * K_SCALE).toNat /
      (POS_SCALE * SLOTS_PER_8H).toNat = d.fundingCap := by
    rw [scaled, scale]
    rfl
  have nonzero : POS_SCALE * SLOTS_PER_8H ≠ 0 := by decide
  have capIs : ∀ r, (Scalar.mulDiv d.mkt.before.markPrice
      (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
        (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
          then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10) * K_SCALE)
      (POS_SCALE * SLOTS_PER_8H)).eval =
        .ok r ↔ Fits d.fundingCap ∧ r = UInt64.ofNat d.fundingCap := fun r => by
    rw [mulDiv_ok, cap]
    exact ⟨fun h => h.2, fun h => ⟨nonzero, h⟩⟩
  constructor
  · rintro ⟨b, got, _, within, rest⟩
    obtain ⟨small, rfl⟩ := (budgetIs b).mp got
    have value : (UInt64.ofNat d.budget).toNat = d.budget := ofNat_toNat' small
    rw [UInt64.le_iff_toNat_le, fits, value] at within
    refine ⟨small, within, ?_⟩
    rw [cond_eval] at rest
    by_cases none : d.mkt.before.fundingCfg = 0
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact none), require_ok] at rest
      rw [ite_eq_left none]
      exact (noFunding d).mp rest
    rw [ite_eq_right (by rw [beq_iff_eq]; exact none)] at rest
    rw [ite_eq_right none]
    simp only [Scalar.eval_ok_bind, require_ok, Bool.and_eq_true] at rest
    obtain ⟨_, times, c, got, side, most⟩ := rest
    obtain ⟨roomSmall, rfl⟩ := (times_ok _ _ _ _).mp times
    rw [value] at roomSmall
    have left := leftIs d small within roomSmall
    obtain ⟨capSmall, rfl⟩ := (capIs c).mp got
    have capValue : (UInt64.ofNat d.fundingCap).toNat = d.fundingCap := ofNat_toNat' capSmall
    refine ⟨UInt8.le_iff_toNat_le.mp (of_decide_eq_true side), roomSmall, capSmall, ?_⟩
    have most' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true most)
    change d.funding ≤ _ at most'
    split at most' <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, capValue, left] at h
    · rw [capValue] at most'
      omega
    · rw [left] at most'
      omega
  · rintro ⟨small, within, rest⟩
    have value : (UInt64.ofNat d.budget).toNat = d.budget := ofNat_toNat' small
    refine ⟨_, (budgetIs _).mpr ⟨small, rfl⟩, (), by rw [UInt64.le_iff_toNat_le, fits, value]; exact within, ?_⟩
    rw [cond_eval]
    by_cases none : d.mkt.before.fundingCfg = 0
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact none), require_ok]
      rw [ite_eq_left none] at rest
      exact (noFunding d).mpr rest
    rw [ite_eq_right (by rw [beq_iff_eq]; exact none)]
    rw [ite_eq_right none] at rest
    obtain ⟨side, roomSmall, capSmall, most⟩ := rest
    have left := leftIs d small within roomSmall
    have capValue : (UInt64.ofNat d.fundingCap).toNat = d.fundingCap := ofNat_toNat' capSmall
    simp only [Scalar.eval_ok_bind, require_ok, Bool.and_eq_true]
    refine ⟨_, (times_ok _ _ _ _).mpr ⟨by rw [value]; exact roomSmall, rfl⟩,
      _, (capIs _).mpr ⟨capSmall, rfl⟩, decide_eq_true (UInt8.le_iff_toNat_le.mpr side), decide_eq_true ?_⟩
    rw [UInt64.le_iff_toNat_le]
    change d.funding ≤ _
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, capValue, left] at h
    · rw [capValue]
      omega
    · rw [left]
      omega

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
private theorem quotient {t : Int} {u : Nat} {q : Int} {r : Nat} (pos : 0 < u) (less : r < u)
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
      refine ⟨_, ⟨fun z => Nat.lt_irrefl 0 (by rw [z] at pos; exact pos), small, rfl⟩, _, ⟨by rw [word]; exact sum, rfl⟩, (), ?_, ?_⟩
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
      refine ⟨_, ⟨fun z => Nat.lt_irrefl 0 (by rw [z] at pos; exact pos), small, rfl⟩, _, ⟨by rw [word]; exact sum, rfl⟩, (), ?_, ?_⟩
      all_goals simp only [word]
      · rw [UInt64.le_iff_toNat_le, moved, room]
        omega
      · rw [index _ high (by omega), ← vWord]
        exact Prod.ext rfl (by rw [ofNatLeft])

/-- Which branch the handler takes, and the size of the step. -/
theorem gain_facts (d : Price) (small : d.diff * K_SCALE.toNat < 2 ^ 64)
    (room : d.funding + d.diff * K_SCALE.toNat < 2 ^ 64) :
    (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
        (UInt64.ofNat d.diff * K_SCALE) + byteArrayReadU64 d.ix 10
      else if (UInt64.ofNat d.diff * K_SCALE) ≥ byteArrayReadU64 d.ix 10 then
        (UInt64.ofNat d.diff * K_SCALE) - byteArrayReadU64 d.ix 10
      else byteArrayReadU64 d.ix 10 - (UInt64.ofNat d.diff * K_SCALE)).toNat = d.gain.natAbs ∧
    (if decide (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
          d.new ≥ d.mkt.before.markPrice
        else if d.new ≥ d.mkt.before.markPrice then (UInt64.ofNat d.diff * K_SCALE) ≥ byteArrayReadU64 d.ix 10
        else byteArrayReadU64 d.ix 10 > (UInt64.ofNat d.diff * K_SCALE)) = true
      then 0 ≤ d.gain else d.gain ≤ 0) := by
  have diff : (UInt64.ofNat d.diff * K_SCALE).toNat = d.diff * 10000 := movedNat d small
  have ten : K_SCALE.toNat = 10000 := rfl
  have funding : (byteArrayReadU64 d.ix 10).toNat = d.funding := rfl
  rw [ten] at small room
  have shorts : (d.side != 0) = !decide (d.side = 0) := by
    by_cases h : d.side = 0 <;> simp [h]
  have gain : d.gain = ((d.new.toNat : Int) - d.mkt.before.markPrice.toNat) * 10000 +
      (if d.side = 0 then -(d.funding : Int) else d.funding) := rfl
  have gap : d.diff = (d.new.toNat - d.mkt.before.markPrice.toNat) +
      (d.mkt.before.markPrice.toNat - d.new.toNat) := rfl
  have order : d.new ≥ d.mkt.before.markPrice ↔ d.mkt.before.markPrice.toNat ≤ d.new.toNat := UInt64.le_iff_toNat_le
  rw [shorts]
  by_cases up : d.new ≥ d.mkt.before.markPrice <;> by_cases pays : d.side = 0 <;>
    by_cases less : d.funding ≤ d.diff * 10000 <;>
    simp only [up, pays, decide_true, decide_false, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte,
      show (true == false) = false from rfl, show (false == true) = false from rfl, ge_iff_le,
      gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, diff, funding, decide_eq_true_eq] <;>
    rw [order] at up <;>
    (refine ⟨?_, ?_⟩
     · (try split) <;>
         (first
           | rw [UInt64.toNat_add, diff, funding, Nat.mod_eq_of_lt
              (show d.diff * 10000 + d.funding < 2 ^ 64 by rw [Nat.add_comm]; exact room)]
           | rw [UInt64.toNat_sub_of_le _ _ (show byteArrayReadU64 d.ix 10 ≤ UInt64.ofNat d.diff * K_SCALE by
                 rw [UInt64.le_iff_toNat_le, diff, funding]; omega), diff, funding]
           | rw [UInt64.toNat_sub_of_le _ _ (show UInt64.ofNat d.diff * K_SCALE ≤ byteArrayReadU64 d.ix 10 by
                 rw [UInt64.le_iff_toNat_le, diff, funding]; omega), diff, funding]) <;>
         rw [gain] <;> simp only [pays, ↓reduceIte] <;> omega
     · (try split) <;> rw [gain] <;> simp only [pays, ↓reduceIte] <;> omega)

theorem premium_eq (d : Price) (later : d.mkt.before.lastOracleSlot < d.c.slot) :
    oraclePremiumPure (priceSeen d).empty d.mkt.before.fundingCfg (d.c.slot - d.mkt.before.lastOracleSlot)
      d.mkt.before.premiumEwma = d.premium := by
  have passed : d.c.slot - d.mkt.before.lastOracleSlot = UInt64.ofNat d.dt := by
    refine UInt64.toNat_inj.mp ?_
    have top := UInt64.toNat_lt d.c.slot
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later), ofNat_toNat' (show d.dt < 2 ^ 64 by
      unfold Price.dt
      omega)]
    rfl
  have positive : UInt64.ofNat d.dt ≠ 0 := by
    rw [← passed]
    intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later)] at this
    have := UInt64.lt_iff_toNat_lt.mp later
    change _ = 0 at *
    omega
  have empty : (priceSeen d).empty = decide d.empty := by
    rw [Bool.eq_iff_iff, empty_iff, decide_eq_true_eq]
  unfold oraclePremiumPure Price.premium
  rw [passed, empty]
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, positive, or_false, ge_iff_le]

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
    (r : Impl.NewPrice.Moved) :
    let m := d.mkt.before
    (do
      let long ← Impl.NewPrice.side wins (UInt64.ofNat d.step) m.oiLong m.rawBasisLong m.kLong m.remLong
      let short ← Impl.NewPrice.side (!wins) (UInt64.ofNat d.step) m.oiShort m.rawBasisShort m.kShort m.remShort
      Pure.pure (⟨long.1, short.1, long.2, short.2, d.premium⟩ : Impl.NewPrice.Moved) : Scalar _).eval = .ok r ↔
    (0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat) ∧
      r = ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, UInt64.ofNat d.remLong.toNat,
        UInt64.ofNat d.remShort.toNat, d.premium⟩ := by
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
      (⟨a.1, b.1, a.2, b.2, d.premium⟩ : Impl.NewPrice.Moved) = r) ↔ _
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, _, ⟨c, e, rfl⟩, rfl⟩
    exact ⟨⟨a, c, b, e⟩, rfl⟩
  · rintro ⟨⟨a, c, b, e⟩, rfl⟩
    exact ⟨_, ⟨a, b, rfl⟩, _, ⟨c, e, rfl⟩, rfl⟩

theorem move_iff (d : Price) (r : Impl.NewPrice.Moved) :
    (Impl.NewPrice.move (priceSeen d) d.c.slot).eval = .ok r ↔
      d.Calc ∧ r = ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, UInt64.ofNat d.remLong.toNat,
        UInt64.ofNat d.remShort.toNat, d.premium⟩ := by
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
  -- funding and price change fit together
  have room : d.mkt.before.lastOracleSlot < d.c.slot → d.diff * K_SCALE.toNat < 2 ^ 64 →
      (if d.empty then d.side = 0 ∧ d.funding = 0
       else Fits d.budget ∧ d.diff ≤ d.budget ∧
         (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
          else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
            d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) →
      d.funding + d.diff * K_SCALE.toNat < 2 ^ 64 := fun _ moved h => by
    split at h
    · omega
    · obtain ⟨_, within, rest⟩ := h
      split at rest
      · omega
      · obtain ⟨-, small, -, most⟩ := rest
        unfold Fits at small
        have := Nat.le_trans most (Nat.min_le_right _ _)
        rw [Nat.sub_mul] at this
        have := Nat.mul_le_mul_right K_SCALE.toNat within
        omega
  -- and the price change alone does, whenever the step does
  have movedFits : d.mkt.before.lastOracleSlot < d.c.slot → Fits d.step →
      (if d.empty then d.side = 0 ∧ d.funding = 0
       else Fits d.budget ∧ d.diff ≤ d.budget ∧
         (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
          else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
            d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) →
      d.diff * K_SCALE.toNat < 2 ^ 64 := fun _ fits h => by
    have none : d.funding = 0 → d.diff * K_SCALE.toNat < 2 ^ 64 := fun zero => by
      have same : d.diff * K_SCALE.toNat = d.step := by
        have ten : K_SCALE.toNat = 10000 := rfl
        unfold Price.step Price.gain Price.diff
        rw [zero, ten]
        split <;> omega
      rw [same]
      exact fits
    split at h
    · exact none h.2
    · obtain ⟨_, within, rest⟩ := h
      split at rest
      · exact none rest.2
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ within) rest.2.1
  unfold Impl.NewPrice.move
  dsimp +zetaHave +instances only [priceSeen]
  simp only [Scalar.eval_ok_bind, require_ok, diffIs]
  unfold Price.Calc
  constructor
  · rintro ⟨_, later, _, priced, u, budget, m, times, q, ceil, _, notional, branch⟩
    have later := of_decide_eq_true later
    have budget := (budget_iff d later u).mp budget
    obtain ⟨moved, rfl⟩ := (times_ok _ _ _ _).mp times
    rw [ofNat_toNat' (diff_lt d)] at moved
    obtain ⟨_, qSmall, rfl⟩ := (ceil_ok _ _ _ _).mp ceil
    have notional := UInt64.le_iff_toNat_le.mp (of_decide_eq_true notional)
    rw [ofNat_toNat' qSmall] at notional
    replace notional : (max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) /
        POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat := by
      rw [← largest]
      exact notional
    have facts := gain_facts d moved (room later moved budget)
    have fits : Fits d.step := by
      unfold Fits Price.step
      rw [← facts.1]
      exact UInt64.toNat_lt _
    have stepIs : (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
          UInt64.ofNat d.diff * K_SCALE + byteArrayReadU64 d.ix 10
        else if UInt64.ofNat d.diff * K_SCALE ≥ byteArrayReadU64 d.ix 10 then
          UInt64.ofNat d.diff * K_SCALE - byteArrayReadU64 d.ix 10
        else byteArrayReadU64 d.ix 10 - UInt64.ofNat d.diff * K_SCALE) = UInt64.ofNat d.step := by
      refine UInt64.toNat_inj.mp ?_
      rw [ofNat_toNat' fits, facts.1]
      rfl
    erw [stepIs, premium_eq d later] at branch
    obtain ⟨⟨a, b, c, e⟩, rfl⟩ := (sides d fits _ facts.2 r).mp
      (by simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at branch ⊢; exact branch)
    exact ⟨⟨later, (price.mp priced).1, (price.mp priced).2, budget, notional, fits, a, b, c, e⟩, rfl⟩
  · rintro ⟨⟨later, positive, most, budget, notional, fits, longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
    have moved := movedFits later fits budget
    have facts := gain_facts d moved (room later moved budget)
    have qSmall : (max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) /
        POS_SCALE.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt notional (by decide)
    rw [← largest] at qSmall notional
    have budgetOk := (budget_iff d later ()).mpr budget
    refine ⟨(), decide_eq_true later, (), price.mpr ⟨positive, most⟩, (), budgetOk,
      _, (times_ok _ _ _ _).mpr ⟨by rw [ofNat_toNat' (diff_lt d)]; exact moved, rfl⟩,
      _, (ceil_ok _ _ _ _).mpr ⟨scale, qSmall, rfl⟩, (),
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (ofNat_toNat' qSmall)) notional)), ?_⟩
    have stepIs : (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
          UInt64.ofNat d.diff * K_SCALE + byteArrayReadU64 d.ix 10
        else if UInt64.ofNat d.diff * K_SCALE ≥ byteArrayReadU64 d.ix 10 then
          UInt64.ofNat d.diff * K_SCALE - byteArrayReadU64 d.ix 10
        else byteArrayReadU64 d.ix 10 - UInt64.ofNat d.diff * K_SCALE) = UInt64.ofNat d.step := by
      refine UInt64.toNat_inj.mp ?_
      rw [ofNat_toNat' fits, facts.1]
      rfl
    erw [stepIs, premium_eq d later]
    have done := (sides d fits _ facts.2 _).mpr ⟨⟨longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at done ⊢
    exact done

/-! ## Op 4: the call -/

theorem priceEntry_eq : priceEntry =
    exactly Impl.NewPrice.Oracle.count (Handler.entry newPrice LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_price : Attempt.Routes Percolator.Core.program IxOp.updateOracle
    (exactly Impl.NewPrice.Oracle.count (Handler.entry newPrice LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  priceEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem price_safe (now : UInt64) : (newPrice now).toUpdateN.Safe := by
  refine (newPrice now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Market.set_fits _ _ (by decide)

theorem price_bounded (now : UInt64) : (newPrice now).toUpdateN.Bounded := by
  refine (newPrice now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [newPrice, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct Impl.NewPrice.Oracle.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [newPrice]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.NewPrice.Oracle.mkt).data.size).toNat
         rw [held]
         decide)
      | exact Nat.le_trans (show _ ≤ UInt64.toNat 18 by decide) (by assumption)

private theorem price_reads (d : Price) (v : Impl.NewPrice.Seen)
    (read : (newPrice d.c.slot).read.eval d.inputs = .ok v) :
    (UInt64.ofNat d.ix.size = 18 ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.before.oracleAuth = d.oracle.key) ∧
      v = priceSeen d := by
  simp only [newPrice] at read
  reads_ok [Rec.Market.q.status, Rec.Market.q.oracleAuth, Rec.Market.q.lastOracleSlot, Rec.Market.q.markPrice,
    Rec.Market.q.maxMoveBps, Rec.Market.q.fundingCfg, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.kLong, Rec.Market.q.kShort,
    Rec.Market.q.remLong, Rec.Market.q.remShort, Rec.Market.q.premiumEwma, Query.arg] at read
  obtain ⟨len, status, auth, _, _, _, value⟩ := read
  exact ⟨⟨len, status, auth⟩, value.symm⟩

private theorem price_reads_ok (d : Price) (len : UInt64.ofNat d.ix.size = 18)
    (status : d.mkt.before.status = STATUS_ACTIVE) (auth : d.mkt.before.oracleAuth = d.oracle.key) :
    (newPrice d.c.slot).read.eval d.inputs = .ok (priceSeen d) := by
  simp only [newPrice]
  reads_ok [Rec.Market.q.status, Rec.Market.q.oracleAuth, Rec.Market.q.lastOracleSlot, Rec.Market.q.markPrice,
    Rec.Market.q.maxMoveBps, Rec.Market.q.fundingCfg, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.kLong, Rec.Market.q.kShort,
    Rec.Market.q.remLong, Rec.Market.q.remShort, Rec.Market.q.premiumEwma, Query.arg]
  exact ⟨len, status, auth, (), (), (), rfl⟩

private theorem price_meets_iff (d : Price) : d.Meets (newPrice d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧ ((d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.oracle.signed) ∧
    (UInt64.ofNat d.ix.size = 18 ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.before.oracleAuth = d.oracle.key) ∧
    d.Calc := by
  have specs : (∀ p ∈ (newPrice d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.oracle.signed := by
    spec_facts [newPrice, Rec.Market.account, Rec.Market.accountOf]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨checks, value⟩ := price_reads d v read
    rw [value] at done
    exact ⟨count, distinct, specs.mp sat, checks, ((move_iff d w).mp done).1⟩
  · rintro ⟨count, distinct, sat, ⟨len, status, auth⟩, calc_⟩
    exact ⟨count, distinct, specs.mpr sat, _, _, price_reads_ok d len status auth, (move_iff d _).mpr ⟨calc_, rfl⟩⟩

theorem price_met (d : Price) (ok : d.ok) : d.Meets (newPrice d.c.slot) :=
  d.met_routed newPrice routes_price (price_safe _) (price_bounded _) ok

theorem price_works : Price.Works := by
  intro d
  constructor
  · intro ok
    obtain ⟨count, distinct, ⟨⟨writable, record⟩, signed⟩, ⟨len, status, auth⟩, calc_⟩ :=
      (price_meets_iff d).mp (price_met d ok)
    exact ⟨count, distinct, (d.ix_size_iff 18 (by decide)).mp len, writable, signed, record, status, auth, calc_⟩
  · intro ⟨count, distinct, size, writable, signed, record, status, auth, calc_⟩
    refine d.meets_routed newPrice routes_price (price_safe _) (price_bounded _) (fun _ _ _ => rfl)
      (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 18 ≤ d.ix.size by rw [size]; decide) ?_
    exact (price_meets_iff d).mpr ⟨count, distinct, ⟨⟨writable, record⟩, signed⟩,
      ⟨(d.ix_size_iff 18 (by decide)).mpr size, status, auth⟩, calc_⟩

theorem price_effect : Price.Effect := by
  intro d ok
  have met := price_met d ok
  obtain ⟨_, _, ⟨⟨_, record⟩, _⟩, _, calc_⟩ := (price_meets_iff d).mp met
  have ran := d.ran_routed routes_price ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, computed, _, _, wrote⟩ := Handler.ran_quiet newPrice (price_safe _)
    (price_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 2 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.NewPrice.Oracle.mkt =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key Impl.NewPrice.Oracle.mkt := key _
  have value : v = priceSeen d := (price_reads d v read).2
  subst value
  have moved := ((move_iff d w).mp computed).2
  obtain ⟨live, owned, size, marker⟩ := record
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq size.symm
  have listed : (d.key Impl.NewPrice.Oracle.mkt, (Rec.Market.set [.kLong w.kLong, .kShort w.kShort,
      .remLong w.remLong, .remShort w.remShort, .premiumEwma w.premium, .markPrice d.new,
      .lastOracleSlot d.c.slot]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key
          ((newPrice d.c.slot).targets i),
         ((newPrice d.c.slot).fields i (priceSeen d) d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes
  have newData := (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.mkt.after = { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat,
      remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [show d.mkt.new.data = _ from newData, Rec.Market.readBytes_set d.mkt.old.data _ big, moved]
    rfl
  refine ⟨after, d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change d.mkt.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [show d.mkt.new.data = _ from newData, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [show d.mkt.new.data = _ from newData]
    exact Rec.Market.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.NewPrice.Oracle.mkt]
    rw [target]
    exact List.mem_singleton.mpr rfl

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
  intro d e ok ok' opposite m n a long short ⟨oiL, oiS, rawL, rawS, kL, kS, remL, remS⟩
  have allowed := (price_works d).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  have now := (price_effect d ok).1
  have now' := (price_effect e ok').1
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

theorem price_money (d : Price) (ok : d.ok) (dex vault : Pubkey) :
    MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after := by
  obtain ⟨after, _, record, only⟩ := price_effect d ok
  obtain ⟨_, _, ⟨⟨_, old⟩, _⟩, _, _⟩ := (price_meets_iff d).mp (price_met d ok)
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat,
      remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } := after
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine Resolve.balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · have same := congrArg Rec.Market.dex changed
    exact same
  · have key := congrArg Rec.Market.oracleAuth changed
    exact congrArg Pubkey.w2 key
  · simp only [changed]
    rfl

/-- The remembered premium stays where it was, or between there and neutral. -/
theorem premium_near (d : Price)
    (low : PREM_ZERO.toNat ≤ d.mkt.before.premiumEwma.toNat + PREM_FULL.toNat)
    (high : d.mkt.before.premiumEwma.toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat) :
    PREM_ZERO.toNat ≤ d.premium.toNat + PREM_FULL.toNat ∧ d.premium.toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat := by
  have neutral : PREM_ZERO.toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat ∧
      PREM_ZERO.toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat :=
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have zero : PREM_ZERO.toNat = 4611686018427387904 := rfl
  have full : PREM_FULL.toNat = 1000000000000 := rfl
  unfold Price.premium
  dsimp only
  split
  · exact neutral
  split
  · exact ⟨low, high⟩
  split
  · exact neutral
  rename_i fresh
  have less : UInt64.ofNat d.dt < (d.mkt.before.fundingCfg >>> 48) &&& 0xFFFF := by
    rw [UInt64.lt_iff_toNat_lt]
    have := mt UInt64.le_iff_toNat_le.mpr (fun h => fresh (.inl h))
    omega
  have slots : ((d.mkt.before.fundingCfg >>> 48) &&& 0xFFFF).toNat ≤ 65535 := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  generalize ((d.mkt.before.fundingCfg >>> 48) &&& 0xFFFF) = n at less slots ⊢
  have left : (n - UInt64.ofNat d.dt).toNat ≤ n.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt less)]
    exact Nat.sub_le _ _
  generalize n - UInt64.ofNat d.dt = k at left ⊢
  have shrink : ∀ x : UInt64, x.toNat ≤ PREM_FULL.toNat → (x * k / n).toNat ≤ x.toNat := fun x small => by
    have product : x.toNat * k.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul small (Nat.le_trans left slots)) (by decide)
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt product]
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm n.toNat]
      exact Nat.mul_le_mul_left _ left)
  split <;> rename_i side
  · have side' := UInt64.le_iff_toNat_le.mp side
    have gap : (d.mkt.before.premiumEwma - PREM_ZERO).toNat = d.mkt.before.premiumEwma.toNat - PREM_ZERO.toNat :=
      UInt64.toNat_sub_of_le _ _ side
    have new := shrink (d.mkt.before.premiumEwma - PREM_ZERO) (by omega)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
    omega
  · have side' : d.mkt.before.premiumEwma.toNat < PREM_ZERO.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr side
      omega
    have under : d.mkt.before.premiumEwma ≤ PREM_ZERO := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt side')
    have gap : (PREM_ZERO - d.mkt.before.premiumEwma).toNat = PREM_ZERO.toNat - d.mkt.before.premiumEwma.toNat :=
      UInt64.toNat_sub_of_le _ _ under
    have new := shrink (PREM_ZERO - d.mkt.before.premiumEwma) (by omega)
    have fit : PREM_ZERO - d.mkt.before.premiumEwma |> fun x => x * k / n ≤ PREM_ZERO :=
      UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ fit]
    omega

theorem price_sane (d : Price) (ok : d.ok) (dex : Pubkey) (sane : Positions.Sane d.c d.pid dex) :
    Positions.Sane d.after d.pid dex := by
  obtain ⟨_, _, ⟨⟨_, record⟩, _⟩, _, calc_⟩ := (price_meets_iff d).mp (price_met d ok)
  obtain ⟨_, positive, most, _, notional, _⟩ := calc_
  obtain ⟨after, _, record', only⟩ := price_effect d ok
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat,
      remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } := after
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
    record'.2.1.trans record.2.1.symm
  have new : marketAt d.after d.mkt.key = { marketAt d.c d.mkt.key with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat,
      remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } := by
    exact now
  have same : MarketOf d.after d.pid dex d.mkt.key ↔ MarketOf d.c d.pid dex d.mkt.key := by
    unfold MarketOf
    rw [new, owner, size', size, marker]
  refine sane_market (m := d.mkt.key) sane size (.inl size')
    (fun k ne => .inl (d.after_of_onlyChanges ok only (by simpa using ne))) same.mp (fun h => ?_)
  have limits := sane.2.2.1 _ h
  refine ⟨same.mpr h, record'.1, ?_⟩
  rw [new]
  refine ⟨rfl, rfl, rfl, rfl, rfl, id, ?_⟩
  obtain ⟨a, b, c, e, f, g, i, _, k, l, m, n, o, p, _, lo, hi, _, lent, share⟩ := limits
  have near := premium_near d lo hi
  refine ⟨a, b, c, e, f, g, i, ?_, k, l, m, n, o, p, most, near.1, near.2, fun z => ?_, lent, share⟩
  · have scale : POS_SCALE.toNat = 1000000 := rfl
    change max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat ≤ _
    rw [scale] at notional ⊢
    omega
  · have zero : d.new = 0 := z
    rw [zero] at positive
    exact absurd positive (by decide)

end Percolator.Core.Audit.Cranks
