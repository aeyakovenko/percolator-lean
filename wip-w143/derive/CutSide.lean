import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Cranks
import Percolator.Core.Proofs.HistoryOps
/-! The cut side: the old theorems of TypedAdlSafety, and those of AbstractCensorshipBounds about a cut side, from the
sentences of the new pages: 4d, `Price.Works`, `Price.Effect`, the margin `marginNeeded` and `Limits` in `Sane`.

Old theorems of TypedAdlSafety. A name without a file is in this one, `X.y` is in `X.lean`.
- winnerGainK_toNat: up_same
- winnerGainK_core_refines: up_same (the program's own formula, `Price.Effect`)
- five_step_cumulative_move_bound: five_updates
- reduced_adl_five_move_keeper_firewall_unconditional: five_updates
- reduced_adl_five_move_keeper_firewall_zero_hHead: five_updates
- effQtyCeil_covers_true_notional: covers_true_notional
- effQtyCeil_core_refines: helper: used only by effQtyCeil_core_covers_true_notional
- effQtyCeil_core_covers_true_notional: contracts_same, covers_true_notional
- raw_le_thousand_oi_of_adl_min: least_ratio
- rawB_le_thousand_eff: units_le
- gain_le_loss_le_gain_add_one: rounding
- applySidePay_usd_roundtrip_bleed_bound: rounding_cost
-/
set_option autoImplicit false
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Cranks
open Percolator.Core.Audit.PortfolioText (resultOf)
namespace DeriveCutSide

/-! ### Old definitions, copied from main -/
def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d
def effQtyCeilNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else ceilDivN (rawB * oi) raw
def winnerGainKNat (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
def loserLossKNat (oiL rL dK : Nat) : Nat := if rL = 0 then dK else ceilDivN (oiL * dK) rL
def adlDustN (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginReqN (eff p bps : Nat) : Nat :=
  if eff = 0 then 0 else ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat
def marginWithAdlFloorN (eff oi raw p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps + adlDustN eff oi raw) floor

/-! ### The new words are the old ones -/
theorem divUp_eq {a d : Nat} (h : 0 < d) : divUp a d = ceilDivN a d := by
  unfold divUp ceilDivN
  split
  · next z =>
    obtain rfl : a = 0 := by omega
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · rfl
theorem up_ge {a d : Nat} (h : 0 < d) : a ≤ ceilDivN a d * d := by
  have := Nat.lt_div_mul_add (a := a + d - 1) h
  unfold ceilDivN
  omega
theorem up_le {a d : Nat} : ceilDivN a d * d ≤ a + d - 1 := Nat.div_mul_le_self _ _

theorem contracts_same (l : Rec.Leg) (m : Rec.Market) :
    contractsUp l m = effQtyCeilNat l.rawBasis.toNat (sideContracts l m).toNat (sideUnits l m).toNat := by
  unfold contractsUp effQtyCeilNat
  dsimp only
  split
  · rfl
  · rw [divUp_eq (by omega)]
theorem up_same (d : Price) (oi raw : UInt64) : d.up oi raw = winnerGainKNat oi.toNat raw.toNat d.step := by
  simp only [Price.up, winnerGainKNat, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero]
theorem down_same (d : Price) (oi raw : UInt64) : d.down oi raw = loserLossKNat oi.toNat raw.toNat d.step := by
  simp only [Price.down, loserLossKNat, ceilDivN, ← UInt64.toNat_inj, UInt64.toNat_zero]
/-- `effQtyCeil_covers_true_notional`. -/
theorem covers_true_notional (l : Rec.Leg) (m : Rec.Market) (some : 0 < (sideUnits l m).toNat)
    (cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat) :
    l.rawBasis.toNat * (sideContracts l m).toNat ≤ contractsUp l m * (sideUnits l m).toNat := by
  rw [contracts_same]
  unfold effQtyCeilNat
  rw [ite_eq_right (by omega)]
  split
  · next h => rw [Nat.le_antisymm h cut]; exact Nat.le_refl _
  · exact up_ge some
/-- The new margin is the old one with the cushion. If no contract is left on the side, the new one is still `minMm`. -/
theorem margin_same (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) (worth : 0 < contractsUp l m) :
    marginNeeded l m bps = marginWithAdlFloorN (contractsUp l m) (sideContracts l m).toNat (sideUnits l m).toNat
      m.markPrice.toNat bps.toNat m.minMm.toNat := by
  have some : (sideUnits l m).toNat ≠ 0 := by
    intro z
    simp [contractsUp, z] at worth
  have basis : l.rawBasis ≠ 0 := by
    intro z
    have : contractsUp l m = 0 := by simp [contractsUp, z, divUp]
    omega
  unfold marginNeeded marginWithAdlFloorN marginReqN adlDustN
  simp only [ite_eq_right basis, ite_eq_right (Nat.ne_of_gt worth), UInt64.le_iff_toNat_le]
  rw [divUp_eq (by decide : 0 < POS_SCALE.toNat), divUp_eq (by decide : 0 < BPS_DEN.toNat),
    divUp_eq (by decide : 0 < 2_000_000)]
  have cushion : (if (sideUnits l m).toNat ≤ (sideContracts l m).toNat then 0 else
        ceilDivN (contractsUp l m) 2_000_000) =
      if (sideUnits l m).toNat = 0 ∨ (sideUnits l m).toNat ≤ (sideContracts l m).toNat ∨ contractsUp l m = 0 then 0
        else (contractsUp l m - 1) / 2_000_000 + 1 := by
    by_cases whole : (sideUnits l m).toNat ≤ (sideContracts l m).toNat
    · simp [whole]
    · rw [ite_eq_right whole, ite_eq_right (by omega)]
      unfold ceilDivN
      omega
  rw [cushion]

/-! ### A unit is worth at least a thousandth of a contract -/
/-- `raw_le_thousand_oi_of_adl_min`, the other way round: the program's limit gives the old least ratio. -/
theorem least_ratio (m : Rec.Market) (limits : Limits m) (active : m.status = STATUS_ACTIVE) :
    (0 < m.oiLong.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * m.oiLong.toNat / m.rawBasisLong.toNat) ∧
    (0 < m.oiShort.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * m.oiShort.toNat / m.rawBasisShort.toNat) := by
  obtain ⟨-, -, -, long, short, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kept, -⟩ := limits
  obtain ⟨a, b⟩ := kept active
  have one : ADL_ONE.toNat = 1000000000 := rfl
  have min : ADL_MIN.toNat = 1000000 := rfl
  rw [UInt64.le_iff_toNat_le] at long short
  unfold ShareKept UNITS_PER_CONTRACT at a b
  constructor
  · intro some
    rw [Nat.le_div_iff_mul_le (by omega), one, min]
    omega
  · intro some
    rw [Nat.le_div_iff_mul_le (by omega), one, min]
    omega
/-- `postAdl_open_preserves_adl_min` and `postAdl_close_preserves_adl_min` say that ONE trade keeps the least ratio.
Here it holds after every history, for every active market. That a trade or a closing takes no contract from the others, in a
market that winds down too, is in `Shares.lean`. -/
theorem least_ratio_ever (sane : StaysSane) (dep : LeanSVM.Verify.Deployment) (c : LeanSVM.Verify.Chain)
    (dex k : LeanSVM.Verify.Pubkey) (reached : LeanSVM.Verify.Reached Percolator.Core.program dep c)
    (isDex : DexOf c dep.progId dex) (isMarket : MarketOf c dep.progId dex k)
    (active : (marketAt c k).status = STATUS_ACTIVE) : let m := marketAt c k
    (0 < m.oiLong.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * m.oiLong.toNat / m.rawBasisLong.toNat) ∧
    (0 < m.oiShort.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * m.oiShort.toNat / m.rawBasisShort.toNat) :=
  least_ratio _ ((sane dep c dex reached isDex).1.2.2.1 k isMarket) active
/-- `rawB_le_thousand_eff`. -/
theorem units_le (l : Rec.Leg) (m : Rec.Market) (some : 0 < (sideUnits l m).toNat)
    (cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat)
    (ratio : (sideUnits l m).toNat ≤ 1000 * (sideContracts l m).toNat) :
    l.rawBasis.toNat ≤ 1000 * contractsUp l m := by
  refine Nat.le_of_mul_le_mul_right ?_ some
  calc l.rawBasis.toNat * (sideUnits l m).toNat
      ≤ l.rawBasis.toNat * (1000 * (sideContracts l m).toNat) := Nat.mul_le_mul_left _ ratio
    _ = 1000 * (l.rawBasis.toNat * (sideContracts l m).toNat) := Nat.mul_left_comm ..
    _ ≤ 1000 * (contractsUp l m * (sideUnits l m).toNat) := Nat.mul_le_mul_left _ (covers_true_notional l m some cut)
    _ = 1000 * contractsUp l m * (sideUnits l m).toNat := (Nat.mul_assoc ..).symm

/-! ### What the rounding costs -/
/-- `gain_le_loss_le_gain_add_one`. -/
theorem rounding (d : Price) (oi raw : UInt64) (some : 0 < raw.toNat) (cut : oi.toNat ≤ raw.toNat) :
    d.up oi raw ≤ d.down oi raw ∧ d.down oi raw ≤ d.up oi raw + 1 := by
  rw [up_same, down_same]
  unfold winnerGainKNat loserLossKNat
  rw [ite_eq_right (by omega : ¬ raw.toNat = 0)]
  split
  · next h =>
    have same : oi.toNat = raw.toNat := by omega
    have : ceilDivN (oi.toNat * d.step) raw.toNat = d.step := by
      unfold ceilDivN
      rw [same, Nat.add_sub_assoc some, Nat.mul_add_div some, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega
  · have low := Nat.div_mul_le_self (oi.toNat * d.step) raw.toNat
    have high := Nat.lt_div_mul_add (a := oi.toNat * d.step) some
    refine ⟨Nat.div_le_div_right (by omega), ?_⟩
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul some).mpr ?_)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    omega
/-- `applySidePay_usd_roundtrip_bleed_bound` and `active_funding_overcharge_bounded`: per update the rounding takes at
most one unit of index from every unit, less than a ten millionth of a contract. -/
theorem rounding_cost (d : Price) (l : Rec.Leg) (m : Rec.Market) (some : 0 < (sideUnits l m).toNat)
    (cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat)
    (ratio : (sideUnits l m).toNat ≤ 1000 * (sideContracts l m).toNat) :
    let over := d.down (sideContracts l m) (sideUnits l m) - d.up (sideContracts l m) (sideUnits l m)
    l.rawBasis.toNat * over ≤ l.rawBasis.toNat ∧ l.rawBasis.toNat * over ≤ 1000 * contractsUp l m ∧
    l.rawBasis.toNat * over / (POS_SCALE.toNat * K_SCALE.toNat) ≤ contractsUp l m / 10000000 := by
  intro over
  have one : over ≤ 1 := by have := rounding d _ _ some cut; omega
  have a : l.rawBasis.toNat * over ≤ l.rawBasis.toNat := by simpa using Nat.mul_le_mul_left l.rawBasis.toNat one
  have b := units_le l m some cut ratio
  have scale : POS_SCALE.toNat * K_SCALE.toNat = 10000000000 := rfl
  exact ⟨a, by omega, by rw [scale]; omega⟩
/-- The last part of `active_funding_overcharge_bounded`: from a tenth of a cent on, the payer's index moves by at least
ten units, so the rounding is at most a tenth on top. -/
theorem small_in_proportion (d : Price) (oi raw : UInt64) (some : 0 < raw.toNat) (ratio : raw.toNat ≤ 1000 * oi.toNat)
    (moves : d.gain ≠ 0) : let exact := oi.toNat * d.step / raw.toNat
    10 * d.gain.natAbs ≤ exact ∧ 10 * d.down oi raw ≤ 11 * exact := by
  intro exact
  have ten : 10 * d.gain.natAbs ≤ exact := by
    refine (Nat.le_div_iff_mul_le some).mpr ?_
    refine Nat.le_trans (Nat.mul_le_mul_left _ ratio) (Nat.le_of_eq ?_)
    unfold Price.step
    rw [show K_SCALE.toNat = 10000 from rfl, show 10 * d.gain.natAbs * (1000 * oi.toNat) =
      oi.toNat * (d.gain.natAbs * (10 * 1000)) by ac_rfl]
  have up : d.down oi raw ≤ exact + 1 := by
    rw [down_same]
    unfold loserLossKNat ceilDivN
    rw [ite_eq_right (by omega)]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul some).mpr ?_)
    have := Nat.lt_div_mul_add (a := oi.toNat * d.step) some
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, exact]
    omega
  exact ⟨ten, by omega⟩

/-! ### Five updates, also on a cut side -/
/-- Updates of the price of one market, one after another. -/
inductive Updates : Rec.Market → Nat → Rec.Market → Prop
  | none (m) : Updates m 0 m
  | next {n m'} (d : Price) : d.ok → Updates d.mkt.after n m' → Updates d.mkt.before (n + 1) m'

theorem index_long (m : Rec.Market) (l : Rec.Leg) (h : l.side = SIDE_LONG) : index m l.side = m.kLong ∧
    sideContracts l m = m.oiLong ∧ sideUnits l m = m.rawBasisLong := by simp [index, sideContracts, sideUnits, h]
theorem index_short (m : Rec.Market) (l : Rec.Leg) (h : l.side ≠ SIDE_LONG) : index m l.side = m.kShort ∧
    sideContracts l m = m.oiShort ∧ sideUnits l m = m.rawBasisShort := by simp [index, sideContracts, sideUnits, h]

/-- One update takes from an index at most the move with the funding, in the share of the side, and one for rounding on
a cut side. -/
theorem one_update (works : Price.Works) (effect : Price.Effect) (d : Price) (ok : d.ok) (l : Rec.Leg)
    (worth : 0 < (sideContracts l d.mkt.before).toNat)
    (cut : (sideContracts l d.mkt.before).toNat ≤ (sideUnits l d.mkt.before).toNat) :
    let m := d.mkt.before; let m' := d.mkt.after
    let oi := (sideContracts l m).toNat; let raw := (sideUnits l m).toNat
    (sideContracts l m' = sideContracts l m ∧ sideUnits l m' = sideUnits l m ∧ m'.maxMoveBps = m.maxMoveBps) ∧
    ∃ now : Nat, now ≤ m.markPrice.toNat * m.maxMoveBps.toNat / 10000 ∧
      (m'.markPrice.toNat - m.markPrice.toNat) + (m.markPrice.toNat - m'.markPrice.toNat) ≤
        m.markPrice.toNat * m.maxMoveBps.toNat / 10000 ∧
      (((index m l.side).toNat : Int) - (index m' l.side).toNat) * (raw : Int) ≤
        ((oi * (now * 10000) + (if raw ≤ oi then 0 else raw) : Nat) : Int) := by
  intro m m' oi raw
  have wrote : m' = _ := (effect d ok).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, move, -, -, long0, short0, long, short⟩ := (works d).mp ok
  have held : ¬ d.empty := by
    rintro ⟨a, b, -, -⟩
    by_cases h : l.side = SIDE_LONG
    · rw [(index_long _ _ h).2.1, a] at worth; exact absurd worth (by decide)
    · rw [(index_short _ _ h).2.1, b] at worth; exact absurd worth (by decide)
  rw [ite_eq_right held] at move
  obtain ⟨-, near, fund⟩ := move
  have budget : d.budget ≤ m.markPrice.toNat * m.maxMoveBps.toNat / 10000 := by
    unfold Price.budget
    refine Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)
    change _ ≤ d.mkt.before.maxMoveBps.toNat
    split
    · exact Nat.div_le_self _ _
    · exact Nat.le_refl _
  have total : d.gain.natAbs ≤ d.budget := by
    have g : d.gain.natAbs ≤ d.diff + d.funding := by 
      unfold Price.gain Price.diff
      split
      · omega
      · omega
    split at fund
    · omega
    · have := Nat.min_le_right d.fundingCap (d.budget - d.diff)
      omega
  have ks : m'.kLong.toNat = d.kLong.toNat ∧ m'.kShort.toNat = d.kShort.toNat := by
    rw [wrote]
    exact ⟨Nat.mod_eq_of_lt long, Nat.mod_eq_of_lt short⟩
  have some : 0 < raw := Nat.lt_of_lt_of_le worth cut
  -- what the paying side pays
  have pays : ∀ oi raw : UInt64, 0 < raw.toNat → oi.toNat ≤ raw.toNat → d.down oi raw * raw.toNat ≤
      oi.toNat * (d.gain.natAbs * 10000) + (if raw.toNat ≤ oi.toNat then 0 else raw.toNat) := by
    intro oi raw some cut
    have eq := down_same d oi raw
    unfold loserLossKNat at eq
    rw [ite_eq_right (by omega)] at eq
    have le := up_le (a := oi.toNat * d.step) (d := raw.toNat)
    rw [← eq] at le
    have step : d.step = d.gain.natAbs * 10000 := rfl
    rw [← step]
    split
    · have same : oi.toNat = raw.toNat := by omega
      have up : d.down oi raw ≤ d.step := by
        have := rounding d oi raw some cut
        have whole : d.up oi raw = d.step := by rw [up_same, winnerGainKNat, ite_eq_left (by omega)]
        rw [eq]
        unfold ceilDivN
        rw [same, Nat.add_sub_assoc some, Nat.mul_add_div some, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        exact Nat.le_refl _
      rw [same, Nat.mul_comm raw.toNat, Nat.add_zero]
      exact Nat.mul_le_mul_right _ up
    · omega
  refine ⟨?_, d.gain.natAbs, by omega, ?_, ?_⟩
  · rw [wrote]; exact ⟨rfl, rfl, rfl⟩
  · have : m'.markPrice = d.new := by rw [wrote]
    rw [this]
    exact Nat.le_trans near budget
  · have gains : ∀ x : Int, x ≤ 0 → x * (raw : Int) ≤
        ((oi * (d.gain.natAbs * 10000) + (if raw ≤ oi then 0 else raw) : Nat) : Int) := fun x h =>
      Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    by_cases side : l.side = SIDE_LONG
    · obtain ⟨i, o, u⟩ := index_long m l side
      have i' := (index_long m' l side).1
      rw [i, i', ks.1]
      by_cases g : 0 ≤ d.gain
      · refine gains _ ?_
        have : d.kLong = m.kLong.toNat + (d.up m.oiLong m.rawBasisLong : Int) := by
          unfold Price.kLong; exact ite_eq_left g
        omega
      · have e : d.kLong = m.kLong.toNat - (d.down m.oiLong m.rawBasisLong : Int) := by
          unfold Price.kLong; exact ite_eq_right g
        have p := pays m.oiLong m.rawBasisLong (by rw [← u]; exact some) (by rw [← u, ← o]; exact cut)
        simp only [oi, raw]
        rw [o, u, show (m.kLong.toNat : Int) - d.kLong.toNat = d.down m.oiLong m.rawBasisLong by omega]
        exact Int.ofNat_le.mpr p
    · obtain ⟨i, o, u⟩ := index_short m l side
      have i' := (index_short m' l side).1
      rw [i, i', ks.2]
      by_cases g : 0 ≤ d.gain
      · have e : d.kShort = m.kShort.toNat - (d.down m.oiShort m.rawBasisShort : Int) := by
          unfold Price.kShort; exact ite_eq_left g
        have p := pays m.oiShort m.rawBasisShort (by rw [← u]; exact some) (by rw [← u, ← o]; exact cut)
        simp only [oi, raw]
        rw [o, u, show (m.kShort.toNat : Int) - d.kShort.toNat = d.down m.oiShort m.rawBasisShort by omega]
        exact Int.ofNat_le.mpr p
      · refine gains _ ?_
        have : d.kShort = m.kShort.toNat + (d.up m.oiShort m.rawBasisShort : Int) := by
          unfold Price.kShort; exact ite_eq_right g
        omega

/-- The updates together are updates in the sense of 4d. -/
theorem taken (works : Price.Works) (effect : Price.Effect) (l : Rec.Leg) {m m' : Rec.Market} {n : Nat}
    (run : Updates m n m') (worth : 0 < (sideContracts l m).toNat)
    (cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat) :
    (sideContracts l m' = sideContracts l m ∧ sideUnits l m' = sideUnits l m) ∧
    ∃ loss : Nat, Takes (List.replicate n m.maxMoveBps.toNat) m.markPrice.toNat m'.markPrice.toNat loss ∧
      (((index m l.side).toNat : Int) - (index m' l.side).toNat) * ((sideUnits l m).toNat : Int) ≤
        (((sideContracts l m).toNat * (loss * 10000) + n * (if (sideUnits l m).toNat ≤ (sideContracts l m).toNat then 0
          else (sideUnits l m).toNat) : Nat) : Int) := by
  induction run with
  | none m => exact ⟨⟨rfl, rfl⟩, 0, ⟨rfl, rfl⟩, by simp⟩
  | next d ok _ ih =>
    obtain ⟨⟨o, u, e⟩, now, small, near, one⟩ := one_update works effect d ok l worth cut
    obtain ⟨⟨o', u'⟩, rest, path, more⟩ := ih (by rw [o]; exact worth) (by rw [o, u]; exact cut)
    rw [o, u] at more
    rw [e] at path
    refine ⟨⟨o'.trans o, u'.trans u⟩, now + rest, ⟨_, now, rest, near, small, rfl, path⟩, ?_⟩
    generalize (index d.mkt.before l.side).toNat = a at *
    generalize (index d.mkt.after l.side).toNat = b at *
    generalize ((sideUnits l d.mkt.before).toNat) = raw at *
    generalize ((sideContracts l d.mkt.before).toNat) = oi at *
    generalize (if raw ≤ oi then 0 else raw) = dust at *
    generalize (index _ l.side).toNat = z at *
    have x : ((a : Int) - z) * raw = (a - b) * raw + (b - z) * raw := by rw [← Int.add_mul]; congr 1; omega
    have y : oi * ((now + rest) * 10000) = oi * (now * 10000) + oi * (rest * 10000) := by
      rw [← Nat.mul_add, ← Nat.add_mul]
    rw [x, y, Nat.succ_mul]
    omega

/-- 4d for ANY number of units gives the rate itself, without rounding. -/
theorem rate (m : Rec.Market) (limits : List Nat) (lasts : Outlasts m limits) (p q loss : Nat)
    (takes : Takes limits p q loss) : loss * 10000 + q * m.liqFeeBps.toNat ≤ p * m.mmBps.toNat := by
  have h := lasts p q loss 10000000000 (q * m.liqFeeBps.toNat) takes
  rw [show POS_SCALE.toNat = 1000000 from rfl] at h
  have a : 10000000000 * q / 1000000 * m.liqFeeBps.toNat / 10000 = q * m.liqFeeBps.toNat := by
    rw [show 10000000000 * q = 1000000 * (10000 * q) by omega, Nat.mul_div_cancel_left _ (by decide), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
  have b : (10000000000 * p + 1000000 - 1) / 1000000 * m.mmBps.toNat / 10000 = p * m.mmBps.toNat := by
    rw [show (10000000000 * p + 1000000 - 1) / 1000000 = 10000 * p by omega, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [a, b] at h
  have := h (Nat.le_refl _)
  omega

/-- Fewer updates are a case of more: the rest changes nothing. -/
theorem fewer (e k : Nat) {n p q loss : Nat} (h : Takes (List.replicate n e) p q loss) :
    Takes (List.replicate (n + k) e) p q loss := by
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨p, 0, loss, by omega, Nat.zero_le _, (Nat.zero_add _).symm, ih⟩

/-- **`reduced_adl_five_move_keeper_firewall_zero_hHead` and `..._unconditional`, for the new program's own updates.**
A position of an active, sane market that was just settled is not broke after five price updates, also on a side that
was cut: its margin pays the loss, with the rounding, and the fee of a takeover. As in the old theorems, the side's
contracts and units stay the same during the updates. -/
theorem five_updates (last : MarginCoversMoves) (works : Price.Works) (effect : Price.Effect)
    (l : Rec.Leg) (m m' : Rec.Market) (n owed : Nat) (few : n ≤ 5) (run : Updates m n m')
    (limits : Limits m) (active : m.status = STATUS_ACTIVE) (rule : MarginRule m)
    (settled : l.entryK = index m l.side) (basis : 0 < l.rawBasis.toNat) (worth : 0 < (sideContracts l m).toNat) :
    -(resultOf m' owed l) +
        (contractsUp l m * m'.markPrice.toNat / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 : Nat) ≤
      (marginNeeded l m m.mmBps : Int) := by
  have cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat := by
    obtain ⟨-, -, -, long, short, -⟩ := limits
    by_cases h : l.side = SIDE_LONG
    · obtain ⟨-, o, u⟩ := index_long m l h; rw [o, u]; exact UInt64.le_iff_toNat_le.mp long
    · obtain ⟨-, o, u⟩ := index_short m l h; rw [o, u]; exact UInt64.le_iff_toNat_le.mp short
  have ratio : (sideUnits l m).toNat ≤ 1000 * (sideContracts l m).toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kept, -⟩ := limits
    obtain ⟨a, b⟩ := kept active
    unfold ShareKept UNITS_PER_CONTRACT at a b
    by_cases h : l.side = SIDE_LONG
    · obtain ⟨-, o, u⟩ := index_long m l h; rw [o] at worth; rw [o, u]; omega
    · obtain ⟨-, o, u⟩ := index_short m l h; rw [o] at worth; rw [o, u]; omega
  have some : 0 < (sideUnits l m).toNat := Nat.lt_of_lt_of_le worth cut
  obtain ⟨-, loss, path, drop⟩ := taken works effect l run worth cut
  have full : Takes (List.replicate 5 m.maxMoveBps.toNat) m.markPrice.toNat m'.markPrice.toNat loss := by
    have := fewer m.maxMoveBps.toNat (5 - n) path
    rwa [show n + (5 - n) = 5 by omega] at this
  have fast := rate m _ ((last m).1 rule).1 _ _ _ full
  have true_ := covers_true_notional l m some cut
  have thousand := units_le l m some cut ratio
  have n0 : 0 < contractsUp l m := by omega
  rw [margin_same l m m.mmBps n0]
  unfold marginWithAdlFloorN marginReqN adlDustN
  simp only [ite_eq_right (Nat.ne_of_gt n0)]
  rw [show POS_SCALE.toNat = 1000000 from rfl, show BPS_DEN.toNat = 10000 from rfl]
  -- the units of the position, times what they lost
  have lost : (l.rawBasis.toNat : Int) * (((index m l.side).toNat : Int) - (index m' l.side).toNat) ≤
      ((contractsUp l m * (loss * 10000) +
        5 * (if (sideUnits l m).toNat ≤ (sideContracts l m).toNat then 0 else l.rawBasis.toNat) : Nat) : Int) := by
    refine Int.le_of_mul_le_mul_right ?_ (Int.natCast_pos.mpr some)
    generalize (index m l.side).toNat = a at *
    generalize (index m' l.side).toNat = b at *
    generalize (sideUnits l m).toNat = raw at *
    generalize (sideContracts l m).toNat = oi at *
    generalize contractsUp l m = c at *
    generalize l.rawBasis.toNat = r at *
    have s1 := Int.mul_le_mul_of_nonneg_left drop (Int.natCast_nonneg r)
    have s2 : r * (oi * (loss * 10000)) ≤ c * (loss * 10000) * raw := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm c]
      exact Nat.mul_le_mul_right _ true_
    have s3 : r * (n * (if raw ≤ oi then 0 else raw)) ≤ 5 * (if raw ≤ oi then 0 else r) * raw := by
      split
      · simp
      · rw [Nat.mul_left_comm, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ few
    rw [Int.mul_assoc]
    refine Int.le_trans s1 (Int.ofNat_le.mpr ?_)
    rw [Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add s2 s3
  -- the margin and the fee against the same rate
  have marg := up_ge (a := ceilDivN (contractsUp l m * m.markPrice.toNat) 1000000 * m.mmBps.toNat)
    (show 0 < 10000 by decide)
  have noti := Nat.mul_le_mul_right m.mmBps.toNat
    (up_ge (a := contractsUp l m * m.markPrice.toNat) (show 0 < 1000000 by decide))
  have need := Nat.mul_le_mul_left (contractsUp l m) fast
  have fee1 := Nat.div_mul_le_self
    (contractsUp l m * m'.markPrice.toNat / 1000000 * m.liqFeeBps.toNat) 10000
  have fee2 := Nat.mul_le_mul_right m.liqFeeBps.toNat
    (Nat.div_mul_le_self (contractsUp l m * m'.markPrice.toNat) 1000000)
  rw [Nat.mul_right_comm _ 1000000] at noti fee2
  rw [Nat.mul_add] at need
  simp only [← Nat.mul_assoc] at need
  unfold resultOf
  rw [settled, show (POS_SCALE.toNat : Int) * K_SCALE.toNat = 10000000000 from rfl]
  generalize ceilDivN (ceilDivN (contractsUp l m * m.markPrice.toNat) 1000000 * m.mmBps.toNat) 10000 = byValue at *
  generalize ceilDivN (contractsUp l m * m.markPrice.toNat) 1000000 * m.mmBps.toNat = v1 at *
  generalize contractsUp l m * m.markPrice.toNat * m.mmBps.toNat = v0 at *
  generalize contractsUp l m * m'.markPrice.toNat / 1000000 * m.liqFeeBps.toNat = f1 at *
  generalize contractsUp l m * m'.markPrice.toNat * m.liqFeeBps.toNat = f0 at *
  rw [← Nat.mul_assoc (contractsUp l m) loss 10000] at lost
  obtain ⟨taken, is⟩ : ∃ t, t = contractsUp l m * loss * 10000 := ⟨_, rfl⟩
  rw [← is] at need lost
  rw [show (l.rawBasis.toNat : Int) * (((index m l.side).toNat : Int) - (index m' l.side).toNat) =
    -((l.rawBasis.toNat : Int) * (((index m' l.side).toNat : Int) - (index m l.side).toNat)) by
      rw [← Int.mul_neg]; congr 1; omega] at lost
  split
  · omega
  · dsimp only
    generalize (l.rawBasis.toNat : Int) * (((index m' l.side).toNat : Int) - (index m l.side).toNat) = x at *
    have down := Int.mul_ediv_self_le (x := x) (k := 10000000000) (by decide)
    have up := Int.lt_mul_ediv_self_add (x := x) (k := 10000000000) (by decide)
    by_cases whole : (sideUnits l m).toNat ≤ (sideContracts l m).toNat
    · rw [ite_eq_left whole] at lost
      rw [ite_eq_left (Or.inr (Or.inl whole))]
      omega
    · rw [ite_eq_right whole] at lost
      rw [ite_eq_right (by omega)]
      omega

end DeriveCutSide
#print axioms DeriveCutSide.five_updates
#print axioms DeriveCutSide.small_in_proportion
#print axioms DeriveCutSide.least_ratio_ever

/-- Nothing assumed: `StaysSane` is proved, with a row for every operation. -/
def DeriveCutSide.least_ratio_proved := DeriveCutSide.least_ratio_ever Percolator.Core.Proofs.Never.staysSane
#print axioms DeriveCutSide.least_ratio_proved
