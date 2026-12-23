import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.Portfolio

/-! Old sentences of `PromiseCoreLiqAndAdl` (sections 2 and 3) and the arithmetic of `TypedAdlSafety`, for the new
refresh and the closing of broke positions. From the page `Audit/Portfolio` and the words of `Audit/Cranks` alone.
Checked on `core-landing` 592cc254. The takeover is not in here. -/
set_option autoImplicit false

namespace OldFromNewLosses
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText

/-! ### Who pays a loss -/

/-- `compiled_firewall_exhausts_equity_first`: a loss reaches the buffer only when the position's gain, its own lock and
the free money are all used up, and only when broke positions are closed. -/
theorem own_money_first (refused : BrokeIsRefused) (closes : ClosesExactlyTheBroke) {op : UInt8} (r : Call op)
    (which : r.isRefresh ∨ r.isClose) (happened : r.Happened) (l : Rec.Leg) (mine : l ∈ r.mine)
    (short : 0 < r.missing l) :
    r.isClose ∧ r.gain l = 0 ∧ r.left l = 0 ∧ r.h'.capital.toNat = 0 := by
  rcases which with refresh | close
  · exact absurd short (refused r refresh happened l mine)
  · obtain ⟨-, capital, gone⟩ := closes r close happened
    exact ⟨close, (gone l mine short).2.1, (gone l mine short).2.2, capital⟩

/-- `compiled_buffer_absorbs_shortfall`: the buffer pays the smaller one of the shortfall and itself. What is lent and
what lies in the insurance together never fall. -/
theorem buffer_pays (money : MarketMoney) {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose)
    (happened : r.Happened) (l : Rec.Leg) (mine : l ∈ r.mine) :
    let m := r.m l
    let m' := marketAt r.after l.market
    m'.buffer.toNat + min (r.missing l) m.buffer.toNat = m.buffer.toNat ∧
    m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat := by
  obtain ⟨-, insurance, lent, buffer, -⟩ := money r which happened l mine
  exact ⟨buffer, by omega⟩

/-! ### A side that was cut -/

theorem divUp_mono {a b d : Nat} (le : a ≤ b) : divUp a d ≤ divUp b d := by
  unfold divUp
  split
  · exact Nat.zero_le _
  · rename_i some
    rw [ite_eq_right (by omega)]
    exact Nat.div_le_div_right (by omega)

theorem divUp_le {a d n : Nat} (le : a ≤ n * d) : divUp a d ≤ n := by
  unfold divUp
  split
  · exact Nat.zero_le _
  · rename_i some
    have : a + d - 1 < (n + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at this))

theorem le_divUp {a d : Nat} (pos : 0 < d) : a ≤ divUp a d * d := by
  unfold divUp
  split
  · omega
  · have := Nat.div_add_mod (a + d - 1) d
    have := Nat.mod_lt (a + d - 1) pos
    rw [Nat.mul_comm]
    omega

/-- `effQtyCeil_covers_true_notional`: the contracts that the margin is asked for are at least the true share. -/
theorem margin_covers_share (l : Rec.Leg) (m : Rec.Market) (some : 0 < (sideUnits l m).toNat)
    (within : (sideContracts l m).toNat ≤ (sideUnits l m).toNat) :
    l.rawBasis.toNat * (sideContracts l m).toNat ≤ contractsUp l m * (sideUnits l m).toNat := by
  unfold contractsUp
  dsimp only
  rw [ite_eq_right (by omega)]
  split
  · exact Nat.mul_le_mul_left _ within
  · exact le_divUp some

/-- `adl_scale_monotone_and_bounded`, the size: if my side loses contracts and keeps its units, my contracts do not
grow, never exceed my units, and (`ShareKept`, in `Limits`) my units are at most a thousand for each of them. -/
theorem cut_shrinks (l : Rec.Leg) (m m' : Rec.Market) (some : 0 < (sideUnits l m).toNat)
    (within : (sideContracts l m).toNat ≤ (sideUnits l m).toNat) (units : sideUnits l m' = sideUnits l m)
    (cut : (sideContracts l m').toNat ≤ (sideContracts l m).toNat)
    (kept : (sideUnits l m').toNat ≤ UNITS_PER_CONTRACT * (sideContracts l m').toNat) :
    contractsUp l m' ≤ contractsUp l m ∧ contractsUp l m ≤ l.rawBasis.toNat ∧
    l.rawBasis.toNat ≤ UNITS_PER_CONTRACT * contractsUp l m' := by
  have never : ∀ x : Rec.Market, (sideContracts l x).toNat ≤ (sideUnits l x).toNat →
      contractsUp l x ≤ l.rawBasis.toNat := by
    intro x small
    unfold contractsUp
    dsimp only
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.le_refl _
      · exact divUp_le (Nat.mul_le_mul_left _ small)
  have small' : (sideContracts l m').toNat ≤ (sideUnits l m').toNat := by rw [units]; omega
  refine ⟨?_, never m within, ?_⟩
  · by_cases full : (sideUnits l m).toNat ≤ (sideContracts l m).toNat
    · have : contractsUp l m = l.rawBasis.toNat := by
        unfold contractsUp
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left full]
      rw [this]
      exact never m' small'
    · unfold contractsUp
      dsimp only
      rw [units, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right full]
      exact divUp_mono (Nat.mul_le_mul_left _ cut)
  · have share := margin_covers_share l m' (by rw [units]; exact some) small'
    refine Nat.le_of_mul_le_mul_right (c := (sideUnits l m').toNat) ?_ (by rw [units]; exact some)
    calc l.rawBasis.toNat * (sideUnits l m').toNat
        ≤ l.rawBasis.toNat * (UNITS_PER_CONTRACT * (sideContracts l m').toNat) := Nat.mul_le_mul_left _ kept
      _ = UNITS_PER_CONTRACT * (l.rawBasis.toNat * (sideContracts l m').toNat) := Nat.mul_left_comm ..
      _ ≤ UNITS_PER_CONTRACT * (contractsUp l m' * (sideUnits l m').toNat) := Nat.mul_le_mul_left _ share
      _ = UNITS_PER_CONTRACT * contractsUp l m' * (sideUnits l m').toNat := (Nat.mul_assoc ..).symm

/-- `adl_scale_monotone_and_bounded`, the margin. The old sentence says that the margin only falls with the cut, of a
formula WITHOUT the extra for the rounding. The margin that is really asked for has that extra (one for every started 2
contracts), so what follows is: it does not rise by more than the extra. -/
theorem cut_margin (l : Rec.Leg) (m m' : Rec.Market) (bps : UInt64) (some : 0 < (sideUnits l m).toNat)
    (within : (sideContracts l m).toNat ≤ (sideUnits l m).toNat) (units : sideUnits l m' = sideUnits l m)
    (cut : (sideContracts l m').toNat ≤ (sideContracts l m).toNat)
    (kept : (sideUnits l m').toNat ≤ UNITS_PER_CONTRACT * (sideContracts l m').toNat)
    (price : m'.markPrice = m.markPrice) (floor : m'.minMm = m.minMm) :
    marginNeeded l m' bps ≤ marginNeeded l m bps + divUp (contractsUp l m') 2_000_000 := by
  have fewer := (cut_shrinks l m m' some within units cut kept).1
  have value : divUp (divUp (contractsUp l m' * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat ≤
      divUp (divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat :=
    divUp_mono (Nat.mul_le_mul_right _ (divUp_mono (Nat.mul_le_mul_right _ fewer)))
  unfold marginNeeded
  dsimp only
  rw [price, floor]
  by_cases none : l.rawBasis = 0
  · rw [ite_eq_left none, ite_eq_left none]
    exact Nat.zero_le _
  rw [ite_eq_right none, ite_eq_right none]
  split
  all_goals split
  all_goals omega

/-! ### What the two sides win and lose with one price update -/

/-- `gain_le_loss_le_gain_add_one`, `applySidePay_usd_roundtrip_bleed_bound`: on the same side, what the index gives when
it wins and takes when it loses differ by at most one, against the holders. So one position is off by at most its units,
in the smallest step of the index. -/
theorem up_down (d : Cranks.Price) (oi raw : UInt64) (some : 0 < raw.toNat) (within : oi.toNat ≤ raw.toNat) :
    d.up oi raw ≤ d.down oi raw ∧ d.down oi raw ≤ d.up oi raw + 1 ∧
    ∀ units : Nat, units * (d.down oi raw - d.up oi raw) ≤ units := by
  have notZero : raw ≠ 0 := fun h => by simp [h] at some
  have both : d.up oi raw ≤ d.down oi raw ∧ d.down oi raw ≤ d.up oi raw + 1 := by
    unfold Cranks.Price.up Cranks.Price.down
    rw [ite_eq_right notZero]
    split
    · rename_i full
      have same : oi.toNat = raw.toNat := Nat.le_antisymm within
        (UInt64.le_iff_toNat_le.mp (full.resolve_left notZero))
      have : (oi.toNat * d.step + raw.toNat - 1) / raw.toNat = d.step := by
        rw [same]
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [Nat.mul_comm d.step]
          omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d.step]
          omega
      omega
    · refine ⟨Nat.div_le_div_right (by omega), ?_⟩
      rw [← Nat.add_div_right _ some]
      exact Nat.div_le_div_right (by omega)
  refine ⟨both.1, both.2, fun units => ?_⟩
  have := Nat.mul_le_mul_left units (show d.down oi raw - d.up oi raw ≤ 1 by omega)
  omega

#print axioms own_money_first
#print axioms buffer_pays
#print axioms cut_shrinks
#print axioms cut_margin
#print axioms up_down
end OldFromNewLosses
