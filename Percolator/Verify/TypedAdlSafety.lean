import Percolator.Layout
import Percolator.Core.SimpleOps
import Percolator.Verify.PureKernels
import LeanSVM.Verify.StructFrameAuto
namespace Percolator.Verify.TypedAdlSafety
open LeanSVM Percolator LeanSVM.Verify
def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d
theorem le_ceilDivN_mul {x d : Nat} (hd : 0 < d) : x ≤ ceilDivN x d * d := MathAuto.le_ceilDiv_mul x d hd
theorem ceilDivN_le_of_le_mul {x d M : Nat} (hd : 0 < d) (h : x ≤ M * d) : ceilDivN x d ≤ M :=
  (MathAuto.ceilDiv_le_iff x d M hd).mpr h
def effQtyCeilNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else ceilDivN (rawB * oi) raw
def effQtyCeil (rawB oi raw : UInt64) : Option UInt64 :=
  if raw == 0 then some 0 else if oi >= raw then some rawB else PureKernels.mulDiv64Ceil rawB oi raw
private theorem quot64_some {q : Nat} {r : UInt64} :
    (if q < 2 ^ 64 then some (UInt64.ofNat q) else none) = some r ↔ q < 2 ^ 64 ∧ r.toNat = q := by
  by_cases hq : q < 2 ^ 64
  · simp [hq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt, eq_comm]
  · simp [hq]
private theorem pure_mulDiv64Ceil_some_iff (a b d r : UInt64) :
    PureKernels.mulDiv64Ceil a b d = some r ↔
      d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  by_cases hd : d = 0
  · simp [PureKernels.mulDiv64Ceil, hd]
  have hd0 : d.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp h)
  have hq : (d.toNat - 1) / d.toNat = 0 := Nat.div_eq_of_lt (by omega)
  by_cases hz : a = 0 ∨ b = 0
  · rcases hz with rfl | rfl
    all_goals simp [PureKernels.mulDiv64Ceil, hd, hq, ← UInt64.toNat_inj]
    all_goals omega
  · simpa [PureKernels.mulDiv64Ceil, hd, hz] using (@quot64_some ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) r)
private theorem eff_as_ceil {rawB oi raw : Nat} (hr : 0 < raw) (ho : oi ≤ raw) :
    effQtyCeilNat rawB oi raw = ceilDivN (rawB * oi) raw := by
  by_cases h : raw ≤ oi
  · simp [effQtyCeilNat, Nat.ne_of_gt hr, Nat.le_antisymm ho h, ceilDivN,
      ← MathAuto.ceilDiv_eq, MathAuto.ceilDiv_mul_self, hr]
  · simp [effQtyCeilNat, Nat.ne_of_gt hr, h]
theorem effQtyCeil_toNat (rawB oi raw : UInt64) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧ eff.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat := by
  have hn : raw ≠ 0 := fun h => by simp [h] at hraw
  rw [eff_as_ceil hraw hoi]
  by_cases h : raw ≤ oi
  · exact ⟨rawB, by simp [effQtyCeil, hn, h], by
      rw [Nat.le_antisymm hoi (UInt64.le_iff_toNat_le.mp h)]
      exact (MathAuto.ceilDiv_mul_self _ _ hraw).symm⟩
  let q := ceilDivN (rawB.toNat * oi.toNat) raw.toNat
  have fit : q < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (ceilDivN_le_of_le_mul hraw (Nat.mul_le_mul_left rawB.toNat hoi)) rawB.toNat_lt
  exact ⟨UInt64.ofNat q, by simpa [effQtyCeil, hn, h] using
    ((pure_mulDiv64Ceil_some_iff rawB oi raw (UInt64.ofNat q)).mpr ⟨hn, fit, Nat.mod_eq_of_lt fit⟩),
    Nat.mod_eq_of_lt fit⟩
theorem effQtyCeil_covers_true_notional (rawB oi raw : UInt64) (hraw : 0 < raw.toNat)
    (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧
      rawB.toNat * oi.toNat ≤ eff.toNat * raw.toNat ∧
      eff.toNat ≤ (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat := by
  obtain ⟨r, run, hr⟩ := effQtyCeil_toNat rawB oi raw hraw hoi
  rw [eff_as_ceil hraw hoi] at hr
  exact ⟨r, run, hr ▸ le_ceilDivN_mul hraw, Nat.le_of_eq hr⟩
theorem raw_le_thousand_oi_of_adl_min (oi raw : Nat) (hraw : 0 < raw)
    (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi / raw) : raw ≤ 1000 * oi := by
  have h : 1000000 * raw ≤ 1000000000 * oi := (Nat.le_div_iff_mul_le hraw).mp hadl
  omega
theorem rawB_le_thousand_eff (rawB oi raw : Nat) (hraw : 0 < raw) (hr : raw ≤ 1000 * oi) :
    rawB ≤ 1000 * effQtyCeilNat rawB oi raw := by
  by_cases h : raw ≤ oi
  · simp only [effQtyCeilNat, Nat.ne_of_gt hraw, h, ↓reduceIte]
    omega
  · simp only [effQtyCeilNat, Nat.ne_of_gt hraw, h, ↓reduceIte]
    apply Nat.le_of_mul_le_mul_right _ hraw
    have := Nat.mul_le_mul_left rawB hr
    have := Nat.mul_le_mul_left 1000 (le_ceilDivN_mul (x := rawB * oi) hraw)
    grind
def winnerGainKNat (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
def loserLossKNat (oiL rL dK : Nat) : Nat := if rL = 0 then dK else ceilDivN (oiL * dK) rL
def winnerGainK (oiW rW dK : UInt64) : Option UInt64 :=
  if rW == 0 || oiW >= rW then some dK else PureKernels.mulDiv64 oiW dK rW
theorem winnerGainK_toNat (oiW rW dK r : UInt64) (h : winnerGainK oiW rW dK = some r) :
    r.toNat = winnerGainKNat oiW.toNat rW.toNat dK.toNat := by
  have guard : (rW == 0 || oiW >= rW) = true ↔ rW.toNat = 0 ∨ rW.toNat ≤ oiW.toNat := by
    simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  by_cases hg : (rW == 0 || oiW >= rW) = true
  · simp only [winnerGainK, hg, ↓reduceIte, Option.some.injEq] at h
    simp [winnerGainKNat, guard.mp hg, h]
  · simp only [winnerGainK, hg, Bool.false_eq_true, ↓reduceIte] at h
    simpa [winnerGainKNat, mt guard.mpr hg] using (PureKernels.mulDiv64_some h).2.1
theorem gain_le_loss_le_gain_add_one (oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) :
    winnerGainKNat oi r dK ≤ loserLossKNat oi r dK ∧ loserLossKNat oi r dK ≤ winnerGainKNat oi r dK + 1 := by
  have hg : winnerGainKNat oi r dK = oi * dK / r := by
    by_cases h : r ≤ oi
    · simp [winnerGainKNat, Nat.le_antisymm hoi h, Nat.mul_comm r, Nat.mul_div_cancel _ hr]
    · simp [winnerGainKNat, Nat.ne_of_gt hr, h]
  rw [hg]
  simpa [loserLossKNat, Nat.ne_of_gt hr, ← MathAuto.ceilDiv_eq, ceilDivN] using
    And.intro (MathAuto.floorDiv_le_ceilDiv (oi * dK) r hr) (MathAuto.ceilDiv_le_floorDiv_add_one (oi * dK) r hr)
theorem applySidePay_usd_roundtrip_bleed_bound
    (rawB oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) (hratio : r ≤ 1000 * oi) :
    let gain := winnerGainKNat oi r dK
    let loss := loserLossKNat oi r dK
    let D := POS_SCALE.toNat * K_SCALE.toNat
    gain ≤ loss ∧ loss - gain ≤ 1 ∧ rawB * (loss - gain) ≤ rawB ∧
    rawB * (loss - gain) / D ≤ rawB / D ∧ ceilDivN (rawB * (loss - gain)) D ≤ ceilDivN rawB D ∧
    rawB * (loss - gain) ≤ 1000 * effQtyCeilNat rawB oi r := by
  obtain ⟨h₁, h₂⟩ := gain_le_loss_le_gain_add_one oi r dK hr hoi
  have hb : loserLossKNat oi r dK - winnerGainKNat oi r dK ≤ 1 := by omega
  have hB : rawB * (loserLossKNat oi r dK - winnerGainKNat oi r dK) ≤ rawB := by
    simpa using Nat.mul_le_mul_left rawB hb
  exact ⟨h₁, hb, hB, Nat.div_le_div_right hB, MathAuto.ceilDiv_mono _ hB,
    Nat.le_trans hB (rawB_le_thousand_eff rawB oi r hr hratio)⟩
def marginReqN (eff p bps : Nat) : Nat :=
  if eff = 0 then 0 else ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat
def marginWithFloorN (eff p bps floor : Nat) : Nat := if eff = 0 then 0 else max (marginReqN eff p bps) floor
def sumTo (δ : Nat → Nat) : Nat → Nat | 0 => 0 | k + 1 => sumTo δ k + δ k
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def k5MoveBpsNat (maxMoveBps : Nat) : Nat := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
def liqAtP5Nat (liqFeeBps maxMoveBps : Nat) : Nat := liqFeeBps + (liqFeeBps * k5MoveBpsNat maxMoveBps + 9999) / 10000
private abbrev stepSum (P F : Nat → Nat) (n : Nat) : Nat := sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) n
theorem five_step_cumulative_move_bound (P F : Nat → Nat) (m : Nat) (hm : m ≤ 1500)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * 10000 ≤ P i * m) :
    sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 * 10000 ≤ P 0 * k5MoveBpsNat m := by
  have path : ∀ n ≤ 5, let S := stepSum P F n
      P n ≤ P 0 + S ∧ (P 0 + S) * 10000 ^ n ≤ P 0 * (10000 + m) ^ n := by
    intro n hn
    induction n with
    | zero => simp [stepSum, sumTo]
    | succ n ih =>
      obtain ⟨hp, hs⟩ := ih (by omega)
      have hd := Nat.le_trans (hStep n (by omega)) (Nat.mul_le_mul_right m hp)
      have ha : P (n + 1) ≤ P n + absDiff (P (n + 1)) (P n) := by
        unfold absDiff
        split
        · omega
        · omega
      simp only [stepSum, sumTo, Nat.pow_succ] at hp hs ⊢
      refine ⟨by omega, ?_⟩
      calc (P 0 + (stepSum P F n + (absDiff (P (n + 1)) (P n) + F n))) * (10000 ^ n * 10000)
          = (P 0 + stepSum P F n) * 10000 ^ n * 10000 +
              (absDiff (P (n + 1)) (P n) + F n) * 10000 * 10000 ^ n := by
            simp only [Nat.add_mul]
            ac_rfl
        _ ≤ P 0 * (10000 + m) ^ n * 10000 + (P 0 + stepSum P F n) * m * 10000 ^ n :=
            Nat.add_le_add (Nat.mul_le_mul_right 10000 hs) (Nat.mul_le_mul_right (10000 ^ n) hd)
        _ = (P 0 + stepSum P F n) * 10000 ^ n * m + P 0 * (10000 + m) ^ n * 10000 := by
            ac_rfl
        _ ≤ P 0 * (10000 + m) ^ n * m + P 0 * (10000 + m) ^ n * 10000 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right m hs) _
        _ = P 0 * ((10000 + m) ^ n * (10000 + m)) := by
            simp only [Nat.mul_add]
            ac_rfl
  have poly : (10000 + m) ^ 5 ≤ 10000 ^ 5 + k5MoveBpsNat m * 10000 ^ 4 := by
    have hm2 : m * m ≤ 1500 * 1500 := Nat.mul_le_mul hm hm
    have hExp : (10000 + m) ^ 5 = 10000 ^ 5 + 5 * m * 10000 ^ 4 +
        m * m * (10 * 10000 ^ 3 + 10 * m * 10000 ^ 2 + 5 * (m * m) * 10000 + m * m * m) := by grind
    have hC : 10 * 10000 ^ 3 + 10 * m * 10000 ^ 2 + 5 * (m * m) * 10000 + m * m * m ≤ 12 * 10000 ^ 3 :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hm)) _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm2)))
        (Nat.mul_le_mul hm2 hm)) (by decide)
    have hRem := calc m * m * (10 * 10000 ^ 3 + 10 * m * 10000 ^ 2 + 5 * (m * m) * 10000 + m * m * m)
        ≤ m * m * (12 * 10000 ^ 3) := Nat.mul_le_mul_left (m * m) hC
      _ = (m * m * 12) * 10000 ^ 3 := by ac_rfl
      _ ≤ ((m * m * 12 + 9999) / 10000) * 10000 * 10000 ^ 3 :=
        Nat.mul_le_mul_right _ (MathAuto.le_ceilDiv_mul (m * m * 12) 10000 (by decide))
      _ = ((m * m * 12 + 9999) / 10000) * 10000 ^ 4 := Nat.mul_assoc _ _ _
    have hDist : k5MoveBpsNat m * 10000 ^ 4 =
        5 * m * 10000 ^ 4 + ((m * m * 12 + 9999) / 10000) * 10000 ^ 4 := Nat.add_mul _ _ _
    omega
  have h1 := Nat.le_trans (path 5 (Nat.le_refl _)).2 (Nat.mul_le_mul_left (P 0) poly)
  rw [Nat.add_mul, Nat.mul_add] at h1
  have h2 := Nat.le_of_add_le_add_left h1
  rw [show (10000 : Nat) ^ 5 = 10000 * 10000 ^ 4 from by decide, ← Nat.mul_assoc] at h2
  rw [← Nat.mul_assoc] at h2
  exact Nat.le_of_mul_le_mul_right h2 (by decide)
private theorem move_funded {eff p bps S : Nat} (h : S * BPS_DEN.toNat ≤ p * bps) :
    eff * K_SCALE.toNat * S ≤ marginReqN eff p bps * (POS_SCALE.toNat * K_SCALE.toNat) := by
  by_cases hz : eff = 0
  · simp [hz]
  · have hm : eff * p * bps ≤ marginReqN eff p bps * (POS_SCALE.toNat * BPS_DEN.toNat) := by
      simp only [marginReqN, hz, ↓reduceIte]
      calc eff * p * bps
          ≤ ceilDivN (eff * p) POS_SCALE.toNat * POS_SCALE.toNat * bps :=
            Nat.mul_le_mul_right bps (le_ceilDivN_mul (by decide))
        _ = (ceilDivN (eff * p) POS_SCALE.toNat * bps) * POS_SCALE.toNat := by ac_rfl
        _ ≤ ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat * BPS_DEN.toNat * POS_SCALE.toNat :=
            Nat.mul_le_mul_right POS_SCALE.toNat (le_ceilDivN_mul (by decide))
        _ = _ := by ac_rfl
    have he : eff * S * BPS_DEN.toNat ≤ eff * p * bps := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left eff h
    have hRes := Nat.le_trans he hm
    have hK := Nat.mul_le_mul_right K_SCALE.toNat hRes
    have hb : BPS_DEN.toNat = K_SCALE.toNat := rfl
    rw [hb, show eff * S * K_SCALE.toNat * K_SCALE.toNat = (eff * K_SCALE.toNat * S) * K_SCALE.toNat from by ac_rfl,
      show marginReqN eff p bps * (POS_SCALE.toNat * K_SCALE.toNat) * K_SCALE.toNat =
        marginReqN eff p bps * (POS_SCALE.toNat * K_SCALE.toNat) * K_SCALE.toNat from rfl] at hK
    exact Nat.le_of_mul_le_mul_right hK (by decide : 0 < K_SCALE.toNat)
private theorem loss_mul_le {oi raw Y : Nat} (dust : Nat) (hr : 0 < raw) (hoi : oi ≤ raw)
    (hd : oi < raw → 1 ≤ dust) : loserLossKNat oi raw Y * raw ≤ oi * Y + dust * raw := by
  simp only [loserLossKNat, Nat.ne_of_gt hr, ↓reduceIte, ceilDivN]
  by_cases ht : oi < raw
  · have := MathAuto.ceilDiv_mul_lt (oi * Y) raw hr
    have := Nat.mul_le_mul_right raw (hd ht)
    unfold MathSpecs.ceilDiv at *
    grind
  · obtain rfl := Nat.le_antisymm hoi (Nat.not_lt.mp ht)
    have := Nat.mul_le_mul_right oi (ceilDivN_le_of_le_mul (x := oi * Y) (M := Y) hr (Nat.le_of_eq (Nat.mul_comm oi Y)))
    unfold ceilDivN at this
    grind
private theorem firewall_core {rawB oi raw dust lockedMm : Nat} (P F K : Nat → Nat)
    (hr : 0 < raw) (hoi : oi ≤ raw)
    (hDrop : ∀ i < 5, (K i - K (i + 1)) * raw ≤ oi * K_SCALE.toNat * (absDiff (P (i + 1)) (P i) + F i) + dust * raw)
    (hFund : effQtyCeilNat rawB oi raw * K_SCALE.toNat * stepSum P F 5 + 5 * dust * rawB ≤
      lockedMm * (POS_SCALE.toNat * K_SCALE.toNat)) :
    ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat) ≤ lockedMm := by
  have scaled : ∀ n ≤ 5, (K 0 - K n) * raw ≤ oi * K_SCALE.toNat * stepSum P F n + n * (dust * raw) := by
    intro n hn
    induction n with
    | zero => simp [stepSum, sumTo]
    | succ n ih =>
      have prev := ih (by omega)
      have next := hDrop n (by omega)
      have tot := Nat.mul_le_mul_right raw (show K 0 - K (n + 1) ≤ (K 0 - K n) + (K n - K (n + 1)) by omega)
      simp only [stepSum, sumTo, Nat.add_mul, Nat.mul_add] at prev tot next ⊢
      omega
  have hs := scaled 5 (Nat.le_refl _)
  have he := le_ceilDivN_mul (x := rawB * oi) hr
  rw [← eff_as_ceil hr hoi] at he
  have hDropTot : rawB * (K 0 - K 5) ≤ effQtyCeilNat rawB oi raw * K_SCALE.toNat * stepSum P F 5 + 5 * dust * rawB := by
    apply Nat.le_of_mul_le_mul_right _ hr
    have := Nat.mul_le_mul_left rawB hs
    have := Nat.mul_le_mul_right (K_SCALE.toNat * stepSum P F 5) he
    grind
  exact ceilDivN_le_of_le_mul (by decide) (Nat.le_trans hDropTot hFund)
theorem reduced_adl_five_move_keeper_firewall_unconditional
    (rawB oi raw p0 mmBps liqFeeBps maxMoveBps minMm : Nat) (P F K : Nat → Nat)
    (hRawB : 0 < rawB) (hoi0 : 0 < oi) (hoi : oi ≤ raw) (hratio : raw ≤ 1000 * oi) (hm : maxMoveBps ≤ 1500)
    (hRules : k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps ≤ mmBps) (hP0 : P 0 = p0)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hDrop : ∀ i < 5, K i - K (i + 1) ≤
      loserLossKNat oi raw (absDiff (P (i + 1)) (P i) * K_SCALE.toNat) + loserLossKNat oi raw (F i * K_SCALE.toNat))
    (hHead : 10000 ≤ p0 * liqAtP5Nat liqFeeBps maxMoveBps) :
    let eff := effQtyCeilNat rawB oi raw
    let lockedMm := marginWithFloorN eff p0 mmBps minMm
    let loss := ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat)
    loss ≤ lockedMm := by
  intro eff lockedMm _
  have hr : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  have hs := hP0 ▸ five_step_cumulative_move_bound P F maxMoveBps hm hStep
  have ratio : rawB ≤ 1000 * eff := rawB_le_thousand_eff rawB oi raw hr hratio
  have budget := Nat.mul_le_mul_left p0 hRules
  have hS : (stepSum P F 5 + 1) * BPS_DEN.toNat ≤ p0 * mmBps := by
    rw [show BPS_DEN.toNat = 10000 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add hs hHead) (Nat.mul_add p0 _ _ ▸ budget)
  have hz : eff ≠ 0 := by omega
  have hFloor : marginReqN eff p0 mmBps ≤ lockedMm := by
    simpa [lockedMm, marginWithFloorN, hz] using Nat.le_max_left _ minMm
  refine firewall_core (dust := 2) P F K hr hoi (fun i hi => ?_) ?_
  · have ha := loss_mul_le (Y := absDiff (P (i + 1)) (P i) * K_SCALE.toNat) 1 hr hoi fun _ => Nat.le_refl 1
    have hf := loss_mul_le (Y := F i * K_SCALE.toNat) 1 hr hoi fun _ => Nat.le_refl 1
    have hd := Nat.le_trans (Nat.mul_le_mul_right raw (hDrop i hi)) (Nat.add_mul _ _ _ ▸ Nat.add_le_add ha hf)
    have hDist : oi * K_SCALE.toNat * (absDiff (P (i + 1)) (P i) + F i) =
        oi * (absDiff (P (i + 1)) (P i) * K_SCALE.toNat) + oi * (F i * K_SCALE.toNat) := by
      rw [Nat.mul_add]
      ac_rfl
    omega
  · have hD : eff * K_SCALE.toNat * stepSum P F 5 + 5 * 2 * rawB ≤ eff * K_SCALE.toNat * (stepSum P F 5 + 1) := by
      rw [Nat.mul_add, Nat.mul_one, show K_SCALE.toNat = 10000 from rfl]
      omega
    exact Nat.le_trans hD (Nat.le_trans (move_funded (eff := eff) hS)
      (Nat.mul_le_mul_right (POS_SCALE.toNat * K_SCALE.toNat) hFloor))
def adlDustN (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginWithAdlFloorN (eff oi raw p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps + adlDustN eff oi raw) floor
theorem reduced_adl_five_move_keeper_firewall_zero_hHead
    (rawB oi raw p0 mmBps maxMoveBps minMm : Nat) (P F K : Nat → Nat)
    (hRawB : 0 < rawB) (hoi0 : 0 < oi) (hoi : oi ≤ raw) (hratio : raw ≤ 1000 * oi) (hm : maxMoveBps ≤ 1500)
    (hRules : k5MoveBpsNat maxMoveBps ≤ mmBps) (hP0 : P 0 = p0)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hDrop : ∀ i < 5, K i - K (i + 1) ≤
      loserLossKNat oi raw ((absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat)) :
    let eff := effQtyCeilNat rawB oi raw
    let lockedMm := marginWithAdlFloorN eff oi raw p0 mmBps minMm
    let loss := ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat)
    loss ≤ lockedMm := by
  intro eff lockedMm _
  have hr : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  let dust : Nat := if oi < raw then 1 else 0
  have ratio : rawB ≤ 1000 * eff := rawB_le_thousand_eff rawB oi raw hr hratio
  have hz : eff ≠ 0 := by omega
  have hDust : 5 * dust * rawB ≤ adlDustN eff oi raw * (POS_SCALE.toNat * K_SCALE.toNat) := by
    by_cases ht : oi < raw
    · simp only [dust, ht, ↓reduceIte, adlDustN, Nat.ne_of_gt hr, Nat.not_le.mpr ht, hz, or_self]
      change 5 * rawB ≤ _ * (1000000 * 10000)
      omega
    · simp [dust, ht]
  have hs : stepSum P F 5 * BPS_DEN.toNat ≤ p0 * k5MoveBpsNat maxMoveBps :=
    hP0 ▸ five_step_cumulative_move_bound P F maxMoveBps hm hStep
  have hS : stepSum P F 5 * BPS_DEN.toNat ≤ p0 * mmBps := Nat.le_trans hs (Nat.mul_le_mul_left p0 hRules)
  have hFloor : marginReqN eff p0 mmBps + adlDustN eff oi raw ≤ lockedMm := by
    simpa [lockedMm, marginWithAdlFloorN, hz] using Nat.le_max_left _ minMm
  refine firewall_core (dust := dust) P F K hr hoi (fun i hi => by
    have hL := loss_mul_le (Y := (absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat) dust hr hoi
      fun ht => by simp [dust, ht]
    rw [show oi * ((absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat) =
      oi * K_SCALE.toNat * (absDiff (P (i + 1)) (P i) + F i) from by ac_rfl] at hL
    exact Nat.le_trans (Nat.mul_le_mul_right raw (hDrop i hi)) hL) ?_
  have h1 := Nat.add_le_add (move_funded (eff := eff) hS) hDust
  have h2 := Nat.mul_le_mul_right (POS_SCALE.toNat * K_SCALE.toNat) hFloor
  rw [Nat.add_mul] at h2
  exact Nat.le_trans h1 h2
theorem effQtyCeil_core_refines (rawB oi raw r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') ↔ effQtyCeil rawB oi raw = some r := by
  unfold Core.Kernels.effQtyCeil effQtyCeil
  by_cases hz : raw == 0
  · simp [hz, eq_comm, SolanaM.pure, Pure.pure]
  · by_cases hge : oi >= raw
    · simp [hz, hge, SolanaM.pure, Pure.pure]
    · simpa [hz, hge] using (Verify.mulDiv64Ceil_exists_ok_iff rawB oi raw r s hsp).trans
        (pure_mulDiv64Ceil_some_iff rawB oi raw r).symm
theorem winnerGainK_core_refines (oiW rW dK r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.SimpleOps.winnerGainK oiW rW dK s = .ok r s') ↔ winnerGainK oiW rW dK = some r := by
  unfold Core.SimpleOps.winnerGainK winnerGainK
  by_cases hg : rW == 0 || oiW >= rW
  · simp [hg, SolanaM.pure, Pure.pure]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have pure_iff : PureKernels.mulDiv64 oiW dK rW = some r ↔
        rW ≠ 0 ∧ oiW.toNat * dK.toNat / rW.toNat < 2 ^ 64 ∧ r.toNat = oiW.toNat * dK.toNat / rW.toNat := by
      by_cases hd : rW = 0
      · simp [PureKernels.mulDiv64, hd]
      · simpa [PureKernels.mulDiv64, hd] using (@quot64_some (oiW.toNat * dK.toNat / rW.toNat) r)
    exact (Verify.mulDiv64_exists_ok_iff oiW dK rW r s hsp).trans pure_iff.symm
theorem effQtyCeil_core_covers_true_notional (rawB oi raw r : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat)
    (h : Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat ∧ rawB.toNat * oi.toNat ≤ r.toNat * raw.toNat := by
  have run := (effQtyCeil_core_refines rawB oi raw r s hsp).mp ⟨s', h⟩
  obtain ⟨eff, he, hn⟩ := effQtyCeil_toNat rawB oi raw hraw hoi
  rw [Option.some.inj (run.symm.trans he), hn]
  refine ⟨rfl, ?_⟩
  rw [eff_as_ceil hraw hoi]
  exact le_ceilDivN_mul hraw
end Percolator.Verify.TypedAdlSafety
