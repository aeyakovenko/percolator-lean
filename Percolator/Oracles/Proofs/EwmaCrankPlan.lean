import Percolator.Oracles.Audit.EwmaCrank

/-! Proofs of the price sentences of `Percolator.Oracles.Audit.EwmaCrank`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankPlan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaCrank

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

theorem max_price_small : MAX_PRICE.toNat < 2 ^ 63 := by decide
theorem bps_nat : BPS_DEN.toNat = 10000 := by decide
theorem live_ne_settling : STATE_LIVE ≠ STATE_SETTLING := by decide

/-! ### Small pieces -/

theorem ite_min (x y : UInt64) : (if x < y then x else y).toNat = min x.toNat y.toNat := by
  split <;> rename_i h
  · have := UInt64.lt_iff_toNat_lt.mp h; omega
  · have := mt UInt64.lt_iff_toNat_lt.mpr h; omega

theorem step_toNat (m t a : UInt64) (empty : Bool) :
    (computeSettleStepU64 m t a empty).toNat =
      if empty then t.toNat else toward m.toNat t.toNat a.toNat := by
  unfold computeSettleStepU64 toward
  cases empty
  case true => simp
  simp only [Bool.false_eq_true, ite_false, ge_iff_le]
  by_cases h : m ≤ t
  · have h' := UInt64.le_iff_toNat_le.mp h
    have hs : (if t - m < a then t - m else a).toNat = min a.toNat (t.toNat - m.toNat) := by
      rw [ite_min, UInt64.toNat_sub_of_le _ _ h, Nat.min_comm]
    simp only [h, h', ite_true]
    have := t.toNat_lt
    rw [UInt64.toNat_add, hs]
    omega
  · have h' := mt UInt64.le_iff_toNat_le.mpr h
    have hle : t ≤ m := UInt64.le_iff_toNat_le.mpr (by omega)
    have hs : (if m - t < a then m - t else a).toNat = min a.toNat (m.toNat - t.toNat) := by
      rw [ite_min, UInt64.toNat_sub_of_le _ _ hle, Nat.min_comm]
    simp only [h, h', ite_false]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hs]

theorem upCand_toNat {m n : UInt64} (hm : m ≤ MAX_PRICE) :
    (if n <= MAX_PRICE - m then m + n else MAX_PRICE).toNat
      = min (m.toNat + n.toNat) MAX_PRICE.toNat := by
  have hm' := UInt64.le_iff_toNat_le.mp hm
  have hM := max_price_small
  split <;> rename_i h
  · have h' := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_sub_of_le _ _ hm] at h'
    rw [UInt64.toNat_add]
    omega
  · have h' := mt UInt64.le_iff_toNat_le.mpr h
    rw [UInt64.toNat_sub_of_le _ _ hm] at h'
    omega

theorem downCand_toNat (m n : UInt64) :
    (if m > n && m - n > BPS_DEN then m - n else BPS_DEN).toNat
      = max (m.toNat - n.toNat) BPS_DEN.toNat := by
  have hB := bps_nat
  split <;> rename_i h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := UInt64.le_of_lt h.1
    have h2 := UInt64.lt_iff_toNat_lt.mp h.2
    rw [UInt64.toNat_sub_of_le _ _ h1] at h2 ⊢
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
    by_cases h1 : n < m
    · have h2 := mt UInt64.lt_iff_toNat_lt.mpr (h h1)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)] at h2
      omega
    · have h2 := mt UInt64.lt_iff_toNat_lt.mpr h1
      omega

theorem clamp_up (m cand L d : UInt64) (hc : m ≤ MAX_PRICE → m ≤ cand) (hm : m ≤ MAX_PRICE) :
    (clampToBand m cand L d true).toNat
      = max m.toNat (min cand.toNat (min (L.toNat + d.toNat) MAX_PRICE.toNat)) := by
  have hM := max_price_small
  have hmc := UInt64.le_iff_toNat_le.mp (hc hm)
  unfold clampToBand
  simp only [ite_true]
  have hhi : (if (decide (d ≤ MAX_PRICE) && decide (L ≤ MAX_PRICE - d)) = true then L + d
      else MAX_PRICE).toNat = min (L.toNat + d.toNat) MAX_PRICE.toNat := by
    split <;> rename_i h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := UInt64.le_iff_toNat_le.mp h.2
      rw [UInt64.toNat_sub_of_le _ _ h.1] at h2
      have h1 := UInt64.le_iff_toNat_le.mp h.1
      rw [UInt64.toNat_add]; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      by_cases h1 : d ≤ MAX_PRICE
      · have h2 := mt UInt64.le_iff_toNat_le.mpr (h h1)
        rw [UInt64.toNat_sub_of_le _ _ h1] at h2
        have := UInt64.le_iff_toNat_le.mp h1
        omega
      · have h2 := mt UInt64.le_iff_toNat_le.mpr h1
        omega
  generalize (if (decide (d ≤ MAX_PRICE) && decide (L ≤ MAX_PRICE - d)) = true then L + d
      else MAX_PRICE) = hi at hhi ⊢
  rw [← hhi]
  have hm' := UInt64.le_iff_toNat_le.mp hm
  split <;> rename_i h1
  · have := UInt64.le_iff_toNat_le.mp h1; omega
  · have := mt UInt64.le_iff_toNat_le.mpr h1
    split <;> rename_i h2
    · have := UInt64.le_iff_toNat_le.mp h2; omega
    · have := mt UInt64.le_iff_toNat_le.mpr h2; omega

theorem clamp_down (m cand L d : UInt64) (hc : cand.toNat ≤ m.toNat ∨ m.toNat < BPS_DEN.toNat)
    (hm : BPS_DEN ≤ m) :
    (clampToBand m cand L d false).toNat
      = min m.toNat (max cand.toNat (max (L.toNat - d.toNat) BPS_DEN.toNat)) := by
  have hB := bps_nat
  have hm' := UInt64.le_iff_toNat_le.mp hm
  unfold clampToBand
  simp only [Bool.false_eq_true, ite_false]
  have hlo : (if (decide (L > d) && decide (L - d > BPS_DEN)) = true then L - d
      else BPS_DEN).toNat = max (L.toNat - d.toNat) BPS_DEN.toNat := by
    split <;> rename_i h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := UInt64.lt_iff_toNat_lt.mp h.2
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h.1)] at h2 ⊢
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      by_cases h1 : d < L
      · have h2 := mt UInt64.lt_iff_toNat_lt.mpr (h h1)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)] at h2
        omega
      · have h2 := mt UInt64.lt_iff_toNat_lt.mpr h1
        omega
  generalize (if (decide (L > d) && decide (L - d > BPS_DEN)) = true then L - d
      else BPS_DEN) = lo at hlo ⊢
  rw [← hlo]
  split <;> rename_i h1
  · have := UInt64.le_iff_toNat_le.mp h1; omega
  · have := mt UInt64.le_iff_toNat_le.mpr h1
    split <;> rename_i h2
    · have := UInt64.le_iff_toNat_le.mp h2; omega
    · have := mt UInt64.le_iff_toNat_le.mpr h2; omega

/-! ### The whole decision -/

/-- Everything an accepted price decision computed. -/
theorem plan_ok {i : CrankIn} {o : CrankOut} (h : (crankPlan i).eval = .ok o) :
    ((i.mkt.mark = 0 ∧ i.mkt.empty = true ∨ BPS_DEN ≤ i.mkt.mark) ∧ i.mkt.mark ≤ MAX_PRICE ∧ 2 ≤ i.mkt.maxMove ∧
      i.mkt.maxMove ≤ BPS_DEN ∧ i.mkt.lastSlot < i.slot) ∧
    ∃ a per raw d : UInt64,
      let m := i.mkt
      let up := decide (m.premium > PREM_ZERO)
      let mag := if m.premium == 0 then 0 else
        if m.premium > PREM_ZERO then m.premium - PREM_ZERO else PREM_ZERO - m.premium
      let prem := if mag < m.maxMove * 100 then mag else m.maxMove * 100
      let dt := if i.slot - m.lastSlot < i.cfg.decay then i.slot - m.lastSlot else i.cfg.decay
      let n := if raw < a then raw else a
      let cand := if m.premium > PREM_ZERO then
          (if n <= MAX_PRICE - m.mark then m.mark + n else MAX_PRICE)
        else (if m.mark > n && m.mark - n > BPS_DEN then m.mark - n else BPS_DEN)
      let drift := clampToBand m.mark cand i.cfg.lastLive d up
      a.toNat = allowedNat i ∧
      per.toNat = m.mark.toNat * prem.toNat / 1000000 ∧
      raw.toNat = per.toNat * dt.toNat / i.cfg.horizon.toNat ∧
      d.toNat = halfBand i ∧
      ((i.state = STATE_SETTLING ∧
          o = ⟨computeSettleStepU64 m.mark i.cfg.settled a m.empty, false, i.cfg.lastLive,
            computeSettleStepU64 m.mark i.cfg.settled a m.empty == i.cfg.settled⟩) ∨
       (i.state ≠ STATE_SETTLING ∧ Usable i ∧
          o = ⟨computeSettleStepU64 m.mark (max i.feed.price BPS_DEN) a m.empty, true,
            max i.feed.price BPS_DEN, false⟩) ∨
       (i.state ≠ STATE_SETTLING ∧ ¬ Usable i ∧ m.empty = false ∧ i.cfg.lastLive ≠ 0 ∧
          drift ≠ m.mark ∧ o = ⟨drift, false, i.cfg.lastLive, false⟩)) := by
  unfold crankPlan at h
  obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
  have hr := Scalar.eval_ok_require.mp hr
  obtain ⟨_, hf, h⟩ := Scalar.eval_ok_bind.mp h
  have hf := Scalar.eval_ok_require.mp hf
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hf
  obtain ⟨_, hs, h⟩ := Scalar.eval_ok_bind.mp h
  have hs := Scalar.eval_ok_require.mp hs
  obtain ⟨a, ha, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨limit, hl, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨per, h1, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨raw, h2, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨d, h3, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, hq, h⟩ := Scalar.eval_ok_bind.mp h
  have hq := Scalar.eval_ok_require.mp hq
  have h := Scalar.eval_ok_pure.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hr
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hr
  have r1 : i.mkt.mark = 0 ∧ i.mkt.empty = true ∨ BPS_DEN ≤ i.mkt.mark := by
    rcases r1 with z | big
    · exact .inl ⟨z, (hf.resolve_left fun n => n z).1⟩
    · exact .inr big
  refine ⟨⟨r1, r2, r3, r4, by simpa using hs⟩, a, per, raw, d, ?_⟩
  have e0 : a.toNat = allowedNat i := by
    rw [mulDiv_ok ha, bps_nat]
    unfold allowedNat
    simp only [beq_iff_eq]
    split
    · rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    · rfl
  have el : limit.toNat = i.feed.price.toNat * i.cfg.maxConf.toNat / 10000 := mulDiv_ok hl
  have e1 := mulDiv_ok h1
  have e3 := mulDiv_ok h3
  have e4 : i.cfg.band.toUInt64.toNat = i.cfg.band.toNat := UInt16.toNat_toUInt64 _
  rw [e4, bps_nat] at e3
  refine ⟨e0, by simpa [POS_SCALE] using e1, mulDiv_ok h2, e3, ?_⟩
  have hu : (i.feed.fresh && i.feed.price > 0 && i.feed.conf <= limit) = true ↔ Usable i := by
    unfold Usable
    simp [Bool.and_eq_true, UInt64.le_iff_toNat_le, el, and_assoc]
  have hmax : (if i.feed.price < BPS_DEN then BPS_DEN else i.feed.price)
      = max i.feed.price BPS_DEN := by
    show _ = if i.feed.price ≤ BPS_DEN then BPS_DEN else i.feed.price
    by_cases h1 : i.feed.price < BPS_DEN
    · rw [ite_eq_left h1, ite_eq_left (UInt64.le_of_lt h1)]
    · rw [ite_eq_right h1]
      split
      · rename_i h2
        exact UInt64.le_antisymm (UInt64.not_lt.mp h1) h2 ▸ rfl
      · rfl
  by_cases hst : i.state = STATE_SETTLING
  · have hs' : (i.state == STATE_SETTLING) = true := by simp [hst]
    simp only [hs', Bool.not_true, Bool.false_and, Bool.true_or, ite_true,
      Bool.false_eq_true, ite_false] at h
    exact .inl ⟨hst, h.symm⟩
  · have hs' : (i.state == STATE_SETTLING) = false := by simp [hst]
    simp only [hs', Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true,
      ite_false] at h hq
    by_cases hc : (i.feed.fresh && i.feed.price > 0 && i.feed.conf <= limit) = true
    · simp only [hc, ite_true] at h
      rw [hmax] at h
      exact .inr (.inl ⟨hst, hu.mp hc, h.symm⟩)
    · have hc' := Bool.eq_false_of_ne_true hc
      simp only [hc', Bool.false_eq_true, ite_false, Bool.false_or] at h hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hq
      exact .inr (.inr ⟨hst, fun hU => hc (hu.mpr hU), hq.1.1, hq.1.2, by simpa using hq.2, h.symm⟩)

/-! ### The sentences -/

theorem refusals : Refusals := fun _ _ h => (plan_ok h).1

theorem settling : SettlingStepsToSettledPrice := by
  intro i o hs h
  obtain ⟨_, a, _, _, _, ha, _, _, _, h | h | h⟩ := plan_ok h
  · obtain ⟨_, rfl⟩ := h
    refine ⟨?_, by simp, rfl, rfl⟩
    unfold Steps
    rw [step_toNat, ha]
  · exact absurd hs h.1
  · exact absurd hs h.1

theorem usable : UsableQuoteStepsToFeed := by
  intro i o hs hu h
  have hne : i.state ≠ STATE_SETTLING := hs ▸ live_ne_settling
  obtain ⟨_, a, _, _, _, ha, _, _, _, h | h | h⟩ := plan_ok h
  · exact absurd h.1 hne
  · obtain ⟨_, _, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, ?_⟩
    unfold Steps
    rw [step_toNat, ha]
  · exact absurd hu h.2.1

theorem allowed_pos {i : CrankIn} (h1 : BPS_DEN ≤ i.mkt.mark) (h2 : 2 ≤ i.mkt.maxMove) :
    1 ≤ allowedNat i := by
  have hm := UInt64.le_iff_toNat_le.mp h1
  rw [bps_nat] at hm
  have hv : 2 ≤ i.mkt.maxMove.toNat := UInt64.le_iff_toNat_le.mp h2
  have : 1 ≤ (if i.slot = i.mkt.lastSlot + 1 then i.mkt.maxMove.toNat / 2
      else i.mkt.maxMove.toNat) := by split <;> omega
  unfold allowedNat
  have := Nat.mul_le_mul hm this
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

theorem neverStuck : NeverStuck := by
  intro i o h hne
  have hr := (plan_ok h).1
  have priced : BPS_DEN ≤ i.mkt.mark := hr.1.resolve_left fun z =>
    Bool.noConfusion (hne.symm.trans z.2)
  have hp := allowed_pos priced hr.2.2.1
  have moves : ∀ t next : UInt64, Steps i t next → i.mkt.mark ≠ t → next ≠ i.mkt.mark := by
    intro t next hs hmt heq
    unfold Steps at hs
    rw [hne, heq] at hs
    simp only [Bool.false_eq_true, ite_false] at hs
    have : i.mkt.mark.toNat ≠ t.toNat := fun c => hmt (UInt64.toNat_inj.mp c)
    unfold toward at hs
    split at hs <;> omega
  exact ⟨fun hs hm => moves _ _ (settling i o hs h).1 hm,
    fun hs hu hm => by
      obtain ⟨hl, _, _, hst⟩ := usable i o hs hu h
      rw [hl] at hst
      exact moves _ _ hst hm⟩

theorem noRepeat : FeedDownNeverRepeatsThePrice := by
  intro i o hd h
  have hne : i.state ≠ STATE_SETTLING := hd.1 ▸ live_ne_settling
  obtain ⟨_, _, _, _, _, _, _, _, _, h | h | h⟩ := plan_ok h
  · exact absurd h.1 hne
  · exact absurd h.2.1 hd.2
  · obtain ⟨_, _, he, hl, hm, rfl⟩ := h
    exact ⟨he, hl, hm, rfl, rfl, rfl⟩

theorem drift : FeedDownDriftsWithPremium := by
  intro i o hd h
  have hne : i.state ≠ STATE_SETTLING := hd.1 ▸ live_ne_settling
  obtain ⟨⟨hlo, hhi, _, hmv, hsl⟩, a, per, raw, d, ha, hper, hraw, hdd, h | h | h⟩ := plan_ok h
  · exact absurd h.1 hne
  · exact absurd h.2.1 hd.2
  obtain ⟨_, _, held, _, hm, rfl⟩ := h
  have hB := bps_nat
  replace hlo : BPS_DEN ≤ i.mkt.mark := hlo.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2)
  have hmk := UInt64.le_iff_toNat_le.mp hlo
  have hmk' := UInt64.le_iff_toNat_le.mp hhi
  -- a premium of zero gives a nudge of zero, which the repeat check refuses
  have hsome : i.mkt.premium ≠ 0 ∧ i.mkt.premium ≠ PREM_ZERO := by
    have none : i.mkt.premium = 0 ∨ i.mkt.premium = PREM_ZERO → False := by
      intro hz
      have hup : ¬ i.mkt.premium > PREM_ZERO := by
        rcases hz with hz | hz <;> rw [hz] <;> decide
      have hmag : (if i.mkt.premium == 0 then 0 else
          if i.mkt.premium > PREM_ZERO then i.mkt.premium - PREM_ZERO
          else PREM_ZERO - i.mkt.premium) = 0 := by
        rcases hz with hz | hz <;> rw [hz] <;> decide
      rw [hmag] at hper
      have h0 : (if (0 : UInt64) < i.mkt.maxMove * 100 then 0 else i.mkt.maxMove * 100) = 0 := by
        split <;> rename_i h'
        · rfl
        · exact UInt64.le_antisymm (UInt64.not_lt.mp h') (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
      rw [h0] at hper
      have hper0 : per.toNat = 0 := by rw [hper]; simp
      have hraw0 : raw.toNat = 0 := by rw [hraw, hper0]; simp
      have hn : (if raw < a then raw else a).toNat = 0 := by rw [ite_min, hraw0]; omega
      apply hm
      apply UInt64.toNat_inj.mp
      simp only [hup, decide_false, ite_false]
      have hcand := downCand_toNat i.mkt.mark (if raw < a then raw else a)
      rw [hn] at hcand
      rw [clamp_down _ _ _ _ (.inl (by omega)) hlo, hcand]
      omega
    exact ⟨fun c => none (.inl c), fun c => none (.inr c)⟩
  have hnudge : (if raw < a then raw else a).toNat = nudge i := by
    rw [ite_min]
    have h100 : (i.mkt.maxMove * 100).toNat = i.mkt.maxMove.toNat * 100 := by
      have := UInt64.le_iff_toNat_le.mp hmv
      have h' : (100 : UInt64).toNat = 100 := rfl
      have hB' : BPS_DEN.toNat = 10000 := bps_nat
      rw [UInt64.toNat_mul, h']
      omega
    have hmag : (if i.mkt.premium == 0 then 0 else
        if i.mkt.premium > PREM_ZERO then i.mkt.premium - PREM_ZERO
        else PREM_ZERO - i.mkt.premium).toNat
        = (i.mkt.premium.toNat - PREM_ZERO.toNat) + (PREM_ZERO.toNat - i.mkt.premium.toNat) := by
      have h0 : (i.mkt.premium == 0) = false := by simpa using hsome.1
      rw [h0]
      simp only [Bool.false_eq_true, ite_false]
      split <;> rename_i h'
      · have := UInt64.lt_iff_toNat_lt.mp h'
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h')]; omega
      · have h'' := mt UInt64.lt_iff_toNat_lt.mpr h'
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
    have hdt : (if i.slot - i.mkt.lastSlot < i.cfg.decay then i.slot - i.mkt.lastSlot
        else i.cfg.decay).toNat
        = min (i.slot.toNat - i.mkt.lastSlot.toNat) i.cfg.decay.toNat := by
      rw [ite_min, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hsl)]
    unfold nudge
    rw [← ha, hraw, hper, ite_min, hmag, h100, hdt]
    exact Nat.min_comm _ _
  refine ⟨hsome.1, hsome.2, fun hp => ?_, fun hp => ?_⟩
  · have hp' : i.mkt.premium > PREM_ZERO := hp
    simp only [hp', decide_true, ite_true]
    have hcand := upCand_toNat (n := if raw < a then raw else a) hhi
    have hc : i.mkt.mark ≤ MAX_PRICE → i.mkt.mark ≤
        (if (if raw < a then raw else a) <= MAX_PRICE - i.mkt.mark
          then i.mkt.mark + (if raw < a then raw else a) else MAX_PRICE) := fun _ =>
      UInt64.le_iff_toNat_le.mpr (by rw [hcand]; omega)
    rw [clamp_up _ _ _ _ hc hhi, hcand, hnudge, hdd]
    omega
  · have hp' : ¬ i.mkt.premium > PREM_ZERO := UInt64.lt_asymm hp
    simp only [hp', decide_false, ite_false]
    have hcand := downCand_toNat i.mkt.mark (if raw < a then raw else a)
    rw [clamp_down _ _ _ _ (.inl (by rw [hcand]; omega)) hlo, hcand, hnudge, hdd]
    omega

theorem inRange : MarkStaysInRange := by
  intro i o hs hset hfeed h
  have hr := (plan_ok h).1
  have hlo : i.mkt.empty = false → BPS_DEN.toNat ≤ i.mkt.mark.toNat := fun held =>
    UInt64.le_iff_toNat_le.mp (hr.1.resolve_left fun z => Bool.noConfusion (held.symm.trans z.2))
  have hhi := UInt64.le_iff_toNat_le.mp hr.2.1
  have hBM : BPS_DEN.toNat ≤ MAX_PRICE.toNat := by decide
  suffices BPS_DEN.toNat ≤ o.mark.toNat ∧ o.mark.toNat ≤ MAX_PRICE.toNat from
    ⟨UInt64.le_iff_toNat_le.mpr this.1, UInt64.le_iff_toNat_le.mpr this.2⟩
  have steps : ∀ t : UInt64, Steps i t o.mark → BPS_DEN.toNat ≤ t.toNat → t.toNat ≤ MAX_PRICE.toNat →
      BPS_DEN.toNat ≤ o.mark.toNat ∧ o.mark.toNat ≤ MAX_PRICE.toNat := by
    intro t ht h1 h2
    unfold Steps toward at ht
    split at ht
    · omega
    · rename_i held
      have := hlo (Bool.eq_false_iff.mpr held)
      split at ht <;> omega
  by_cases hst : i.state = STATE_SETTLING
  · have hb := hset hst
    exact steps _ (settling i o hst h).1 (UInt64.le_iff_toNat_le.mp hb.1)
      (UInt64.le_iff_toNat_le.mp hb.2)
  have hlive : i.state = STATE_LIVE := hs.resolve_right hst
  by_cases hu : Usable i
  · obtain ⟨hl, _, _, ht⟩ := usable i o hlive hu h
    have hp := UInt64.le_iff_toNat_le.mp (hfeed hu.1)
    have hmax : (max i.feed.price BPS_DEN).toNat = max i.feed.price.toNat BPS_DEN.toNat := by
      show (if i.feed.price ≤ BPS_DEN then BPS_DEN else i.feed.price).toNat = _
      split <;> rename_i h1
      · have := UInt64.le_iff_toNat_le.mp h1; omega
      · have := mt UInt64.le_iff_toNat_le.mpr h1; omega
    rw [hl] at ht
    exact steps _ ht (by omega) (by omega)
  have := hlo (noRepeat i o ⟨hlive, hu⟩ h).1
  obtain ⟨h0, h1, hup, hdown⟩ := drift i o ⟨hlive, hu⟩ h
  by_cases hp : PREM_ZERO < i.mkt.premium
  · rw [hup hp]; omega
  · have hp' : i.mkt.premium < PREM_ZERO :=
      UInt64.lt_of_le_of_ne (UInt64.not_lt.mp hp) h1
    rw [hdown hp']; omega

theorem firstPrice : FirstPrice := by
  intro i o z h
  have empty : i.mkt.empty = true :=
    ((plan_ok h).1.1.resolve_right fun c => by rw [z] at c; exact absurd c (by decide)).2
  have floor : i.state ≠ STATE_SETTLING → BPS_DEN ≤ i.feed.price := fun hs => by
    unfold crankPlan at h
    obtain ⟨_, _, h0⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, hf, _⟩ := Scalar.eval_ok_bind.mp h0
    have := Scalar.eval_ok_require.mp hf
    simpa [z, hs, empty] using this
  obtain ⟨_, a, _, _, _, _, _, _, _, h' | h' | h'⟩ := plan_ok h
  · obtain ⟨hs, rfl⟩ := h'
    refine .inl ⟨hs, UInt64.toNat_inj.mp ?_⟩
    rw [step_toNat, ite_eq_left empty]
  · obtain ⟨hs, hu, rfl⟩ := h'
    have big := floor hs
    have top : max i.feed.price BPS_DEN = i.feed.price := by
      show (if i.feed.price ≤ BPS_DEN then BPS_DEN else i.feed.price) = i.feed.price
      split <;> rename_i le
      · exact UInt64.le_antisymm big le
      · rfl
    refine .inr ⟨hs, hu, big, UInt64.toNat_inj.mp ?_⟩
    rw [step_toNat, ite_eq_left empty, top]
  · exact Bool.noConfusion (empty.symm.trans h'.2.2.1)

theorem crankPromises : CrankPromises :=
  { refusals, settling, usable, neverStuck, noRepeat, drift, inRange, firstPrice }

/-- One accepted price decision, in a market with open positions, moves the mark by at most
`allowed`. -/
def CrankStepBounded : Prop :=
  ∀ i o, i.state = STATE_LIVE ∨ i.state = STATE_SETTLING → i.mkt.empty = false →
    (crankPlan i).eval = .ok o →
    o.mark.toNat ≤ i.mkt.mark.toNat + allowedNat i ∧
      i.mkt.mark.toNat ≤ o.mark.toNat + allowedNat i

private theorem toward_near (mark target a : Nat) :
    toward mark target a ≤ mark + a ∧ mark ≤ toward mark target a + a := by
  unfold toward
  split <;> omega

theorem crankStepBounded : CrankStepBounded := by
  intro i o state open_ accepted
  have promises := crankPromises
  have stepped : ∀ target, Steps i target o.mark →
      o.mark.toNat ≤ i.mkt.mark.toNat + allowedNat i ∧
        i.mkt.mark.toNat ≤ o.mark.toNat + allowedNat i := by
    intro target steps
    unfold Steps at steps
    rw [open_] at steps
    simp only [Bool.false_eq_true, ↓reduceIte] at steps
    rw [steps]
    exact toward_near _ _ _
  rcases state with live | settling
  · by_cases usable : Usable i
    · exact stepped _ (promises.usable i o live usable accepted).2.2.2
    · have down : FeedDown i := ⟨live, usable⟩
      obtain ⟨set_, unset, up, dn⟩ := promises.drift i o down accepted
      have near : nudge i ≤ allowedNat i := Nat.min_le_left _ _
      rcases UInt64.lt_or_lt_of_ne unset with below | above
      · rw [dn below]
        omega
      · rw [up above]
        omega
  · exact stepped _ (promises.settling i o settling accepted).1

end Percolator.Oracles.Proofs.EwmaCrankPlan
