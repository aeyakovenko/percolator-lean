import Percolator.Oracles.Audit.AdapterRecord

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecord

open Percolator Percolator.Oracle Percolator.Oracles.Audit.AdapterRecord

/-- **An older publication changes nothing** but the slot of the last look. So nobody can bring back
a price that a newer publication replaced, not even one that could not be used. -/
def OlderChangesNothing : Prop :=
  ∀ s r slot, r.ok = true → r.id < s.seen → record s r slot = { s with lookedAt := slot }

/-- **The newest publication decides.** A publication at least as new as every one before it is
stored, live, with exactly its price, confidence, time and number, if it can be used. If it cannot,
its number is noted, the side is not live, and the stored publication stays. -/
def NewestDecides : Prop :=
  ∀ s r slot, r.ok = true → s.seen ≤ r.id →
    record s r slot =
      if r.usable = true then ⟨r.id, true, r.id, r.price, r.conf, r.time, slot⟩
      else { s with seen := r.id, live := false, lookedAt := slot }

/-- **A broken feed is not live,** and does not count as a publication. -/
def BrokenIsNotLive : Prop :=
  ∀ s r slot, r.ok = false → record s r slot = { s with live := false, lookedAt := slot }

/-- **Each publication moves the average at most once.** A look that moves the average stores its
publication's number, which is larger than the stored one before. -/
def MovesOnce : Prop :=
  ∀ s r slot, moves s r = true →
    (record s r slot).id = r.id ∧ (s.price = 0 ∨ s.id < r.id)

/-- **The stored number never goes back** once something is stored. -/
def NeverBack : Prop :=
  ∀ s r slot, Sound s → s.id ≤ (record s r slot).id

/-- Every look is noted. -/
def Looked : Prop := ∀ s r slot, (record s r slot).lookedAt = slot

/-- **The newest publication seen only grows.** -/
def SeenGrows : Prop := ∀ s r slot, s.seen ≤ (record s r slot).seen

theorem older : OlderChangesNothing := by
  intro s r slot ok old
  simp [record, ok, old]

theorem newest : NewestDecides := by
  intro s r slot ok new
  have : ¬ r.id < s.seen := UInt64.not_lt.mpr new
  cases use : r.usable
  all_goals simp [record, ok, this, use]

theorem broken : BrokenIsNotLive := by
  intro s r slot bad
  simp [record, bad]

theorem noted : WhatIsNoted := by
  intro s r now
  unfold record
  cases r.ok
  · rfl
  · by_cases old : r.id < s.seen
    · simp [old]
    · simp [old]

theorem movesWhen : WhatMovesTheAverage := by
  intro s r
  simp [moves, and_assoc]

theorem bps : BPS_DEN.toNat = 10000 := by decide
theorem maxp : MAX_PRICE.toNat = 1000000000000 := by decide

theorem newAverage : TheNewAverage := by
  intro s r a alpha dev slot
  refine ⟨fun stays => by simp [average, stays], fun mv am rm dv => ?_⟩
  have new : average s r a alpha dev slot = ⟨Percolator.OracleAdapter.ewmaBlendU64 a.value
      (limitDeviation a.value r.price dev) alpha, slot⟩ := by simp [average, mv]
  rw [new]
  refine ⟨?_, rfl⟩
  dsimp only
  have a' := UInt64.le_iff_toNat_le.mp am
  have r' := UInt64.le_iff_toNat_le.mp rm
  have d' := UInt64.le_iff_toNat_le.mp dv
  rw [maxp] at a' r'
  rw [bps] at d'
  have eq0 : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 :=
    fun x => ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp h⟩
  -- the limited price
  have lim : (limitDeviation a.value r.price dev).toNat =
      capped a.value.toNat r.price.toNat dev.toNat := by
    unfold limitDeviation capped
    by_cases off : dev = 0 ∨ a.value = 0
    · rw [ite_eq_left (show (dev == 0 || a.value == 0) = true by simpa using off),
        ite_eq_left (show dev.toNat = 0 ∨ a.value.toNat = 0 by
          rw [← eq0, ← eq0]
          exact off)]
    · rw [ite_eq_right (show ¬ (dev == 0 || a.value == 0) = true by simpa using off),
        ite_eq_right (show ¬ (dev.toNat = 0 ∨ a.value.toNat = 0) by
          rw [← eq0, ← eq0]
          exact off)]
      have prod : a.value.toNat * dev.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul a' d'
      have d : ((a.value * dev + (BPS_DEN - 1)) / BPS_DEN).toNat =
          (a.value.toNat * dev.toNat + 9999) / 10000 := by
        have small : a.value.toNat * dev.toNat < 2 ^ 64 := by omega
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt small,
          show (BPS_DEN - 1).toNat = 9999 by decide, Nat.mod_eq_of_lt (by omega), bps]
      dsimp only
      generalize (a.value * dev + (BPS_DEN - 1)) / BPS_DEN = l at d ⊢
      rw [← d]
      have small : l.toNat ≤ 1000000000000 := by
        rw [d]
        omega
      split
      · rename_i gt
        have gt' := UInt64.lt_iff_toNat_lt.mp gt
        have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt gt)
        split
        · rename_i far
          have far' := UInt64.lt_iff_toNat_lt.mp far
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · rename_i near
          rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at near
          omega
      · rename_i ng
        rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at ng
        have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ng)
        split
        · rename_i far
          have far' := UInt64.lt_iff_toNat_lt.mp far
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
          omega
        · rename_i near
          rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at near
          omega
  have cm : capped a.value.toNat r.price.toNat dev.toNat ≤ 1000000000000 := by
    unfold capped
    split
    all_goals omega
  rw [← lim] at cm ⊢
  generalize limitDeviation a.value r.price dev = c at cm ⊢
  -- the blend
  unfold Percolator.OracleAdapter.ewmaBlendU64 blended
  have plainNat : (a.value = 0 ∨ alpha = 0 ∨ alpha ≥ BPS_DEN) ↔
      (a.value.toNat = 0 ∨ alpha.toNat = 0 ∨ 10000 ≤ alpha.toNat) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, bps, eq0, eq0]
  by_cases plain : a.value = 0 ∨ alpha = 0 ∨ alpha ≥ BPS_DEN
  · rw [ite_eq_left (show (a.value == 0 || alpha == 0 || decide (alpha ≥ BPS_DEN)) = true by
        simpa [or_assoc] using plain), ite_eq_left (plainNat.mp plain)]
  · rw [ite_eq_right (show ¬ (a.value == 0 || alpha == 0 || decide (alpha ≥ BPS_DEN)) = true by
        simpa [or_assoc] using plain), ite_eq_right (fun h => plain (plainNat.mpr h))]
    have al : alpha.toNat < 10000 := by
      have : ¬ BPS_DEN ≤ alpha := fun h => plain (.inr (.inr h))
      rw [UInt64.le_iff_toNat_le, bps] at this
      omega
    have step : ∀ d : UInt64, d.toNat ≤ 1000000000000 →
        (if (d * alpha + (BPS_DEN - 1)) / BPS_DEN < d then (d * alpha + (BPS_DEN - 1)) / BPS_DEN
          else d).toNat = (d.toNat * alpha.toNat + 9999) / 10000 := by
      intro d small
      have prod : d.toNat * alpha.toNat ≤ 1000000000000 * 10000 :=
        Nat.mul_le_mul small (by omega)
      have within : d.toNat * alpha.toNat ≤ d.toNat * 10000 := Nat.mul_le_mul_left _ (by omega)
      have v : ((d * alpha + (BPS_DEN - 1)) / BPS_DEN).toNat =
          (d.toNat * alpha.toNat + 9999) / 10000 := by
        have p : d.toNat * alpha.toNat < 2 ^ 64 := by omega
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt p,
          show (BPS_DEN - 1).toNat = 9999 by decide, Nat.mod_eq_of_lt (by omega), bps]
      split
      · exact v
      · rename_i ge
        rw [UInt64.not_lt, UInt64.le_iff_toNat_le, v] at ge
        omega
    have bound : ∀ d : Nat, d * alpha.toNat ≤ d * 10000 := fun d =>
      Nat.mul_le_mul_left _ (by omega)
    split
    · rename_i gt
      have gt' := UInt64.lt_iff_toNat_lt.mp gt
      have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt gt)
      have st := step (c - a.value) (by omega)
      have := bound (c.toNat - a.value.toNat)
      dsimp only
      rw [UInt64.toNat_add, st, sub, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    · rename_i ng
      rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at ng
      have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ng)
      have st := step (a.value - c) (by omega)
      have b := bound (a.value.toNat - c.toNat)
      dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [st, sub]
        omega)), st, sub]
      split
      · rename_i le
        have e : c.toNat = a.value.toNat := by omega
        simp [e]
      · rfl

theorem movesOnce : MovesOnce := by
  intro s r slot m
  simp only [moves, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at m
  obtain ⟨⟨⟨ok, new⟩, use⟩, fresh⟩ := m
  have : ¬ r.id < s.seen := UInt64.not_lt.mpr new
  exact ⟨by simp [record, ok, this, use], fresh⟩

theorem neverBack : NeverBack := by
  intro s r slot sound
  unfold record
  split
  · exact UInt64.le_refl _
  · split
    · exact UInt64.le_refl _
    · rename_i new
      split
      · exact UInt64.le_trans sound.1 (UInt64.not_lt.mp new)
      · exact UInt64.le_refl _

theorem staysSound : StaysSound := by
  refine ⟨⟨by decide, fun h => by cases h⟩, fun s r slot priced sound => ?_⟩
  unfold record
  split
  · exact ⟨sound.1, fun h => by cases h⟩
  · split
    · exact sound
    · rename_i new
      split
      · rename_i use
        exact ⟨UInt64.le_refl _, fun _ => ⟨rfl, priced use⟩⟩
      · exact ⟨UInt64.le_trans sound.1 (UInt64.not_lt.mp new), fun h => by cases h⟩

theorem looked : Looked := by
  intro s r slot
  unfold record
  repeat' split
  all_goals rfl

theorem seenGrows : SeenGrows := by
  intro s r slot
  unfold record
  split
  · exact UInt64.le_refl _
  · split
    · exact UInt64.le_refl _
    · rename_i older
      have le : s.seen ≤ r.id := UInt64.not_lt.mp older
      split
      all_goals exact le

end Percolator.Oracles.Proofs.AdapterRecord
