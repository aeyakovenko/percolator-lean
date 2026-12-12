import Percolator.Verify.TypedIncentivesSpecs

/-!
# W62 & W68 - bounded, restorable governance and the exact activation notice

W62: no sequence of `SetMintRateBps` writes lifts the mint rate in force above `10_000` bps, and the
bound is a cap on the *base curve*, not a monotone-decreasing rule: an explicit trace lowers `10_000`
to `5_000` and then restores `10_000` again.

W68: an activated epoch `effEpoch ≥ curEpoch + activationDelayEpochs` starts at
`effStartSlot = genesisSlot + effEpoch * epochLenSlots`, and the remaining notice from `curSlot` is
exactly `(effEpoch - curEpoch) * epochLenSlots - (curSlot - genesisSlot) % epochLenSlots`, strictly more
than `(activationDelayEpochs - 1) * epochLenSlots`.
-/
namespace Percolator.Verify.TypedIncentivesNotice
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedIncentivesSpecs

/-! ## W62 - bounded and restorable -/

/-- A concrete two-write trace: promote `10_000` at epoch `0` scheduling `5_000`, then promote that `5_000`
    at epoch `1` scheduling `10_000` back, all inside the `10_000` bps cap. -/
theorem w62_trace :
    SchedTrace (1 : UInt64) 0 2 (Sched.mk 10_000 0 0) (Sched.mk 5_000 10_000 2) :=
  SchedTrace.apply 1 10_000
    (SchedTrace.apply 0 5_000 (SchedTrace.start _) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- W62: every trace of `SetMintRateBps` writes stays within `10_000` bps at every epoch, and governance is
    bounded rather than monotone: the trace above reduces `10_000 → 5_000` and restores `5_000 → 10_000`. -/
theorem incentives_rate_bounded_and_restorable :
    (∀ {delay : UInt64} {lo hi : Nat} {x y : Sched}, SchedTrace delay lo hi x y →
      x.active.toNat ≤ 10_000 → x.pending.toNat ≤ 10_000 →
      ∀ e : UInt64, (y.inForce e).toNat ≤ 10_000) ∧
    (∃ x y z : Sched, SchedTrace (1 : UInt64) 0 2 x y ∧ SchedTrace (1 : UInt64) 1 2 y z ∧
      x.active.toNat = 10_000 ∧ y.inForce 1 = 5_000 ∧ z.inForce 2 = 10_000 ∧ z.inForce 0 = 5_000) := by
  refine ⟨fun trace ha hp e => schedTrace_bounded trace ha hp e,
    ⟨Sched.mk 10_000 0 0, Sched.mk 10_000 5_000 1, Sched.mk 5_000 10_000 2,
      SchedTrace.apply 0 5_000 (SchedTrace.start _)
        (by decide) (by decide) (by decide) (by decide),
      SchedTrace.apply 1 10_000 (SchedTrace.start _)
        (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide, by decide⟩⟩

/-! ## W68 - exact minimum notice -/

/-- The first slot of epoch `effEpoch`. -/
def effStartSlot (genesisSlot effEpoch epochLenSlots : Nat) : Nat :=
  genesisSlot + effEpoch * epochLenSlots

theorem w68_notice (genesisSlot curSlot epochLenSlots activationDelayEpochs effEpoch : Nat)
    (pos : 0 < epochLenSlots) (one : 1 ≤ activationDelayEpochs) (started : genesisSlot ≤ curSlot)
    (h : (curSlot - genesisSlot) / epochLenSlots + activationDelayEpochs ≤ effEpoch) :
    curSlot + (activationDelayEpochs - 1) * epochLenSlots <
        effStartSlot genesisSlot effEpoch epochLenSlots ∧
      effStartSlot genesisSlot effEpoch epochLenSlots - curSlot =
        (effEpoch - (curSlot - genesisSlot) / epochLenSlots) * epochLenSlots -
          (curSlot - genesisSlot) % epochLenSlots := by
  have split := Nat.div_add_mod (curSlot - genesisSlot) epochLenSlots
  rw [Nat.mul_comm] at split
  have mod := Nat.mod_lt (curSlot - genesisSlot) pos
  have hqr : curSlot = genesisSlot + (curSlot - genesisSlot) / epochLenSlots * epochLenSlots +
      (curSlot - genesisSlot) % epochLenSlots := by omega
  have key : (curSlot - genesisSlot) / epochLenSlots * epochLenSlots +
      activationDelayEpochs * epochLenSlots ≤ effEpoch * epochLenSlots := by
    have step := Nat.mul_le_mul_right epochLenSlots h
    rwa [Nat.add_mul] at step
  have hB : epochLenSlots ≤ activationDelayEpochs * epochLenSlots := by
    have step := Nat.mul_le_mul_right epochLenSlots one
    rwa [Nat.one_mul] at step
  unfold effStartSlot
  refine ⟨?_, ?_⟩
  · rw [Nat.sub_mul, Nat.one_mul]
    omega
  · rw [Nat.sub_mul]
    omega

/-- W68: the exact remaining notice, in the compiled `UInt64` reading of the config fields. -/
theorem incentives_min_notice_slots (genesisSlot curSlot epochLenSlots activationDelayEpochs
    effEpoch : UInt64) (pos : 0 < epochLenSlots.toNat) (one : 1 ≤ activationDelayEpochs.toNat)
    (started : genesisSlot.toNat ≤ curSlot.toNat)
    (h : (curSlot.toNat - genesisSlot.toNat) / epochLenSlots.toNat +
      activationDelayEpochs.toNat ≤ effEpoch.toNat) :
    curSlot.toNat + (activationDelayEpochs.toNat - 1) * epochLenSlots.toNat <
        effStartSlot genesisSlot.toNat effEpoch.toNat epochLenSlots.toNat ∧
      effStartSlot genesisSlot.toNat effEpoch.toNat epochLenSlots.toNat - curSlot.toNat =
        (effEpoch.toNat - (curSlot.toNat - genesisSlot.toNat) / epochLenSlots.toNat) *
          epochLenSlots.toNat - (curSlot.toNat - genesisSlot.toNat) % epochLenSlots.toNat :=
  w68_notice genesisSlot.toNat curSlot.toNat epochLenSlots.toNat activationDelayEpochs.toNat
    effEpoch.toNat pos one started h

/-- Scheduling reserves the larger of the promoted current weight and the proposed future weight.
    Every selectable epoch remains within that reservation throughout the notice window and afterwards. -/
theorem incentives_notice_weight_reserved (active pending activate cur delay next epoch : UInt64)
    (one : 1 ≤ delay.toNat) (fits : cur.toNat + delay.toNat < 2 ^ 64) :
    let promoted := effValue active pending activate cur
    let reservation := if next > promoted then next else promoted
    (effValue promoted next (cur + delay) epoch).toNat ≤ reservation.toNat := by
  have nonzero : cur + delay ≠ 0 := by
    intro zero
    have sum := LeanSVM.Verify.MathAuto.toNat_add_eq fits
    rw [zero] at sum
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have nz : (cur + delay != 0) = true := by simp [nonzero]
  have bound := incentives_effective_weight_le_reservation
    (effValue active pending activate cur) next (cur + delay) epoch
  simpa only [targetWeightBound, nz, Bool.true_and, decide_eq_true_eq] using bound

open Lean Elab Command in
local elab "#audit_namespace " ns:str : command =>
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace ns.getString)

#audit_namespace "Percolator.Verify.TypedIncentivesNotice."

end Percolator.Verify.TypedIncentivesNotice