import Percolator.Verify.AbstractIncentivesSpecs
import Percolator.Incentives.Proofs.OpenPoolWorks
import Percolator.Incentives.Proofs.TargetsKept
import Percolator.Incentives.Proofs.Epoch

/-!
Scratch, not part of the build. The promises of the removed names of `AbstractIncentivesSpecs`, derived from the new
ones on main (24d7cf01). By wwords, from the branch incentives-swap; the last section by wfull.
-/
set_option autoImplicit false

namespace Derive

open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Verify.AbstractGovernanceSpecs

/-! ### The schedule, and an opened pool (effectiveEpochMint_bounded_and_zero_capable, PoolOpened) -/

theorem pool_opened (d : OpenPool) (h : d.ok) :
    d.rate ≤ FULL ∧ d.weight ≤ FULL ∧ d.epoch = epochAt d.cfg.before d.c.slot ∧
    scheduled d.cfg.before d.epoch ≤ d.cfg.before.terminalEpochMint.toNat ∧
    d.pool.after.epochMintCap.toNat ≤ scheduled d.cfg.before d.epoch ∧ d.pool.after.totalMinted = 0 ∧
    d.pool.after.target = d.target.key ∧ (d.rate = 0 → d.pool.after.epochMintCap.toNat = 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, epoch, -, rate, -, weight⟩ := openPool_onlyIf d h
  obtain ⟨-, -, -, -, target, -, cap, -, minted, -, -⟩ := openPool_effect d h
  have le (a b : Nat) (hb : b ≤ FULL) : a * b / FULL ≤ a :=
    Nat.div_le_of_le_mul (Nat.mul_comm FULL a ▸ Nat.mul_le_mul_left a hb)
  refine ⟨rate, weight, epoch, Nat.min_le_left .., ?_, minted, target, fun zero => ?_⟩
  · rw [cap]
    exact Nat.le_trans (le _ _ weight) (le _ _ rate)
  · rw [cap]
    unfold OpenPool.cap
    rw [zero, Nat.mul_zero, Nat.zero_div, Nat.zero_mul, Nat.zero_div]

/-! ### A new distributor (Born, MintBound) -/

theorem born (d : Init) (h : d.ok) :
    let c := d.cfg.after
    c.targetCount = 0 ∧ 1 ≤ c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
    c.activeMintBps = 10000 ∧ 2 ≤ c.epochLenSlots.toNat ∧ c.pendingMintActivateEpoch = 0 ∧ c.pendingMintBps = 0 ∧
    c.weightReserve = 0 ∧ c.mint = d.mint.key ∧ d.MintReady ∧
    AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key := by
  obtain ⟨-, -, -, -, -, -, mint, auth, -, -, len, delay, one, most⟩ := init_onlyIf d h
  obtain ⟨-, -, -, -, -, m, -, -, -, -, -, el, ad, mt, -, rate, pending, activate, count, -, reserve, -⟩ :=
    init_effect d h
  exact ⟨count, mt ▸ one, mt ▸ most, ad ▸ delay, rate, el ▸ len, activate, pending, reserve, m, mint, auth⟩

/-! ### No governance write changes what holds now (effValue_window, _timelocked, no_open_epoch_rewrite)

For the current epoch and, for the vetoes and a new target, every earlier one. For an earlier epoch after `ApplyRate`
or `ApplyWeight` it is false: see `previous_epoch_can_change`. -/

theorem keeps_now (active pending activate next now delay : UInt64) (at_ : UInt64)
    (one : 1 ≤ delay.toNat) (when_ : at_.toNat = now.toNat + delay.toNat) :
    inForce (inForce active pending activate now.toNat) next at_ now.toNat =
      inForce active pending activate now.toNat := by
  refine ite_eq_right fun h => ?_
  have := h.2
  omega

theorem rate_now (d : ApplyRate) (h : d.ok) :
    let c := d.cfg.before
    let c' := d.cfg.after
    let now := epochAt c d.c.slot
    inForce c'.activeMintBps c'.pendingMintBps c'.pendingMintActivateEpoch now =
      inForce c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch now := by
  obtain ⟨active, -, activate, -⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, delay, -⟩ := applyRate_onlyIf d h
  intro c c' now
  rw [show c'.activeMintBps = _ from active]
  refine ite_eq_right fun x => ?_
  have x2 : d.cfg.after.pendingMintActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot := x.2
  have a2 : d.cfg.after.pendingMintActivateEpoch.toNat =
      epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat := activate
  omega

theorem weight_now (d : ApplyWeight) (h : d.ok) :
    let c := d.cfg.before
    let t := d.target.before
    let t' := d.target.after
    let now := epochAt c d.c.slot
    inForce t'.activeWeight t'.pendingWeight t'.pendingActivateEpoch now =
      inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch now := by
  obtain ⟨active, -, activate, -⟩ := applyWeight_weight d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, delay, -⟩ := applyWeight_onlyIf d h
  intro c t t' now
  rw [show t'.activeWeight = _ from active]
  refine ite_eq_right fun x => ?_
  have x2 : d.target.after.pendingActivateEpoch.toNat ≤ epochAt d.cfg.before d.c.slot := x.2
  have a2 : d.target.after.pendingActivateEpoch.toNat =
      epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat := activate
  omega

theorem previous_epoch_can_change :
    inForce (inForce 10000 5000 5 7) 0 8 4 ≠ inForce 10000 5000 5 4 := by decide

theorem added_weighs_nothing (d : AddTarget) (h : d.ok) (e : Nat) (early : e ≤ epochAt d.cfg.before d.c.slot) :
    let t := d.target.after
    inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch e = 0 := by
  obtain ⟨-, -, -, -, -, -, -, active, -, activate, -⟩ := addTarget_effect d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, delay, -⟩ := addTarget_onlyIf d h
  intro t
  unfold inForce
  have a2 : d.target.after.pendingActivateEpoch.toNat =
      epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat := activate
  rw [ite_eq_right fun x => by
    have x2 : d.target.after.pendingActivateEpoch.toNat ≤ e := x.2
    omega]
  exact active

/-! ### The steps of governance (GovStep, GovSafe, govTrace_safe, Applied, applyGov_before_deadline) -/

/-- Every one of the three applies: a passed proposal of this realm, in time, of its kind, within the whole. -/
theorem applied_rate (d : ApplyRate) (h : d.ok) :
    d.Passed ∧ d.prop.before.newValue.toNat ≤ FULL ∧ 1 ≤ d.cfg.before.activationDelayEpochs.toNat ∧
    Unused d.applied ∧
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.key) d.pid
      d.applied.key ∧ d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key] := by
  have a := applyRate_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, passed, canonical, unused, delay, -, -, -, -, -, most, -⟩ := a
  obtain ⟨-, -, -, -, -, -, only⟩ := applyRate_rate d h
  exact ⟨passed, most, delay, unused, canonical, only⟩

/-- `targetCount ≤ maxTargets ≤ 1024` is kept by each step that moves the count. (No promise says it of histories.) -/
theorem count_first (d : AddFirst) (h : d.ok) :
    d.cfg.after.targetCount.toNat ≤ d.cfg.after.maxTargets.toNat ∧
    d.cfg.after.maxTargets = d.cfg.before.maxTargets := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, room, -⟩ := addFirst_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, count, -, -, -, cfg, -⟩ := addFirst_effect d h
  have max : d.cfg.after.maxTargets = d.cfg.before.maxTargets := by rw [cfg]
  exact ⟨by rw [max, count]; omega, max⟩

theorem count_add (d : AddTarget) (h : d.ok) :
    d.cfg.after.targetCount.toNat ≤ d.cfg.after.maxTargets.toNat ∧ d.cfg.after.maxTargets.toNat ≤ 1024 := by
  have a := addTarget_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, room, most, -⟩ := a
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, count, -, cfg, -⟩ := addTarget_effect d h
  have max : d.cfg.after.maxTargets = d.cfg.before.maxTargets := by rw [cfg]
  exact ⟨by rw [max, count]; omega, max ▸ most⟩

theorem added (d : AddTarget) (h : d.ok) :
    d.Passed ∧ d.prop.before.actionKind = ADD_TARGET ∧ Unused d.target ∧
    d.target.after.activeWeight = 0 ∧ d.target.after.pendingWeight = d.prop.before.newValue ∧
    d.target.after.receiptProgram = d.prop.before.receiptProgram ∧
    d.target.after.targetKey = d.prop.before.targetKey ∧
    d.target.after.pendingPropId = d.prop.before.proposalId := by
  have a := addTarget_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, passed, kind, key, -, unused, -⟩ := a
  obtain ⟨-, -, -, -, tk, receipt, -, active, pending, -, id, -⟩ := addTarget_effect d h
  exact ⟨passed, kind, unused, active, pending, receipt, tk.trans key, id⟩

/-! ### A veto (VetoPending, effValue_veto_pending, veto_reserve_nat) -/

theorem veto_rate (d : VetoRate) (h : d.ok) :
    Vetoed d.cfg d.prop d.pid d.c.slot SET_RATE ∧
    epochAt d.cfg.before d.c.slot < d.cfg.before.pendingMintActivateEpoch.toNat ∧
    d.cfg.before.pendingMintPropId = d.prop.before.proposalId ∧
    ∀ e : Nat, e ≤ epochAt d.cfg.before d.c.slot →
      let c := d.cfg.before
      let c' := d.cfg.after
      inForce c'.activeMintBps c'.pendingMintBps c'.pendingMintActivateEpoch e =
        inForce c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch e := by
  obtain ⟨-, -, -, vetoed, later, id⟩ := vetoRate_onlyIf d h
  obtain ⟨after, -⟩ := vetoRate_effect d h
  refine ⟨vetoed, later, id, fun e early => ?_⟩
  intro c c'
  rw [show c' = _ from after]
  unfold inForce
  rw [ite_eq_right fun x => x.1 rfl, ite_eq_right fun x => by
    have : d.cfg.before.pendingMintActivateEpoch.toNat ≤ e := x.2
    omega]

theorem veto_add (d : VetoAdd) (h : d.ok) :
    d.target.before.activeWeight = 0 ∧ d.target.before.pendingPropId = d.prop.before.proposalId ∧
    d.target.Closed ∧ d.cfg.after.targetCount.toNat + 1 = d.cfg.before.targetCount.toNat := by
  obtain ⟨-, -, -, -, pending, -, zero, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨closed, -, -, count, -⟩ := vetoAdd_effect d h
  obtain ⟨-, -, -, -, id, -⟩ := pending
  exact ⟨zero, id, closed, count⟩

/-! ### A submission (Submitted, CheckpointBound, uncountedSlots_clipped, activeShares_toNat) -/

theorem counted (d : Submit) :
    d.added = (d.paper.shares - d.paper.queued) * (d.to - d.from) / d.cfg.before.epochLenSlots.toNat ∧
    d.to ≤ d.c.slot.toNat ∧ d.to ≤ epochStart d.cfg.before (d.pool.before.epoch.toNat + 1) ∧
    d.paper.start ≤ d.from ∧ epochStart d.cfg.before d.pool.before.epoch.toNat ≤ d.from ∧ d.seen ≤ d.from := by
  refine ⟨rfl, Nat.min_le_left .., Nat.min_le_right .., ?_, ?_, Nat.le_max_right ..⟩
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)

theorem watermark (d : Submit) (h : d.ok) : d.seen ≤ d.chk.after.lastCountedSlot.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, last, -⟩ := submit_scores d h
  rw [last]
  split
  · rename_i pos
    have len : 0 < d.to - d.from := by
      rcases Nat.eq_zero_or_pos (d.to - d.from) with z | p
      · rw [Submit.added, z, Nat.mul_zero, Nat.zero_div] at pos
        omega
      · exact p
    have := (counted d).2.2.2.2.2
    omega
  · exact Nat.le_refl _

/-! ### A claim (Claimed) -/

theorem claimed (d : Claim) (h : d.ok) :
    d.owner.signed ∧ d.chk.before.hasClaimed = 0 ∧
    claimOpen d.cfg.before d.pool.before.epoch.toNat ≤ d.c.slot.toNat ∧
    d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat ∧
    d.pool.before.epochMintCap ≤ d.cfg.before.terminalEpochMint ∧ d.chk.after.hasClaimed = 1 := by
  have a := claim_onlyIf d h
  obtain ⟨-, -, -, signed, -, -, -, -, -, -, -, -, -, -, -, opened, -, unclaimed, -, -, -, terminal, cap, -⟩ := a
  obtain ⟨chk, -⟩ := claim_effect d h
  exact ⟨signed, unclaimed, opened, cap, terminal, by rw [chk]⟩

/-! ### Closing (drainClosedAccount_effect) -/

theorem closed_mark (d : CloseApplied) (h : d.ok) :
    d.applied.Closed ∧ d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.applied.old.lamports.toNat := by
  obtain ⟨closed, sum, -⟩ := closeApplied_effect d h
  exact ⟨closed, sum⟩

#print axioms pool_opened
#print axioms born
#print axioms watermark

/-! ### The time lock over a window, a genuine receipt, the owner's word (wfull) -/

/-- effValue_window, schedTrace_timelocked: until the delay is over, every epoch reads what held at the write. -/
theorem rate_window (d : ApplyRate) (h : d.ok) (e : Nat)
    (early : e < epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat) :
    inForce d.cfg.after.activeMintBps d.cfg.after.pendingMintBps d.cfg.after.pendingMintActivateEpoch e =
      inForce d.cfg.before.activeMintBps d.cfg.before.pendingMintBps d.cfg.before.pendingMintActivateEpoch
        (epochAt d.cfg.before d.c.slot) := by
  obtain ⟨active, -, activate, -⟩ := applyRate_rate d h
  rw [← active]
  refine ite_eq_right fun x => ?_
  have x2 := x.2
  omega

theorem weight_window (d : ApplyWeight) (h : d.ok) (e : Nat)
    (early : e < epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat) :
    inForce d.target.after.activeWeight d.target.after.pendingWeight d.target.after.pendingActivateEpoch e =
      inForce d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch
        (epochAt d.cfg.before d.c.slot) := by
  obtain ⟨active, -, activate, -⟩ := applyWeight_weight d h
  rw [← active]
  refine ite_eq_right fun x => ?_
  have x2 := x.2
  omega

/-- ReceiptGenuine, ForfeitSigned: the target is a record of this config, the receipt has the exact size and mark, names
    the target's vault or pool and belongs to its program, and the receipt's owner signed, whatever they forfeit. -/
theorem submitted (d : Submit) (h : d.ok) :
    d.owner.signed ∧ IsRecord d.target.old d.pid IncentiveTarget.size TARGET ∧ d.target.before.cfg = d.cfg.key ∧
    d.receipt.old.owner = d.target.before.receiptProgram ∧
    d.receipt.old.data.size = (if d.target.before.targetKind = 0 then 152 else 136) ∧
    byteArrayReadU32 d.receipt.old.data 0 = (if d.target.before.targetKind = 0 then 0x524C5650 else 0x52534E49) ∧
    d.paper.target = d.target.before.targetKey ∧ d.owner.key = d.paper.owner := by
  obtain ⟨-, -, -, -, -, signed, matching, -⟩ := submit_onlyIf d h
  obtain ⟨⟨-, target, cfg, -, program, -, size, mark, names, owner⟩, -⟩ := matching
  exact ⟨signed, target, cfg, program, size, mark, names, owner⟩

/-! ### The four points that were open: c, d, e, f, and the caps -/
example : TargetsWithinMax ∧ ReserveHeld ∧ WeightsWithinWhole ∧ RatesWithinWhole := by
  exact ⟨targetsWithinMax, reserveHeld, weightsWithinWhole, ratesWithinWhole⟩
example : OneTargetPerProposal := oneTargetPerProposal
theorem veto_add_checks_the_target (d : VetoAdd) (h : d.ok) :
    d.target.before.targetKey = d.prop.before.targetKey := by
  obtain ⟨-, -, -, -, -, key, -⟩ := vetoAdd_onlyIf d h
  exact key

#print axioms rate_window
#print axioms weight_window
#print axioms submitted
#print axioms veto_add_checks_the_target
#print axioms oneTargetPerProposal
#print axioms reserveHeld

end Derive
