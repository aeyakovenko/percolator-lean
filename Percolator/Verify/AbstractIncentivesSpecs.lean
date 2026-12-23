import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.Verify.ClosedAccount
import Percolator.Vault.Impl.Layout
import Percolator.Incentives.Proofs.AddFirstWorks
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.Applied
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.Calls
import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.Epoch
import Percolator.Incentives.Proofs.History
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Proofs.OpenPoolWorks
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.Twice
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect

/-!
# Percolator.Verify.AbstractIncentivesSpecs

The incentives module's theorem names, each as the sentences of `Percolator/Incentives/Audit/` that say the same about
a real transaction.
The last part is arithmetic about issuance that stands without the program.
-/
set_option autoImplicit false

namespace Percolator.Verify.AbstractIncentivesSpecs

open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Verify.AbstractGovernanceSpecs

/-- A claim is owner-signed, unclaimed, not before the claim-open slot, pays `score * cap / totalScore`, stays within
the pool's cap, marks the checkpoint and calls only `MintTo`. -/
theorem incentives_claimEpoch_strictly_bounded : Claim.OnlyIf ∧ Claim.Effect :=
  ⟨claim_onlyIf, claim_effect⟩

/-- A submission needs the receipt owner's signature. -/
theorem submitReceipt_requires_owner_signer : Submit.OnlyIf := submit_onlyIf

/-- A submission writes only the pool's total and the checkpoint, and no slot of a receipt is counted twice.
Queued shares earn nothing and the other shares go on earning while a withdrawal is requested. -/
theorem incentives_submitReceipt_readonly_and_anti_double_count : Submit.OnlyIf ∧ Submit.Scores ∧ NoSlotTwice :=
  ⟨submit_onlyIf, submit_scores, noSlotTwice⟩

/-- A pool opens during its own epoch, with this target's share of the scheduled amount, and nothing minted; all
pools of an epoch together stay within the schedule. -/
theorem incentives_initEpochPool_cap_within_schedule : OpenPool.OnlyIf ∧ OpenPool.Effect ∧ EpochWithinSchedule :=
  ⟨openPool_onlyIf, openPool_effect, epochWithinSchedule⟩

/-- A submission is before its pool's claim-open slot, a claim at or after it. -/
theorem incentives_submit_claim_disjoint_windows : Submit.OnlyIf ∧ Claim.OnlyIf := ⟨submit_onlyIf, claim_onlyIf⟩

/-- What a config starts with: no targets, the full rate, nothing pending, the bounds on targets, delay and epoch
length. The config is left building until the last first target is added. -/
theorem incentives_init_birth_bounds : Init.OnlyIf ∧ Init.Effect := ⟨init_onlyIf, init_effect⟩

/-- The reward mint is a classic SPL mint that only the program's address can mint and nobody can freeze, and the
config stores it. -/
theorem incentives_init_checks_mint_and_freeze_auth : Init.OnlyIf ∧ Init.Effect := ⟨init_onlyIf, init_effect⟩

/-- Only the signing owner closes a checkpoint, once claims are open for its last epoch, an unclaimed score only
with the forfeit byte; the owner gets the lamports and nothing else is written. -/
theorem incentives_closeReceiptCheckpoint_owner_signed_once_claims_open :
    CloseCheckpoint.OnlyIf ∧ CloseCheckpoint.Effect :=
  ⟨closeCheckpoint_onlyIf, closeCheckpoint_effect⟩

/-- After a checkpoint is closed, no later submission is for its last epoch, while the schedule is the same. -/
theorem incentives_closeReceiptCheckpoint_later_slots_cannot_resubmit_last_epoch (d₁ : CloseCheckpoint) (d₂ : Submit)
    (closed : d₁.ok) (submitted : d₂.ok) (later : d₁.c.slot.toNat ≤ d₂.c.slot.toNat)
    (start : d₂.cfg.before.genesisSlot = d₁.cfg.before.genesisSlot)
    (length : d₂.cfg.before.epochLenSlots = d₁.cfg.before.epochLenSlots)
    (same : d₁.chk.before.lastEpoch = d₂.pool.before.epoch) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, opened, -⟩ := closeCheckpoint_onlyIf d₁ closed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, early, -⟩ := submit_onlyIf d₂ submitted
  have window : claimOpen d₂.cfg.before d₂.pool.before.epoch.toNat =
      claimOpen d₁.cfg.before d₁.chk.before.lastEpoch.toNat := by
    unfold claimOpen epochStart
    rw [start, length, same]
  omega

/-- A marker is closed only when its proposal has expired, by the slot it stores, and its payer gets the lamports. -/
theorem incentives_closeAppliedProposal_drains_after_deadline :
    CloseApplied.OnlyIf ∧ CloseApplied.Effect ∧ ApplyRate.Marks ∧ ApplyWeight.Marks :=
  ⟨closeApplied_onlyIf, closeApplied_effect, applyRate_marks, applyWeight_marks⟩

/-- A proposal that was applied is not applied again, also after its marker is closed. -/
theorem incentives_closeAppliedProposal_later_slots_cannot_reapply : NoApplyTwice := noApplyTwice

/-- A vetoed proposal cannot be applied: each op that applies one asks that it passed. -/
theorem incentives_applyGov_rejects_vetoed (rate : ApplyRate) (weight : ApplyWeight) (add : AddTarget) :
    (rate.prop.before.passed = VETOED → ¬ rate.ok) ∧ (weight.prop.before.passed = VETOED → ¬ weight.ok) ∧
    (add.prop.before.passed = VETOED → ¬ add.ok) := by
  refine ⟨fun vetoed ok => ?_, fun vetoed ok => ?_, fun vetoed ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := applyRate_onlyIf rate ok
    exact absurd (passed.2.2.2.2.2.1.symm.trans vetoed) (by decide)
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := applyWeight_onlyIf weight ok
    exact absurd (passed.2.2.2.2.2.1.symm.trans vetoed) (by decide)
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := addTarget_onlyIf add ok
    exact absurd (passed.2.2.2.2.2.1.symm.trans vetoed) (by decide)

/-- What applying a proposal asks and writes: governance changes a pending rate or weight from the next delay on, or
adds a target; the schedule is fixed. Nothing needs a grace window around an epoch, because nothing reads
the rate or weight of a past epoch: a pool stores its cap when it opens, in its own epoch. -/
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable :
    ApplyRate.OnlyIf ∧ ApplyRate.Rate ∧ ApplyWeight.OnlyIf ∧ ApplyWeight.Weight ∧ AddTarget.OnlyIf ∧
    AddTarget.Effect ∧ ScheduleFixed ∧ PoolsKept :=
  ⟨applyRate_onlyIf, applyRate_rate, applyWeight_onlyIf, applyWeight_weight, addTarget_onlyIf, addTarget_effect,
    scheduleFixed, poolsKept⟩

/-- A pending change that has not started can be cancelled by a veto, and what a veto writes. A vetoed added target is closed. -/
theorem incentives_vetoPendingActivation_spec :
    VetoRate.OnlyIf ∧ VetoRate.Effect ∧ VetoWeight.OnlyIf ∧ VetoWeight.Effect ∧ VetoAdd.OnlyIf ∧ VetoAdd.Effect :=
  ⟨vetoRate_onlyIf, vetoRate_effect, vetoWeight_onlyIf, vetoWeight_effect, vetoAdd_onlyIf, vetoAdd_effect⟩

/-- No fake receipt and none counted or claimed twice: a submission checks the receipt against its target, each record
is at the one address of its own fields, and no slot is scored and no epoch claimed twice. -/
theorem incentives_receipt_no_fake_and_no_double_spend :
    Submit.OnlyIf ∧ Claim.OnlyIf ∧ OpenPool.OnlyIf ∧ RecordsAtTheirAddress ∧ NoSlotTwice ∧ NoClaimTwice :=
  ⟨submit_onlyIf, claim_onlyIf, openPool_onlyIf, recordsAtTheirAddress, noSlotTwice, noClaimTwice⟩

/-- Only the claim calls the token program, one mint within the pool's cap. The ops that create a
record call the System program. -/
theorem incentives_only_cpi_is_capped_mint : OnlyClaimCallsToken := onlyClaimCallsToken

/-- The weights held back for the targets of a distributor stay within its reserve and the reserve within the whole,
and so the pools of one epoch stay within its schedule. -/
theorem incentives_registry_trace_global_cap : WeightsWithinWhole ∧ EpochWithinSchedule :=
  ⟨weightsWithinWhole, epochWithinSchedule⟩

/-- A submission reads the receipt of a vault (kind 0) or of an insurance or buffer pool at the offsets of the live
`PvReceipt` and `InsReceipt` layouts, and neither live magic is zero or the closed-receipt tombstone. -/
theorem incentives_receipt_layout_parity (data : ByteArray) :
    receiptOf 0 data =
      { target := byteArrayReadPubkey data PercolatorVault.PvRecOff.vault.toNat
        owner := byteArrayReadPubkey data PercolatorVault.PvRecOff.owner.toNat
        shares := (byteArrayReadU64 data PercolatorVault.PvRecOff.shares.toNat).toNat
        queued := (byteArrayReadU64 data PercolatorVault.PvRecOff.pendingWithdrawShares.toNat).toNat
        start := (byteArrayReadU64 data PercolatorVault.PvRecOff.startSlot.toNat).toNat } ∧
    receiptOf 1 data =
      { target := byteArrayReadPubkey data InsuranceModule.InsRecOff.pool.toNat
        owner := byteArrayReadPubkey data InsuranceModule.InsRecOff.owner.toNat
        shares := (byteArrayReadU64 data InsuranceModule.InsRecOff.shares.toNat).toNat
        queued := (byteArrayReadU64 data InsuranceModule.InsRecOff.pendingWithdrawShares.toNat).toNat
        start := (byteArrayReadU64 data InsuranceModule.InsRecOff.startSlot.toNat).toNat } ∧
    PercolatorVault.PvRecOff.size = 152 ∧ PercolatorVault.MAGIC_PVREC = 0x524C5650 ∧
    InsuranceModule.InsRecOff.size = 136 ∧ InsuranceModule.MAGIC_INS_RECPT = 0x52534E49 ∧
    PercolatorVault.MAGIC_PVREC ≠ 0 ∧ PercolatorVault.MAGIC_PVREC ≠ MAGIC_CLOSED ∧
    InsuranceModule.MAGIC_INS_RECPT ≠ 0 ∧ InsuranceModule.MAGIC_INS_RECPT ≠ MAGIC_CLOSED := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Governance can at most move weight among the targets and change future emissions: the schedule of a distributor
never changes, the pools of an epoch stay within it, those of the running epoch within its rate, and an opened pool
keeps its cap. -/
theorem gov_at_best_future_tail_emissions_only :
    ScheduleFixed ∧ EpochWithinSchedule ∧ RunningEpochAtItsRate ∧ PoolsKept :=
  ⟨scheduleFixed, epochWithinSchedule, runningEpochAtItsRate, poolsKept⟩

/-- Each op that applies a proposal asks that it is before the proposal's apply deadline, among what `OnlyIf`
says. -/
theorem incentives_applyGov_before_deadline : ApplyRate.OnlyIf ∧ ApplyWeight.OnlyIf ∧ AddTarget.OnlyIf :=
  ⟨applyRate_onlyIf, applyWeight_onlyIf, addTarget_onlyIf⟩

/-- The mint the program's schedule gives an epoch (`scheduled`, the one `OpenPool.Effect` uses) never falls from one
epoch to the next and never exceeds the terminal mint. -/
theorem incentives_baseEpochMint_monotone_and_capped (c : IncentiveConfig) :
    (∀ e, scheduled c e ≤ scheduled c (e + 1)) ∧ ∀ e, scheduled c e ≤ c.terminalEpochMint.toNat := by
  unfold scheduled
  refine ⟨fun e => ?_, fun e => Nat.min_le_left _ _⟩
  rw [Nat.add_one_mul]
  omega

/-- Smooth warm-up: epoch 0 gives the initial mint (when it is at most the terminal mint) and each epoch rises by at
most the ramp step. -/
theorem incentives_warmup_epoch0_and_step_bound (c : IncentiveConfig)
    (ordered : c.initEpochMint.toNat ≤ c.terminalEpochMint.toNat) :
    scheduled c 0 = c.initEpochMint.toNat ∧ ∀ e, scheduled c (e + 1) ≤ scheduled c e + c.rampStep.toNat := by
  unfold scheduled
  refine ⟨by omega, fun e => ?_⟩
  rw [Nat.add_one_mul]
  omega

/-! ## Arithmetic of issuance -/

theorem Kit.mul_bps_div_le {a b : Nat} (hb : b ≤ 10_000) : a * b / 10_000 ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm 10_000 a ▸ Nat.mul_le_mul_left a hb)

/-- Natural-number schedule `min(terminal, init + e * ramp)`. -/
def baseEpochMintNat (init ramp terminal e : Nat) : Nat := min terminal (init + e * ramp)

/-- Emission of epoch `e` at a rate of `bps` basis points. -/
def effectiveEpochMintNat (init ramp terminal bps e : Nat) : Nat := baseEpochMintNat init ramp terminal e * bps / 10_000

/-- Per-epoch minted totals and the cumulative supply after any sequence of claims in epochs `< E`. Each step
    carries exactly the guard proven for `ClaimEpoch`: `totalMinted + payout ≤ epochMintCap`. -/
inductive ClaimTrace (cap : Nat → Nat) (E : Nat) : (Nat → Nat) → Nat → Prop
  | genesis : ClaimTrace cap E (fun _ => 0) 0
  | claim {minted : Nat → Nat} {total : Nat} (e payout : Nat) : ClaimTrace cap E minted total → e < E →
      minted e + payout ≤ cap e →
      ClaimTrace cap E (fun x => if x = e then minted e + payout else minted x) (total + payout)

/-- Arithmetic only; what the program promises is `ClaimsWithinSchedule`. -/
theorem incentives_cumulative_issuance_bounded {init ramp terminal E total : Nat} {cap minted : Nat → Nat}
    (capped : ∀ e, cap e ≤ baseEpochMintNat init ramp terminal e) (trace : ClaimTrace cap E minted total) :
    total ≤ sumTo (baseEpochMintNat init ramp terminal) E ∧
    sumTo (baseEpochMintNat init ramp terminal) E ≤ E * terminal := by
  obtain ⟨rfl, le⟩ : total = sumTo minted E ∧ ∀ e, minted e ≤ cap e := by
    induction trace with
    | genesis => exact ⟨by induction E with grind [sumTo], fun _ => Nat.zero_le _⟩
    | @claim m _ e payout _ early guard ih => grind [sumTo_update m e (m e + payout) E]
  clear trace
  induction E with grind [sumTo, baseEpochMintNat]

open Kit

/-- A target's share of an epoch's amount. -/
def targetEpochCapNat (budget weight : Nat) : Nat := budget * weight / 10_000

/-- A target owns its cap and its receipt denominator. Other targets' receipts are excluded. -/
def isolatedTargetScore (target : Nat) (receipts : List (Nat × Nat)) : Nat :=
  ((receipts.filter (fun r => r.1 == target)).map Prod.snd).sum

/-- Appending arbitrarily inflated shares of another target changes neither this target's denominator
    nor its cap nor any payout. This quantifies over the other target's complete receipt history.
Arithmetic only; what the program promises is `ClaimsWithinPool`: each pool has its own cap
and total. -/
theorem incentives_cross_target_cap_isolated (a b budget weight score : Nat)
    (receipts inflated : List (Nat × Nat)) (different : b ≠ a) (foreign : ∀ r ∈ inflated, r.1 = b) :
    let cap := targetEpochCapNat budget weight
    isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts ∧
    (cap, score * cap / isolatedTargetScore a (receipts ++ inflated)) =
      (cap, score * cap / isolatedTargetScore a receipts) := by
  have empty : inflated.filter (fun r => r.1 == a) = [] := List.filter_eq_nil_iff.mpr (by grind)
  simp only [isolatedTargetScore, List.filter_append, empty, List.append_nil, and_self]

theorem Kit.sum_map_le {α : Type} (keys : List α) {f g : α → Nat} (le : ∀ t ∈ keys, f t ≤ g t) :
    (keys.map f).sum ≤ (keys.map g).sum := by induction keys with grind

private theorem targetCaps_mul_le (budget : Nat) (weights : List Nat) :
    (weights.map (targetEpochCapNat budget)).sum * 10_000 ≤ budget * weights.sum := by
  induction weights with grind [targetEpochCapNat, Nat.mul_add]

/-- Flooring each target's slice conserves the global budget, which itself stays below the base curve.
Arithmetic only; what the program promises is `EpochWithinSchedule`. -/
theorem incentives_global_epoch_cap_conserved (init ramp terminal bps epoch : Nat) (weights : List Nat)
    (weightBound : weights.sum ≤ 10_000) (rateBound : bps ≤ 10_000) :
    let base := baseEpochMintNat init ramp terminal epoch
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ base := by
  have total := targetCaps_mul_le (effectiveEpochMintNat init ramp terminal bps epoch) weights
  have bound := Nat.mul_le_mul_left (effectiveEpochMintNat init ramp terminal bps epoch) weightBound
  exact ⟨by omega, mul_bps_div_le rateBound⟩

/-- Target-indexed claims retain separate cumulative ledgers, only registered keys can claim, and
    `cumMinted` is the running total of all payouts. -/
inductive TargetClaimTrace (keys : List Nat) (cap : Nat → Nat) : (Nat → Nat) → Nat → Prop
  | nil : TargetClaimTrace keys cap (fun _ => 0) 0
  | claim {minted : Nat → Nat} {cumMinted : Nat} (t payout : Nat) :
      TargetClaimTrace keys cap minted cumMinted → t ∈ keys → minted t + payout ≤ cap t →
      TargetClaimTrace keys cap (fun u => if u = t then minted t + payout else minted u) (cumMinted + payout)

private theorem sum_update_of_mem {keys : List Nat} (nodup : keys.Nodup) (t : Nat) (minted : Nat → Nat) (payout : Nat) :
    (keys.map (fun u => if u = t then minted t + payout else minted u)).sum =
      (keys.map minted).sum + if t ∈ keys then payout else 0 := by induction keys with grind

/-- Arithmetic only; what the program promises is `ClaimsWithinPool`. -/
theorem incentives_target_claim_trace_bounded {keys : List Nat} {cap minted : Nat → Nat} {cumMinted : Nat}
    (trace : TargetClaimTrace keys cap minted cumMinted) : ∀ target, minted target ≤ cap target := by
  induction trace with grind

/-- The running payout total of a claim trace over distinct registered keys is exactly the per-key sum.
Arithmetic only; what the program promises is `ClaimsWithinPool`. -/
theorem incentives_target_claim_trace_exact {keys : List Nat} (nodup : keys.Nodup) {cap minted : Nat → Nat}
    {cumMinted : Nat} (trace : TargetClaimTrace keys cap minted cumMinted) : cumMinted = (keys.map minted).sum := by
  induction trace with simp_all [sum_update_of_mem nodup, List.map_const']

/-- Any number and order of claims across registered target pools pays out exactly the per-key sum, which stays
    below their summed caps and the epoch budget.
Arithmetic only; what the program promises is `ClaimsWithinSchedule` and
`EpochWithinSchedule`. -/
theorem incentives_target_indexed_global_issuance (keys : List Nat) (nodup : keys.Nodup)
    (weight minted : Nat → Nat) (cumMinted : Nat) (init ramp terminal bps epoch : Nat)
    (trace : TargetClaimTrace keys (fun t => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch) (weight t)) minted cumMinted)
    (weights : (keys.map weight).sum ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    cumMinted = (keys.map minted).sum ∧
    cumMinted ≤ (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ∧
    (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ≤ budget ∧
    budget ≤ baseEpochMintNat init ramp terminal epoch := by
  have exact := incentives_target_claim_trace_exact nodup trace
  exact ⟨exact, exact ▸ sum_map_le keys fun t _ => incentives_target_claim_trace_bounded trace t,
    by simpa only [List.map_map, Function.comp_def] using
      incentives_global_epoch_cap_conserved init ramp terminal bps epoch (keys.map weight) weights rate⟩

/-! ## User stories -/

/-- Governance reaches future emissions only. An opened pool keeps its cap (`PoolsKept`, inside `gov_at_best_future_tail_emissions_only`). -/
story_theorem story_gov_future_emissions_only := gov_at_best_future_tail_emissions_only ∧
  incentives_applyGov_before_deadline

/-- Issuance is strictly capped. -/
story_theorem story_incentives_issuance_strictly_capped := incentives_initEpochPool_cap_within_schedule ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_cumulative_issuance_bounded ∧
  incentives_init_checks_mint_and_freeze_auth ∧ incentives_only_cpi_is_capped_mint

/-- Earning needs no close or move of a position, submissions of an epoch precede its claims, and an opened pool keeps
its cap. -/
story_theorem story_incentives_no_close_and_fair_split := incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_submit_claim_disjoint_windows ∧ gov_at_best_future_tail_emissions_only

/-- No fake receipt and no receipt spent twice, over the live receipt layouts. -/
story_theorem story_incentives_no_fake_or_double_spend_receipt := incentives_receipt_no_fake_and_no_double_spend ∧
  incentives_receipt_layout_parity

/-- Governance holds no custody, mint or freeze authority and reaches future emissions only; stakes stay locked until
the vote ends; a pending change can be vetoed by a strict majority. -/
story_theorem gov_51pct_bounded_to_future_emissions_and_locked_stake :=
  gov_at_best_future_tail_emissions_only ∧ gov_no_mint_authority_or_treasury ∧
  incentives_only_cpi_is_capped_mint ∧ gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  Percolator.Governance.Proofs.Decide.veto_whoCan ∧ Percolator.Governance.Proofs.Decide.veto_effect ∧
  incentives_vetoPendingActivation_spec

end Percolator.Verify.AbstractIncentivesSpecs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
