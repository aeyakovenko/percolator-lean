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
# Percolator.Incentives.Proofs.OldNames

Draft for the swap, not part of the deployed program. The theorem names of `Percolator.Verify.AbstractIncentivesSpecs`,
each as the new sentences that say the same about a real transaction. Where the new program behaves differently, the
docstring says so. At the swap these replace the old handler theorems under the same names.
-/
set_option autoImplicit false

namespace Percolator.Incentives.OldNames

open LeanSVM LeanSVM.Verify

/-- A claim is owner-signed, unclaimed, not before the claim-open slot, pays `score * cap / totalScore`, stays within
the pool's cap, marks the checkpoint and calls only `MintTo`. -/
theorem incentives_claimEpoch_strictly_bounded : Claim.OnlyIf ∧ Claim.Effect :=
  ⟨claim_onlyIf, claim_effect⟩

/-- A submission needs the receipt owner's signature. -/
theorem submitReceipt_requires_owner_signer : Submit.OnlyIf := submit_onlyIf

/-- A submission writes only the pool's total and the checkpoint, and no slot of a receipt is counted twice.
Changed on purpose: queued shares earn nothing and the other shares go on earning while a withdrawal is requested;
the old program stopped at the request slot. -/
theorem incentives_submitReceipt_readonly_and_anti_double_count : Submit.OnlyIf ∧ Submit.Scores ∧ NoSlotTwice :=
  ⟨submit_onlyIf, submit_scores, noSlotTwice⟩

/-- A pool opens during its own epoch, with this target's share of the scheduled amount, and nothing minted; all
pools of an epoch together stay within the schedule. -/
theorem incentives_initEpochPool_cap_within_schedule : OpenPool.OnlyIf ∧ OpenPool.Effect ∧ EpochWithinSchedule :=
  ⟨openPool_onlyIf, openPool_effect, epochWithinSchedule⟩

/-- A submission is before its pool's claim-open slot, a claim at or after it. -/
theorem incentives_submit_claim_disjoint_windows : Submit.OnlyIf ∧ Claim.OnlyIf := ⟨submit_onlyIf, claim_onlyIf⟩

/-- What a config starts with: no targets, the full rate, nothing pending, the bounds on targets, delay and epoch
length. The config is left building until the last first target is added; the old program made it active at once. -/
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

/-- A marker is closed only when its proposal has expired, by the slot it stores, and its payer gets the lamports.
Changed on purpose: the old program paid an account that the caller chose. -/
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
adds a target; the schedule is fixed. Changed on purpose: there is no grace-window rule any more, because nothing reads
the rate or weight of a past epoch: a pool stores its cap when it opens, in its own epoch. -/
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable :
    ApplyRate.OnlyIf ∧ ApplyRate.Rate ∧ ApplyWeight.OnlyIf ∧ ApplyWeight.Weight ∧ AddTarget.OnlyIf ∧
    AddTarget.Effect ∧ ScheduleFixed ∧ PoolsKept :=
  ⟨applyRate_onlyIf, applyRate_rate, applyWeight_onlyIf, applyWeight_weight, addTarget_onlyIf, addTarget_effect,
    scheduleFixed, poolsKept⟩

/-- A pending change that has not started can be cancelled by a veto, and what a veto writes. A vetoed added target is
closed; the old program left its record with no tag. -/
theorem incentives_vetoPendingActivation_spec :
    VetoRate.OnlyIf ∧ VetoRate.Effect ∧ VetoWeight.OnlyIf ∧ VetoWeight.Effect ∧ VetoAdd.OnlyIf ∧ VetoAdd.Effect :=
  ⟨vetoRate_onlyIf, vetoRate_effect, vetoWeight_onlyIf, vetoWeight_effect, vetoAdd_onlyIf, vetoAdd_effect⟩

/-- No fake receipt and none counted or claimed twice: a submission checks the receipt against its target, each record
is at the one address of its own fields, and no slot is scored and no epoch claimed twice. -/
theorem incentives_receipt_no_fake_and_no_double_spend :
    Submit.OnlyIf ∧ Claim.OnlyIf ∧ OpenPool.OnlyIf ∧ RecordsAtTheirAddress ∧ NoSlotTwice ∧ NoClaimTwice :=
  ⟨submit_onlyIf, claim_onlyIf, openPool_onlyIf, recordsAtTheirAddress, noSlotTwice, noClaimTwice⟩

/-- Only the claim calls the token program, one mint within the pool's cap. Changed on purpose: the ops that create a
record call the System program; the old ones wrote accounts made beforehand by `AllocRecord`. -/
theorem incentives_only_cpi_is_capped_mint : OnlyClaimCallsToken := onlyClaimCallsToken

/-- The weights held back for the targets of a distributor stay within its reserve and the reserve within the whole,
and so the pools of one epoch stay within its schedule. In place of the registry theorems about the old handlers. -/
theorem incentives_registry_trace_global_cap : WeightsWithinWhole ∧ EpochWithinSchedule :=
  ⟨weightsWithinWhole, epochWithinSchedule⟩

end Percolator.Incentives.OldNames

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.OldNames."
