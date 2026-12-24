import Percolator.Incentives.Audit.History
import Percolator.Incentives.Audit.Calls
import Percolator.Incentives.Audit.AddFirst
import Percolator.Incentives.Audit.Init
import Percolator.Incentives.Audit.OpenPool
import Percolator.Incentives.Audit.CloseCheckpoint
import Percolator.Incentives.Audit.CloseApplied
import Percolator.Incentives.Audit.Veto
import Percolator.Incentives.VaultReceipt
import Percolator.Core.Audit.Never
import Percolator.Incentives.Proofs.Twice
import Percolator.Incentives.Proofs.TargetsKept
/-!
The old main theorems of `Verify/AbstractIncentivesSpecs.lean` (before 24d7cf01), stated over records and calls and
derived from the new sentences only. Each new sentence is a hypothesis.
-/
/-!
## Index: one theorem per old main theorem, from the new sentences as hypotheses

Old name (without `incentives_`) -> theorem here.
baseEpochMint_monotone_and_capped: schedule_capped_monotone. warmup_epoch0_and_step_bound: warm_up.
effectiveEpochMint_bounded_and_zero_capable: effective_mint. effective_weight_le_reservation: weight_le_reservation.
effective_weights_le_reserve: weights_le_reserved, weights_within. reserved_global_epoch_cap,
global_epoch_cap_conserved, registry_trace_global_cap: global_epoch_cap. registry_trace_preserved: registry_invariant.
registry_empty, born_registry: registry_born. genesis_registry: registry_first. addTarget_registry_preserved:
registry_add. setWeight_reserve_accounted, setWeight_registry_preserved: applied_weight. veto_reserve_nat,
veto_registry_preserved: veto_reserve, veto_weight, veto_add.
cumulative_issuance_bounded, target_claim_trace_*, target_indexed_global_issuance: cumulative.
schedTrace_bounded, schedTrace_timelocked, govTrace_safe, gov_at_best_future_tail_emissions_only: trace_bounded,
trace_timelocked, gov_trace, weight_trace. applyGov_cpi_free_...: applied_rate, applied_weight, added_target (calls:
only_capped_mint). applyGov_before_deadline: before_deadline. applyGov_rejects_vetoed: vetoed_never_applied.
no_open_epoch_rewrite: open_epoch_kept, no_earlier_pool, submit_reads_no_rate, claim_reads_no_rate.
vetoPendingActivation_spec: veto_rate, veto_weight, veto_add, old_veto_add.
submitReceipt_requires_owner_signer, submitReceipt_readonly_and_anti_double_count,
receipt_no_fake_and_no_double_spend: submitted, resubmit_counts_nothing, NoSlotTwice, NoClaimTwice.
initEpochPool_cap_within_schedule: pool_opened. claimEpoch_strictly_bounded: claimed.
submit_claim_disjoint_windows: windows_disjoint, grace. init_birth_bounds, init_checks_mint_and_freeze_auth:
born_and_mint. only_cpi_is_capped_mint: only_capped_mint. allocRecord_system_only_and_canonical_pda: alloc_pool.
drainClosedAccount_effect: helper of the close ops (checkpoint_closed, mark_closed, veto_add).
closeReceiptCheckpoint_*: checkpoint_closed, closed_checkpoint_no_resubmit. closeAppliedProposal_*: mark_closed,
closed_no_reapply_rate, closed_no_reapply_weight, added_once. receipt_layout_parity: incentives_receipt_layout_parity.
claim_prefix: claim_prefix. claim_epoch: claim_epoch. inc_op1_coreRely, inc_op8_coreRely,
incentives_nonCpi_coreRely: core_rely.
Helpers of the old handler functions (no line of their own): baseEpochMint_toNat, activeShares_toNat,
uncountedSlots_*, effValue_*, Sched.*, govStep_safe, graceWord_rule, open_submission_epochs, submitGraceSlots_toNat,
WritesOnly.pool_kept, Kit.*, init_spec, parsePrefix3_ok, open_now.
-/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator.Incentives
namespace DeriveIncentives

/-! ## The schedule (monotone, capped, warm-up) -/

theorem schedule_capped_monotone (c : IncentiveConfig) :
    (∀ e, scheduled c e ≤ c.terminalEpochMint.toNat) ∧
    (∀ e later, e ≤ later → scheduled c e ≤ scheduled c later) :=
  ⟨fun _ => Nat.min_le_left .., fun e later le => Nat.le_min.mpr ⟨Nat.min_le_left ..,
    Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩⟩

theorem warm_up (c : IncentiveConfig) (le : c.initEpochMint.toNat ≤ c.terminalEpochMint.toNat) :
    scheduled c 0 = c.initEpochMint.toNat ∧ ∀ e, scheduled c (e + 1) ≤ scheduled c e + c.rampStep.toNat := by
  unfold scheduled
  refine ⟨by omega, fun e => ?_⟩
  rw [Nat.succ_mul]
  omega

/-! ## A new value and the epochs before it -/

theorem inForce_before {active pending activate : UInt64} {now e : Nat} {next act' : UInt64}
    (later : e < act'.toNat) :
    inForce (inForce active pending activate now) next act' e = inForce active pending activate now := by
  unfold inForce
  split <;> split <;> first | rfl | omega

theorem inForce_le {active pending activate bound : UInt64} {e : Nat} (a : active.toNat ≤ bound.toNat)
    (p : pending.toNat ≤ bound.toNat) : (inForce active pending activate e).toNat ≤ bound.toNat := by
  unfold inForce; split <;> assumption

theorem inForce_settled {active pending activate : UInt64} {e now : Nat} (past : e ≤ now)
    (settled : activate = 0 ∨ activate.toNat ≤ e ∨ now < activate.toNat) :
    inForce active pending activate e = inForce active pending activate now := by
  unfold inForce
  rcases settled with s | s | s
  · simp [s]
  · by_cases z : activate = 0
    · simp [z]
    · rw [if_pos ⟨z, s⟩, if_pos ⟨z, Nat.le_trans s past⟩]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- A rate or weight pair, and one governance write to it at epoch `cur`. -/
structure Sched where
  active : UInt64
  pending : UInt64
  activate : UInt64

def Sched.at (x : Sched) (e : Nat) : UInt64 := inForce x.active x.pending x.activate e

/-- `y` is `x` after a write at epoch `cur` with delay `delay`. -/
def Wrote (delay cur : Nat) (next : UInt64) (x y : Sched) : Prop :=
  y.active = x.at cur ∧ y.pending = next ∧ y.activate.toNat = cur + delay

def rateOf (c : IncentiveConfig) : Sched := ⟨c.activeMintBps, c.pendingMintBps, c.pendingMintActivateEpoch⟩
def weightOf (t : IncentiveTarget) : Sched := ⟨t.activeWeight, t.pendingWeight, t.pendingActivateEpoch⟩

theorem wrote_window {delay cur : Nat} {next : UInt64} {x y : Sched} (w : Wrote delay cur next x y) {e : Nat}
    (early : e < cur + delay) : y.at e = x.at cur := by
  obtain ⟨a, p, t⟩ := w
  unfold Sched.at at a ⊢
  rw [a, p]
  exact inForce_before (by omega)

/-- Any sequence of writes, each at an epoch in `[lo, hi)` with a value of at most `FULL`. -/
inductive SchedTrace (delay lo hi : Nat) : Sched → Sched → Prop
  | start (x : Sched) : SchedTrace delay lo hi x x
  | write {x y z : Sched} (cur : Nat) (next : UInt64) : SchedTrace delay lo hi x y → lo ≤ cur → cur < hi →
      next.toNat ≤ FULL → Wrote delay cur next y z → SchedTrace delay lo hi x z

theorem trace_timelocked {delay lo hi : Nat} {x y : Sched} {v : UInt64} (trace : SchedTrace delay lo hi x y)
    (short : hi ≤ lo + delay) (held : ∀ e, e < lo + delay → x.at e = v) :
    ∀ e, e < lo + delay → y.at e = v := by
  induction trace with
  | start => exact held
  | write cur next _ low high _ w ih =>
    exact fun e early => (wrote_window w (by omega)).trans (ih cur (by omega))

theorem trace_bounded {delay lo hi : Nat} {x y : Sched} (trace : SchedTrace delay lo hi x y)
    (a : x.active.toNat ≤ FULL) (p : x.pending.toNat ≤ FULL) (e : Nat) : (y.at e).toNat ≤ FULL := by
  have full : (10000 : UInt64).toNat = FULL := rfl
  suffices both : y.active.toNat ≤ FULL ∧ y.pending.toNat ≤ FULL from
    full ▸ inForce_le (bound := 10000) (full ▸ both.1) (full ▸ both.2)
  induction trace with
  | start => exact ⟨a, p⟩
  | write cur next _ _ _ rate w ih =>
    refine ⟨?_, w.2.1 ▸ rate⟩
    rw [w.1]
    exact full ▸ inForce_le (bound := 10000) (full ▸ ih.1) (full ▸ ih.2)

/-! ## Applying a proposal (old `Applied`, deadline, vetoed, veto window) -/

/-- What all three applies checked. -/
def ApplyChecked (c : IncentiveConfig) (cfg : AttemptAccount IncentiveConfig)
    (prop : AttemptAccount GovProposal) (slot : UInt64) : Prop :=
  let p := prop.before
  prop.old.owner = c.govProgram ∧ p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = PASSED ∧
  1 ≤ c.activationDelayEpochs.toNat ∧ p.newValue.toNat ≤ FULL ∧
  epochAt c slot + c.activationDelayEpochs.toNat < 2 ^ 64 ∧ applyDeadline c p < 2 ^ 64 ∧
  slot.toNat < applyDeadline c p ∧ 0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ slot.toNat ∧ cfg.old.lamports ≠ 0

theorem applied_rate (allowed : ApplyRate.OnlyIf) (rate : ApplyRate.Rate) (marks : ApplyRate.Marks)
    (d : ApplyRate) (ok : d.ok) :
    ApplyChecked d.cfg.before d.cfg d.prop d.c.slot ∧ Unused d.applied ∧ d.applied.after.proposalKey = d.prop.key ∧
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.key) d.pid
      d.applied.key ∧
    Wrote d.cfg.before.activationDelayEpochs.toNat (epochAt d.cfg.before d.c.slot) d.prop.before.newValue
      (rateOf d.cfg.before) (rateOf d.cfg.after) ∧
    d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key] := by
  obtain ⟨-, -, -, -, -, -, -, -, rec, passed, canon, unused, delay, len, started, dl, fits, -, small, -⟩ :=
    allowed d ok
  obtain ⟨owner, -, -, magic, realm, pass, early⟩ := passed
  obtain ⟨a, p, t, -, -, -, only⟩ := rate d ok
  exact ⟨⟨owner, magic, realm, pass, delay, small, fits, dl, early, len, started, rec.1⟩, unused,
    (marks d ok).2.2.2.2.1, canon, ⟨a, p, t⟩, only⟩

theorem applied_weight (allowed : ApplyWeight.OnlyIf) (weight : ApplyWeight.Weight) (d : ApplyWeight) (ok : d.ok) :
    ApplyChecked d.cfg.before d.cfg d.prop d.c.slot ∧ Unused d.applied ∧
    d.target.key = d.prop.before.targetKey ∧
    Wrote d.cfg.before.activationDelayEpochs.toNat (epochAt d.cfg.before d.c.slot) d.prop.before.newValue
      (weightOf d.target.before) (weightOf d.target.after) ∧
    rateOf d.cfg.after = rateOf d.cfg.before ∧ d.cfg.after.weightReserve.toNat ≤ FULL ∧
    d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key, d.target.key] ∧
    d.cfg.after.weightReserve.toNat + reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch =
      d.cfg.before.weightReserve.toNat + reserved d.target.after.activeWeight d.target.after.pendingWeight
        d.target.after.pendingActivateEpoch ∧
    d.cfg.after = { d.cfg.before with weightReserve := d.cfg.after.weightReserve } ∧
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.key) d.pid
      d.applied.key := by
  obtain ⟨-, -, -, -, -, -, -, -, rec, passed, canon, unused, delay, len, started, dl, fits, -, small, -, -, -, named,
    held, room, -⟩ := allowed d ok
  obtain ⟨owner, -, -, magic, realm, pass, early⟩ := passed
  obtain ⟨a, p, t, rest, sum, cfgSame, -, -, -, only⟩ := weight d ok
  refine ⟨⟨owner, magic, realm, pass, delay, small, fits, dl, early, len, started, rec.1⟩, unused, named,
    ⟨a, p, t⟩, by unfold rateOf; rw [cfgSame], ?_, only, sum, cfgSame, canon⟩
  have new : reserved d.target.after.activeWeight d.target.after.pendingWeight d.target.after.pendingActivateEpoch =
      reserved (inForce d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch (epochAt d.cfg.before d.c.slot)) d.prop.before.newValue
        (UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat)) := by
    have act : d.target.after.pendingActivateEpoch =
        UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat) := by
      rw [← t, UInt64.ofNat_toNat]
    rw [a, p, act]
  rw [new] at sum
  omega

theorem added_target (allowed : AddTarget.OnlyIf) (effect : AddTarget.Effect) (d : AddTarget) (ok : d.ok) :
    ApplyChecked d.cfg.before d.cfg d.prop d.c.slot ∧ Unused d.target ∧ d.rewarded.key = d.prop.before.targetKey ∧
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.rewarded.key) d.pid
      d.target.key ∧
    d.target.after.receiptProgram = d.prop.before.receiptProgram ∧ d.target.after.activeWeight = 0 ∧
    d.target.after.pendingWeight = d.prop.before.newValue ∧
    d.target.after.pendingActivateEpoch.toNat =
      epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat ∧
    d.cfg.before.targetCount.toNat < d.cfg.before.maxTargets.toNat ∧ d.cfg.before.maxTargets.toNat ≤ 1024 ∧
    d.cfg.after.targetCount.toNat = d.cfg.before.targetCount.toNat + 1 ∧
    d.cfg.after.weightReserve.toNat ≤ FULL ∧ rateOf d.cfg.after = rateOf d.cfg.before ∧
    d.OnlyChanges [d.cfg.key, d.payer.key, d.target.key] := by
  obtain ⟨-, -, -, -, -, -, -, -, rec, passed, -, named, canon, unused, small, -, room, top, total, delay, len,
    started, dl, fits⟩ := allowed d ok
  obtain ⟨owner, -, -, magic, realm, pass, early⟩ := passed
  obtain ⟨-, -, -, -, -, prog, -, zero, pend, act, -, -, count, reserve, cfgSame, -, -, only⟩ := effect d ok
  exact ⟨⟨owner, magic, realm, pass, delay, small, fits, dl, early, len, started, rec.1⟩, unused, named, canon,
    prog, zero, pend, act, room, top, count, reserve ▸ total, by unfold rateOf; rw [cfgSame], only⟩

/-- No apply takes a vetoed proposal. -/
theorem vetoed_never_applied (rate : ApplyRate.OnlyIf) (weight : ApplyWeight.OnlyIf) (add : AddTarget.OnlyIf) :
    (∀ d : ApplyRate, d.prop.before.passed = VETOED → ¬d.ok) ∧
    (∀ d : ApplyWeight, d.prop.before.passed = VETOED → ¬d.ok) ∧
    (∀ d : AddTarget, d.prop.before.passed = VETOED → ¬d.ok) := by
  have ne : VETOED ≠ PASSED := by decide
  refine ⟨fun d v ok => ?_, fun d v ok => ?_, fun d v ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := rate d ok
    exact ne (v.symm.trans passed.2.2.2.2.2.1)
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := weight d ok
    exact ne (v.symm.trans passed.2.2.2.2.2.1)
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := add d ok
    exact ne (v.symm.trans passed.2.2.2.2.2.1)

/-- Nothing is applied at or after its deadline. -/
theorem before_deadline (rate : ApplyRate.OnlyIf) (weight : ApplyWeight.OnlyIf) (add : AddTarget.OnlyIf) :
    (∀ d : ApplyRate, d.ok → d.c.slot.toNat < applyDeadline d.cfg.before d.prop.before) ∧
    (∀ d : ApplyWeight, d.ok → d.c.slot.toNat < applyDeadline d.cfg.before d.prop.before) ∧
    (∀ d : AddTarget, d.ok → d.c.slot.toNat < applyDeadline d.cfg.before d.prop.before) := by
  refine ⟨fun d ok => ?_, fun d ok => ?_, fun d ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := rate d ok
    exact passed.2.2.2.2.2.2
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := weight d ok
    exact passed.2.2.2.2.2.2
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := add d ok
    exact passed.2.2.2.2.2.2

/-- Old `no_open_epoch_rewrite`, without the grace window: every epoch up to the running one whose value is settled
(and so the running one) reads as before. -/
theorem open_epoch_kept {delay cur : Nat} {next : UInt64} {x y : Sched} (w : Wrote delay cur next x y)
    (one : 1 ≤ delay) :
    y.at cur = x.at cur ∧
    ∀ e, e ≤ cur → x.activate = 0 ∨ x.activate.toNat ≤ e ∨ cur < x.activate.toNat → y.at e = x.at e :=
  ⟨wrote_window w (by omega), fun _ past settled =>
    (wrote_window w (by omega)).trans (inForce_settled past settled).symm⟩

/-! ## The veto (old `VetoPending`) -/

theorem veto_rate (allowed : VetoRate.OnlyIf) (effect : VetoRate.Effect) (d : VetoRate) (ok : d.ok) :
    Vetoed d.cfg d.prop d.pid d.c.slot SET_RATE ∧
    epochAt d.cfg.before d.c.slot < d.cfg.before.pendingMintActivateEpoch.toNat ∧
    d.cfg.before.pendingMintPropId = d.prop.before.proposalId ∧
    d.cfg.after = { d.cfg.before with pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } ∧
    (∀ e, (rateOf d.cfg.after).at e = d.cfg.before.activeMintBps) ∧ d.OnlyChanges [d.cfg.key] := by
  obtain ⟨-, -, -, vetoed, pending, id⟩ := allowed d ok
  obtain ⟨cfg, -, only⟩ := effect d ok
  refine ⟨vetoed, pending, id, cfg, fun e => ?_, only⟩
  unfold rateOf Sched.at inForce
  rw [cfg]
  simp

theorem veto_weight (allowed : VetoWeight.OnlyIf) (effect : VetoWeight.Effect) (d : VetoWeight) (ok : d.ok) :
    Vetoed d.cfg d.prop d.pid d.c.slot SET_WEIGHT ∧ StillPending d.cfg d.prop d.target d.pid d.c.slot ∧
    d.target.key = d.prop.before.targetKey ∧
    (∀ e, (weightOf d.target.after).at e = d.target.before.activeWeight) ∧
    rateOf d.cfg.after = rateOf d.cfg.before ∧ d.cfg.after.targetCount = d.cfg.before.targetCount ∧
    d.OnlyChanges [d.cfg.key, d.target.key] ∧
    d.cfg.after.weightReserve.toNat + reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch =
      d.cfg.before.weightReserve.toNat + d.target.before.activeWeight.toNat ∧
    d.cfg.after = { d.cfg.before with weightReserve := d.cfg.after.weightReserve } := by
  obtain ⟨-, -, -, vetoed, pending, named⟩ := allowed d ok
  obtain ⟨target, sum, cfg, -, -, only⟩ := effect d ok
  refine ⟨vetoed, pending, named, fun e => ?_, by unfold rateOf; rw [cfg], by rw [cfg], only, sum, cfg⟩
  unfold weightOf Sched.at inForce
  rw [target]
  simp

theorem veto_add (allowed : VetoAdd.OnlyIf) (effect : VetoAdd.Effect) (d : VetoAdd) (ok : d.ok) :
    Vetoed d.cfg d.prop d.pid d.c.slot ADD_TARGET ∧ StillPending d.cfg d.prop d.target d.pid d.c.slot ∧
    d.target.before.targetKey = d.prop.before.targetKey ∧ d.target.before.activeWeight = 0 ∧ d.target.Closed ∧
    d.cfg.after.targetCount.toNat + 1 = d.cfg.before.targetCount.toNat ∧
    rateOf d.cfg.after = rateOf d.cfg.before ∧ d.OnlyChanges [d.cfg.key, d.target.key, d.payer.key] ∧
    d.cfg.after.weightReserve.toNat + reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch = d.cfg.before.weightReserve.toNat ∧
    d.cfg.after = { d.cfg.before with targetCount := d.cfg.after.targetCount,
                                      weightReserve := d.cfg.after.weightReserve } := by
  obtain ⟨-, -, -, vetoed, pending, named, zero, -⟩ := allowed d ok
  obtain ⟨closed, -, -, count, sum, cfg, -, only⟩ := effect d ok
  exact ⟨vetoed, pending, named, zero, closed, count, by unfold rateOf; rw [cfg], only, sum, cfg⟩

/-! ## Submit (old `Submitted`) -/

theorem submitted (allowed : Submit.OnlyIf) (scores : Submit.Scores) (stays : RecordsAtTheirAddress)
    (dep : Deployment) (d : Submit) (reached : Reached entry dep d.c) (mine : d.pid = dep.progId) (ok : d.ok) :
    d.owner.signed ∧ d.owner.key = d.paper.owner ∧ d.receipt.old.owner = d.target.before.receiptProgram ∧
    d.paper.target = d.target.before.targetKey ∧ d.target.before.cfg = d.cfg.key ∧
    d.receipt.old.data.size = (if d.target.before.targetKind = 0 then 152 else 128) ∧
    byteArrayReadU32 d.receipt.old.data 0 = (if d.target.before.targetKind = 0 then 0x524C5650 else 0x52534E49) ∧
    d.receipt.old.lamports ≠ 0 ∧
    d.pool.before.cfg = d.cfg.key ∧ d.pool.before.target = d.target.key ∧ 0 < d.pool.before.epochMintCap.toNat ∧
    d.c.slot.toNat < claimOpen d.cfg.before d.pool.before.epoch.toNat ∧
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.before.cfg ++
      pubkeyToBytes d.target.before.targetKey) d.pid d.target.key ∧
    AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.receipt.key) d.pid
      d.chk.key ∧
    d.chk.before.lastEpoch ≤ d.pool.before.epoch ∧
    (d.chk.before.lastEpoch = d.pool.before.epoch → d.chk.before.hasClaimed = 0) ∧
    (d.chk.before.lastEpoch < d.pool.before.epoch → d.chk.before.hasClaimed = 0 → d.chk.before.epochScore ≠ 0 →
      byteArrayRead d.ix 1 = 1) ∧
    d.pool.after.totalScore.toNat = d.pool.before.totalScore.toNat + d.added ∧
    d.chk.after.lastCountedSlot.toNat = (if 0 < d.added then d.to else d.seen) ∧
    d.seen ≤ d.chk.after.lastCountedSlot.toNat ∧ d.chk.after.lastEpoch = d.pool.before.epoch ∧
    d.OnlyChanges [d.pool.key, d.chk.key] := by
  obtain ⟨-, -, -, -, -, signed, matching, ready, -, cap, -, early, -⟩ := allowed d ok
  obtain ⟨fits, -, poolCfg, poolTarget⟩ := matching
  obtain ⟨-, targetRec, targetCfg, -, recOwner, live, size, mark, named, signer⟩ := fits
  obtain ⟨chkRec, chkCfg, -, chkReceipt, le, same, moved⟩ := ready
  obtain ⟨total, -, -, -, -, -, -, -, last, -, -, counted, -, only⟩ := scores d ok
  have canonTarget := (stays dep d.c reached d.target.key).1 (mine ▸ targetRec)
  have canonChk := (stays dep d.c reached d.chk.key).2.1 (mine ▸ chkRec)
  have chkCfg' : (ReceiptCheckpoint.readBytes (d.c.acctOrEmpty d.chk.key).data).cfg = d.cfg.key := chkCfg
  have chkReceipt' : (ReceiptCheckpoint.readBytes (d.c.acctOrEmpty d.chk.key).data).receiptKey = d.receipt.key :=
    chkReceipt
  have seen : d.seen ≤ d.chk.after.lastCountedSlot.toNat := by
    rw [counted]
    split
    · rename_i pos
      have gap : 0 < d.to - d.from := by
        refine Nat.pos_of_ne_zero fun z => ?_
        unfold Submit.added at pos
        rw [z, Nat.mul_zero, Nat.zero_div] at pos
        exact Nat.lt_irrefl 0 pos
      have : d.seen ≤ d.from := Nat.le_max_right ..
      omega
    · exact Nat.le_refl _
  refine ⟨signed, signer, recOwner, named, targetCfg, size, mark, live, poolCfg, poolTarget, cap, early, mine ▸ canonTarget, ?_, le,
    fun e => (same e).1, fun a b c => (moved a b c).2, total, counted, seen, last, only⟩
  rw [mine, ← chkCfg', ← chkReceipt']
  exact canonChk

/-- A resubmission at the same slot finds nothing left to count. -/
theorem resubmit_counts_nothing (scores : Submit.Scores) (d : Submit) (ok : d.ok)
    (pos : 0 < d.added) (start epochStartSlot : Nat) :
    min d.c.slot.toNat (epochStart d.cfg.before (d.pool.before.epoch.toNat + 1)) -
      max (max start epochStartSlot) d.chk.after.lastCountedSlot.toNat = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, counted, -, -⟩ := scores d ok
  rw [counted, if_pos pos]
  unfold Submit.to
  omega

/-! ## OpenPool (old `PoolOpened`) -/

theorem pool_opened (allowed : OpenPool.OnlyIf) (effect : OpenPool.Effect) (d : OpenPool) (ok : d.ok) :
    d.rate ≤ FULL ∧ d.epoch = epochAt d.cfg.before d.c.slot ∧
    AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes d.target.key ++ u64ToLeBytes (byteArrayReadU64 d.ix 1))
      d.pid d.pool.key ∧
    d.pool.after.totalMinted = 0 ∧
    d.pool.after.epochMintCap.toNat = scheduled d.cfg.before d.epoch * d.rate / FULL * d.weight / FULL ∧
    d.pool.after.epochMintCap.toNat ≤ scheduled d.cfg.before d.epoch ∧
    scheduled d.cfg.before d.epoch ≤ d.cfg.before.terminalEpochMint.toNat ∧ d.pool.after.target = d.target.key ∧
    d.OnlyChanges [d.pool.key, d.payer.key] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, canon, -, -, -, current, -, rate, -, weight⟩ := allowed d ok
  obtain ⟨-, -, -, -, target, -, cap, -, minted, -, only⟩ := effect d ok
  refine ⟨rate, current, canon, minted, cap, ?_, Nat.min_le_left .., target, only⟩
  rw [cap]
  unfold OpenPool.cap
  have step : ∀ a b : Nat, b ≤ FULL → a * b / FULL ≤ a := fun a b le =>
    Nat.div_le_of_le_mul (Nat.mul_comm a FULL ▸ Nat.mul_le_mul_left a le)
  exact Nat.le_trans (step _ _ weight) (step _ _ rate)

/-! ## Claim (old `Claimed`), the two windows -/

theorem claimed (allowed : Claim.OnlyIf) (effect : Claim.Effect) (d : Claim) (ok : d.ok) :
    d.owner.signed ∧ d.chk.before.owner = d.owner.key ∧ d.chk.before.cfg = d.cfg.key ∧
    d.pool.before.cfg = d.cfg.key ∧ d.chk.before.lastEpoch = d.pool.before.epoch ∧
    d.pool.before.target = d.chk.before.target ∧ d.chk.before.hasClaimed = 0 ∧
    claimOpen d.cfg.before d.pool.before.epoch.toNat ≤ d.c.slot.toNat ∧
    d.payout = d.chk.before.epochScore.toNat * d.pool.before.epochMintCap.toNat / d.pool.before.totalScore.toNat ∧
    d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat ∧
    d.payout ≤ d.pool.before.epochMintCap.toNat ∧
    d.pool.before.epochMintCap.toNat ≤ d.cfg.before.terminalEpochMint.toNat ∧
    d.chk.after.hasClaimed = 1 ∧ d.pool.after.totalMinted.toNat = d.pool.before.totalMinted.toNat + d.payout := by
  obtain ⟨-, -, -, signed, -, -, -, -, -, pcfg, kcfg, target, owner, -, -, open_, last, unclaimed, -, -, -, cap,
    room, -⟩ := allowed d ok
  obtain ⟨chk, -, minted, -⟩ := effect d ok
  exact ⟨signed, owner, kcfg, pcfg, last, target, unclaimed, open_, rfl, room,
    Nat.le_trans (Nat.le_add_left ..) room, UInt64.le_iff_toNat_le.mp cap, by rw [chk], minted⟩

theorem windows_disjoint (submit : Submit.OnlyIf) (claim : Claim.OnlyIf) (d : Submit) (e : Claim) (s : d.ok)
    (c : e.ok) :
    d.c.slot.toNat < claimOpen d.cfg.before d.pool.before.epoch.toNat ∧
    claimOpen e.cfg.before e.pool.before.epoch.toNat ≤ e.c.slot.toNat ∧
    (e.cfg.before.genesisSlot = d.cfg.before.genesisSlot → e.cfg.before.epochLenSlots = d.cfg.before.epochLenSlots →
      e.pool.before.epoch = d.pool.before.epoch → d.c.slot.toNat < e.c.slot.toNat) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, early, -⟩ := submit d s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, late, -⟩ := claim e c
  refine ⟨early, late, fun g l n => ?_⟩
  unfold claimOpen epochStart at early late
  rw [g, l, n] at late
  omega

/-! ## Closing (old close theorems) -/

theorem checkpoint_closed (allowed : CloseCheckpoint.OnlyIf) (effect : CloseCheckpoint.Effect) (d : CloseCheckpoint)
    (ok : d.ok) :
    d.owner.signed ∧ d.chk.before.cfg = d.cfg.key ∧ d.chk.before.owner = d.owner.key ∧
    claimOpen d.cfg.before d.chk.before.lastEpoch.toNat ≤ d.c.slot.toNat ∧
    (d.chk.before.hasClaimed = 1 ∨ d.chk.before.epochScore = 0 ∨ byteArrayRead d.ix 1 = 1) ∧ d.chk.Closed ∧
    d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.chk.old.lamports.toNat ∧
    d.OnlyChanges [d.chk.key, d.owner.key] := by
  obtain ⟨-, -, -, signed, -, -, -, -, cfg, owner, -, open_, claimedOrGone, -⟩ := allowed d ok
  obtain ⟨closed, lamports, -, only⟩ := effect d ok
  exact ⟨signed, cfg, owner, open_, claimedOrGone, closed, lamports, only⟩

theorem closed_checkpoint_no_resubmit (close : CloseCheckpoint.OnlyIf) (submit : Submit.OnlyIf)
    (d : CloseCheckpoint) (e : Submit) (c : d.ok) (s : e.ok) (later : d.c.slot.toNat ≤ e.c.slot.toNat)
    (g : d.cfg.before.genesisSlot = e.cfg.before.genesisSlot)
    (l : d.cfg.before.epochLenSlots = e.cfg.before.epochLenSlots)
    (n : d.chk.before.lastEpoch = e.pool.before.epoch) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, open_, -⟩ := close d c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, early, -⟩ := submit e s
  unfold claimOpen epochStart at open_ early
  rw [g, l, n] at open_
  omega

/-- A mark closes only past the time its apply wrote, which is the deadline of the proposal (`Marks`). -/
theorem mark_closed (allowed : CloseApplied.OnlyIf) (effect : CloseApplied.Effect) (d : CloseApplied) (ok : d.ok) :
    d.applied.before.closeSlot.toNat ≤ d.c.slot.toNat ∧ d.applied.Closed ∧
    d.OnlyChanges [d.applied.key, d.payer.key] := by
  obtain ⟨-, -, -, -, -, -, past, -⟩ := allowed d ok
  obtain ⟨closed, -, -, only⟩ := effect d ok
  exact ⟨past, closed, only⟩

/-! ## Init (old `Born`, `MintBound`) -/

theorem born_and_mint (allowed : Init.OnlyIf) (effect : Init.Effect) (d : Init) (ok : d.ok) :
    let c := d.cfg.after
    c.targetCount = 0 ∧ 1 ≤ c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
    c.activeMintBps = 10000 ∧ 2 ≤ c.epochLenSlots.toNat ∧ c.pendingMintActivateEpoch = 0 ∧ c.pendingMintBps = 0 ∧
    c.weightReserve = 0 ∧ c.mint = d.mint.key ∧ d.MintReady ∧
    AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key := by
  obtain ⟨-, -, -, -, -, -, mint, canon, -, -, len, delay, one, top⟩ := allowed d ok
  obtain ⟨-, -, -, -, -, m, -, -, -, -, -, l, del, mx, -, bps, pb, pa, count, -, reserve, -⟩ := effect d ok
  exact ⟨count, mx ▸ one, mx ▸ top, del ▸ delay, bps, l ▸ len, pa, pb, reserve, m, mint, canon⟩

/-! ## Calls (old `only_cpi_is_capped_mint`) -/

theorem only_capped_mint (calls : OnlyClaimCallsToken) :
    (∀ d : Claim, d.ok → ∃ mint, d.calls = [mint] ∧
      mint.Is splTokenProgId [(d.mint.key, true, false), (d.dest.key, true, false), (d.auth.key, false, true)]
        (7 :: u64ToLeBytes (UInt64.ofNat d.payout)) ∧
      d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat) ∧
    (∀ d : Submit, d.ok → d.calls = []) ∧ (∀ d : Init, d.ok → d.calls = []) ∧
    (∀ d : OpenPool, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
    (∀ d : ApplyRate, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
    (∀ d : ApplyWeight, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
    (∀ d : AddTarget, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) := by
  obtain ⟨claim, pool, rate, -, add, weight, -, init, submit, -⟩ := calls
  exact ⟨claim, submit, init, pool, rate, weight, add⟩

/-! ## Issuance (old registry and claim-trace theorems) -/

/-- The weights in force of any targets of a distributor add up to at most the whole, at every epoch. -/
theorem weights_within (whole : WeightsWithinWhole) (dep : Deployment) (c : Chain) (cfg : Pubkey)
    (targets : List Pubkey) (reached : Reached entry dep c) (nodup : targets.Nodup)
    (rec : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (all : ∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
      (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) (e : Nat) :
    (targets.map fun k =>
      let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
      (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch e).toNat).sum ≤ FULL := by
  obtain ⟨le, top⟩ := whole dep c cfg targets reached nodup rec all
  refine Nat.le_trans ?_ (Nat.le_trans le top)
  clear le all nodup
  induction targets with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    generalize IncentiveTarget.readBytes (c.acctOrEmpty k).data = t
    unfold inForce reserved
    split <;> split
    · exact Nat.le_refl _
    · rename_i h n
      have : ¬t.activeWeight.toNat < t.pendingWeight.toNat := fun lt => n ⟨h.1, UInt64.lt_iff_toNat_lt.mpr lt⟩
      omega
    · rename_i h
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h.2)
    · exact Nat.le_refl _

theorem path_append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (second : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

theorem inRow_after {dep : Deployment} {a b c' : Chain} {es : List TxEntry} (path : HistoryPath (EntryStep dep) a es b)
    {ds : List Claim} (row : InRow dep b ds c') : InRow dep a ds c' := by
  cases ds with
  | nil => obtain ⟨more, rest⟩ := row; exact ⟨_, path_append path rest⟩
  | cons d ds => obtain ⟨⟨more, to⟩, step, rest⟩ := row; exact ⟨⟨_, path_append path to⟩, step, rest⟩

theorem inRow_filter {dep : Deployment} (keep : Claim → Bool) {c' : Chain} (ds : List Claim) (c : Chain)
    (row : InRow dep c ds c') : InRow dep c (ds.filter keep) c' := by
  induction ds generalizing c with
  | nil => exact row
  | cons d ds ih =>
    obtain ⟨⟨more, to⟩, step, rest⟩ := row
    by_cases k : keep d = true
    · rw [List.filter_cons_of_pos (p := keep) k]
      exact ⟨⟨more, to⟩, step, ih _ rest⟩
    · rw [List.filter_cons_of_neg (p := keep) k]
      exact inRow_after to (inRow_after (.entry step.2 (.nil _)) (ih _ rest))

theorem sum_split (ds : List Claim) (n : Nat) (all : ∀ d ∈ ds, d.pool.before.epoch.toNat < n + 1) :
    (ds.map Claim.payout).sum = ((ds.filter fun d => d.pool.before.epoch.toNat < n).map Claim.payout).sum +
      ((ds.filter fun d => d.pool.before.epoch.toNat = n).map Claim.payout).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have head := all d (List.mem_cons_self ..)
    have tail := ih fun x m => all x (List.mem_cons_of_mem _ m)
    by_cases lt : d.pool.before.epoch.toNat < n
    · have ne : ¬d.pool.before.epoch.toNat = n := by omega
      simp [lt, ne, tail]; omega
    · have eq : d.pool.before.epoch.toNat = n := by omega
      simp [eq, tail]; omega

def total (c : IncentiveConfig) : Nat → Nat
  | 0 => 0
  | n + 1 => total c n + scheduled c n

theorem total_le (c : IncentiveConfig) (n : Nat) : total c n ≤ n * c.terminalEpochMint.toNat := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.min_le_left ..)

/-- Old `cumulative_issuance_bounded`: all claims of a distributor in epochs below `n` together mint at most the
summed schedule. -/
theorem cumulative (per : ClaimsWithinSchedule) (dep : Deployment) (c₀ c' : Chain) (cfg : Pubkey)
    (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) (n : Nat) (ds : List Claim) (row : InRow dep c₀ ds c')
    (all : ∀ d ∈ ds, d.ok ∧ d.cfg.key = cfg ∧ d.pool.before.epoch.toNat < n) :
    (ds.map Claim.payout).sum ≤ total (configAt c' cfg) n ∧
    total (configAt c' cfg) n ≤ n * (configAt c' cfg).terminalEpochMint.toNat := by
  refine ⟨?_, total_le ..⟩
  induction n generalizing ds with
  | zero =>
    have : ds = [] := by
      cases ds with
      | nil => rfl
      | cons d _ => exact absurd (all d (List.mem_cons_self ..)).2.2 (Nat.not_lt_zero _)
    subst this; exact Nat.le_refl _
  | succ n ih =>
    rw [sum_split ds n fun d m => (all d m).2.2]
    refine Nat.add_le_add (ih _ (inRow_filter _ _ _ row) fun d m => ?_) ?_
    · have := List.mem_filter.mp m
      exact ⟨(all d this.1).1, (all d this.1).2.1, of_decide_eq_true this.2⟩
    · by_cases empty : (ds.filter fun d => d.pool.before.epoch.toNat = n) = []
      · rw [empty]; exact Nat.zero_le _
      obtain ⟨d, m⟩ := List.exists_mem_of_ne_nil _ empty
      have hd := List.mem_filter.mp m
      have eq : d.pool.before.epoch.toNat = n := of_decide_eq_true hd.2
      have := per dep c₀ c' _ cfg d.pool.before.epoch same notSystem fresh (inRow_filter _ _ _ row)
        (fun x mx => by
          have hx := List.mem_filter.mp mx
          have ex : x.pool.before.epoch.toNat = n := of_decide_eq_true hx.2
          exact ⟨(all x hx.1).1, (all x hx.1).2.1, UInt64.toNat_inj.mp (ex.trans eq.symm)⟩)
      exact eq ▸ this


/-! ## The target's address in an add-veto -/

theorem veto_add_address (allowed : VetoAdd.OnlyIf) (stays : RecordsAtTheirAddress) (dep : Deployment)
    (d : VetoAdd) (reached : Reached entry dep d.c) (mine : d.pid = dep.progId) (ok : d.ok) :
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.before.targetKey)
      d.pid d.target.key := by
  obtain ⟨-, -, -, -, pending, named, -⟩ := allowed d ok
  obtain ⟨-, rec, cfg, -⟩ := pending
  have canon := (stays dep d.c reached d.target.key).1 (mine ▸ rec)
  have cfg' : (IncentiveTarget.readBytes (d.c.acctOrEmpty d.target.key).data).cfg = d.cfg.key := cfg
  have named' : (IncentiveTarget.readBytes (d.c.acctOrEmpty d.target.key).data).targetKey =
      d.prop.before.targetKey := named
  rw [mine, ← cfg', ← named']
  exact canon

/-! ## A proposal is applied once (old `Applied` marker, `later_slots_cannot_reapply`) -/

/-- `d₀` made the mark, `d` closed it, and `e` would apply the same proposal later: its deadline has passed. The
premises on the proposal and the two config fields are those of the old theorem. -/
theorem closed_no_reapply_rate (marks : ApplyRate.Marks) (close : CloseApplied.OnlyIf) (apply : ApplyRate.OnlyIf)
    (d₀ : ApplyRate) (d : CloseApplied) (e : ApplyRate) (ok₀ : d₀.ok) (ok : d.ok) (ok' : e.ok)
    (mark : d.applied.before.closeSlot = d₀.applied.after.closeSlot) (later : d.c.slot.toNat ≤ e.c.slot.toNat)
    (ends : d₀.prop.before.votingEndSlot = e.prop.before.votingEndSlot)
    (delay : d₀.cfg.before.activationDelayEpochs = e.cfg.before.activationDelayEpochs)
    (len : d₀.cfg.before.epochLenSlots = e.cfg.before.epochLenSlots) : False := by
  obtain ⟨-, -, -, -, -, -, wrote, -⟩ := marks d₀ ok₀
  obtain ⟨-, -, -, -, -, -, past, -⟩ := close d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := apply e ok'
  have early := passed.2.2.2.2.2.2
  unfold applyDeadline at wrote early
  rw [mark] at past
  rw [wrote, ends, delay, len] at past
  omega

theorem closed_no_reapply_weight (marks : ApplyWeight.Marks) (close : CloseApplied.OnlyIf)
    (apply : ApplyWeight.OnlyIf) (d₀ : ApplyWeight) (d : CloseApplied) (e : ApplyWeight) (ok₀ : d₀.ok) (ok : d.ok)
    (ok' : e.ok) (mark : d.applied.before.closeSlot = d₀.applied.after.closeSlot)
    (later : d.c.slot.toNat ≤ e.c.slot.toNat) (ends : d₀.prop.before.votingEndSlot = e.prop.before.votingEndSlot)
    (delay : d₀.cfg.before.activationDelayEpochs = e.cfg.before.activationDelayEpochs)
    (len : d₀.cfg.before.epochLenSlots = e.cfg.before.epochLenSlots) : False := by
  obtain ⟨-, -, -, -, -, -, wrote, -⟩ := marks d₀ ok₀
  obtain ⟨-, -, -, -, -, -, past, -⟩ := close d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := apply e ok'
  have early := passed.2.2.2.2.2.2
  unfold applyDeadline at wrote early
  rw [mark] at past
  rw [wrote, ends, delay, len] at past
  omega

/-- Over histories, closed or not: a rate or weight proposal is applied once. -/
example (h : NoApplyTwice) := h
/-- A new target has no mark record: a second add of it needs a `VetoAdd` of the first in between. The page now says it
for good, with a premise about the governance program (`OneTargetPerProposal`). This form assumes nothing and is a
theorem on main (`oneTargetUnlessVetoAdd`). -/
theorem added_once (dep : Deployment) (d₁ d₂ : AddTarget) (between : List TxEntry)
    (reached : Reached entry dep d₁.c) (s₁ : Stepped dep d₁) (s₂ : Stepped dep d₂)
    (path : HistoryPath (EntryStep dep) d₁.committed between d₂.c) (cfg : d₁.cfg.key = d₂.cfg.key)
    (prop : d₁.prop.key = d₂.prop.key) (named : d₂.prop.before.targetKey = d₁.prop.before.targetKey)
    (none : ∀ e ∈ between, ¬VetoesTarget d₁.target.key e) : False := by
  obtain ⟨e, m, veto⟩ := oneTargetUnlessVetoAdd dep d₁ d₂ between reached s₁ s₂ path cfg prop named
  exact none e m veto

/-! ## A sequence of applied proposals (old `govTrace_safe`) -/

/-- What an apply may change of a config. -/
def Frozen (a b : IncentiveConfig) : Prop :=
  b = { a with activeMintBps := b.activeMintBps, pendingMintBps := b.pendingMintBps,
               pendingMintActivateEpoch := b.pendingMintActivateEpoch, pendingMintPropId := b.pendingMintPropId,
               targetCount := b.targetCount, weightReserve := b.weightReserve }

theorem Frozen.trans {a b c : IncentiveConfig} (x : Frozen a b) (y : Frozen b c) : Frozen a c := by
  unfold Frozen at *
  rw [y, x]

theorem Frozen.delay {a b : IncentiveConfig} (x : Frozen a b) :
    b.activationDelayEpochs = a.activationDelayEpochs ∧ b.maxTargets = a.maxTargets := by
  unfold Frozen at x
  exact ⟨by rw [x], by rw [x]⟩

/-- Ok applies, each starting from the config the one before left, at epochs in `[lo, hi)`. -/
inductive GovTrace (lo hi : Nat) : IncentiveConfig → IncentiveConfig → Prop
  | start (c : IncentiveConfig) : GovTrace lo hi c c
  | rate {c : IncentiveConfig} (d : ApplyRate) : GovTrace lo hi c d.cfg.before → d.ok →
      lo ≤ epochAt d.cfg.before d.c.slot → epochAt d.cfg.before d.c.slot < hi → GovTrace lo hi c d.cfg.after
  | weight {c : IncentiveConfig} (d : ApplyWeight) : GovTrace lo hi c d.cfg.before → d.ok →
      GovTrace lo hi c d.cfg.after
  | add {c : IncentiveConfig} (d : AddTarget) : GovTrace lo hi c d.cfg.before → d.ok → GovTrace lo hi c d.cfg.after

theorem gov_trace (rateOk : ApplyRate.OnlyIf) (rate : ApplyRate.Rate) (rateMarks : ApplyRate.Marks)
    (weightOk : ApplyWeight.OnlyIf) (weight : ApplyWeight.Weight) (addOk : AddTarget.OnlyIf)
    (add : AddTarget.Effect) {lo hi : Nat} {c c' : IncentiveConfig} (trace : GovTrace lo hi c c') :
    Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    SchedTrace c.activationDelayEpochs.toNat lo hi (rateOf c) (rateOf c') := by
  induction trace with
  | start => exact ⟨rfl, id, .start _⟩
  | rate d _ ok low high ih =>
    obtain ⟨f, count, sched⟩ := ih
    obtain ⟨checked, -, -, -, wrote, -⟩ := applied_rate rateOk rate rateMarks d ok
    obtain ⟨-, -, -, cfg, -⟩ := rate d ok
    have step : Frozen d.cfg.before d.cfg.after := by
      unfold Frozen
      generalize d.cfg.after = a at cfg ⊢
      generalize d.cfg.before = b at cfg ⊢
      cases a
      cases b
      simp only [IncentiveConfig.mk.injEq] at cfg ⊢
      simp_all
    have kept : d.cfg.after.targetCount = d.cfg.before.targetCount := by rw [cfg]
    refine ⟨f.trans step, fun le => ?_, .write _ _ sched low high checked.2.2.2.2.2.1 (f.delay.1 ▸ wrote)⟩
    rw [kept, step.delay.2]
    exact count le
  | weight d _ ok ih =>
    obtain ⟨f, count, sched⟩ := ih
    obtain ⟨-, -, -, -, same, -, -, -, cfg, -⟩ := applied_weight weightOk weight d ok
    have step : Frozen d.cfg.before d.cfg.after := by
      unfold Frozen
      generalize d.cfg.after = a at cfg ⊢
      generalize d.cfg.before = b at cfg ⊢
      cases a
      cases b
      simp only [IncentiveConfig.mk.injEq] at cfg ⊢
      simp_all
    have kept : d.cfg.after.targetCount = d.cfg.before.targetCount := by rw [cfg]
    refine ⟨f.trans step, fun le => ?_, same ▸ sched⟩
    rw [kept, step.delay.2]
    exact count le
  | add d _ ok ih =>
    obtain ⟨f, -, sched⟩ := ih
    obtain ⟨-, -, -, -, -, -, -, -, room, -, count, -, same, -⟩ := added_target addOk add d ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, cfg, -⟩ := add d ok
    have step : Frozen d.cfg.before d.cfg.after := by
      unfold Frozen
      generalize d.cfg.after = a at cfg ⊢
      generalize d.cfg.before = b at cfg ⊢
      cases a
      cases b
      simp only [IncentiveConfig.mk.injEq] at cfg ⊢
      simp_all
    refine ⟨f.trans step, fun _ => ?_, same ▸ sched⟩
    rw [step.delay.2, count]
    omega

/-- A sequence of weight applies to one target, at epochs in `[lo, hi)`, on a config with delay `delay`. -/
inductive WeightRun (delay lo hi : Nat) : IncentiveTarget → IncentiveTarget → Prop
  | start (t : IncentiveTarget) : WeightRun delay lo hi t t
  | apply {t : IncentiveTarget} (d : ApplyWeight) : WeightRun delay lo hi t d.target.before → d.ok →
      d.cfg.before.activationDelayEpochs.toNat = delay → lo ≤ epochAt d.cfg.before d.c.slot →
      epochAt d.cfg.before d.c.slot < hi → WeightRun delay lo hi t d.target.after

theorem weight_trace (weightOk : ApplyWeight.OnlyIf) (weight : ApplyWeight.Weight) {delay lo hi : Nat}
    {t t' : IncentiveTarget} (run : WeightRun delay lo hi t t') :
    SchedTrace delay lo hi (weightOf t) (weightOf t') := by
  induction run with
  | start => exact .start _
  | apply d _ ok same low high ih =>
    obtain ⟨checked, -, -, wrote, -⟩ := applied_weight weightOk weight d ok
    exact .write _ _ ih low high checked.2.2.2.2.2.1 (same ▸ wrote)

/-! ## The caps of an epoch -/

theorem slices_within (budget : Nat) (weights : List Nat) (whole : weights.sum ≤ FULL) :
    (weights.map fun w => budget * w / FULL).sum ≤ budget := by
  have full : (FULL : Nat) = 10000 := rfl
  have times : ∀ ws : List Nat, (ws.map fun w => budget * w / FULL).sum * 10000 ≤ budget * ws.sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add, full] at ih ⊢
      exact Nat.add_le_add (Nat.div_mul_le_self ..) ih
  have := Nat.le_trans (times weights) (Nat.mul_le_mul_left budget (full ▸ whole))
  exact Nat.le_of_mul_le_mul_right this (by decide)

/-- Over whole histories, for the pools that exist. -/
example (h : EpochWithinSchedule) := h
example (h : RunningEpochAtItsRate) := h

/-! ## The half epoch of grace, the receipt layouts -/

theorem grace (len : Nat) (two : 2 ≤ len) : 1 ≤ len / 2 ∧ len / 2 < len := by omega

open Percolator in
/-- A submission reads the receipt of a vault (kind 0) or of an insurance or buffer pool at the offsets of
`VaultReceipt` and of the live `InsReceipt` layout, and neither magic is zero or the closed-receipt tombstone. -/
theorem incentives_receipt_layout_parity (data : ByteArray) :
    receiptOf 0 data =
      { target := byteArrayReadPubkey data VaultReceipt.vaultOff.toNat
        owner := byteArrayReadPubkey data VaultReceipt.ownerOff.toNat
        shares := (byteArrayReadU64 data VaultReceipt.sharesOff.toNat).toNat
        queued := (byteArrayReadU64 data VaultReceipt.pendingWithdrawSharesOff.toNat).toNat
        start := (byteArrayReadU64 data VaultReceipt.startSlotOff.toNat).toNat } ∧
    receiptOf 1 data =
      { target := byteArrayReadPubkey data InsuranceModule.Rec.Receipt.poolOff.toNat
        owner := byteArrayReadPubkey data InsuranceModule.Rec.Receipt.ownerOff.toNat
        shares := (byteArrayReadU64 data InsuranceModule.Rec.Receipt.sharesOff.toNat).toNat
        queued := (byteArrayReadU64 data InsuranceModule.Rec.Receipt.pendingWithdrawSharesOff.toNat).toNat
        start := (byteArrayReadU64 data InsuranceModule.Rec.Receipt.startSlotOff.toNat).toNat } ∧
    VaultReceipt.size = 152 ∧ VaultReceipt.marker = 0x524C5650 ∧
    InsuranceModule.Rec.Receipt.size = 128 ∧ InsuranceModule.Rec.Receipt.marker = 0x52534E49 ∧
    VaultReceipt.marker ≠ 0 ∧ VaultReceipt.marker ≠ MAGIC_CLOSED ∧
    InsuranceModule.Rec.Receipt.marker ≠ 0 ∧ InsuranceModule.Rec.Receipt.marker ≠ MAGIC_CLOSED := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-! ## The claim goes through (old `PromiseIncentiveClaim.claim_epoch`) -/

theorem claim_epoch (works : Claim.Works) (tokens : Claim.Tokens) (d : Claim)
    (distinct : d.Distinct) (metas : d.metas.length = 8) (size : d.ix.size = 1) (signed : d.owner.signed)
    (poolW : d.pool.writable) (chkW : d.chk.writable) (mintW : d.mint.writable) (destW : d.dest.writable)
    (cfgR : IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG)
    (poolR : IsRecord d.pool.old d.pid EpochPool.size POOL)
    (chkR : IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT)
    (token : d.token.key = splTokenProgId) (pcfg : d.pool.before.cfg = d.cfg.key)
    (target : d.pool.before.target = d.chk.before.target) (kcfg : d.chk.before.cfg = d.cfg.key)
    (owner : d.chk.before.owner = d.owner.key) (mint : d.mint.key = d.cfg.before.mint)
    (auth : AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key)
    (fits : claimOpen d.cfg.before d.pool.before.epoch.toNat < 2 ^ 64)
    (due : claimOpen d.cfg.before d.pool.before.epoch.toNat ≤ d.c.slot.toNat)
    (last : d.chk.before.lastEpoch = d.pool.before.epoch) (fresh : d.chk.before.hasClaimed = 0)
    (score : 0 < d.chk.before.epochScore.toNat)
    (below : d.chk.before.epochScore.toNat ≤ d.pool.before.totalScore.toNat)
    (cap : 0 < d.pool.before.epochMintCap.toNat)
    (terminal : d.pool.before.epochMintCap ≤ d.cfg.before.terminalEpochMint)
    (budget : d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat)
    (mintX : d.mint.old.executable = false) (destX : d.dest.old.executable = false) (ready : d.TokensReady)
    (mintL : d.mint.old.lamports ≠ 0) (destL : d.dest.old.lamports ≠ 0) :
    d.ok ∧ Minted d.c d.after d.mint.key d.dest.key d.auth.key (UInt64.ofNat d.payout) := by
  have ok : d.ok := works d mintX destX
    ⟨distinct, metas, size, signed, poolW, chkW, cfgR, poolR, chkR, pcfg, kcfg, target, owner, auth, fits, due, last,
      fresh, score, Nat.lt_of_lt_of_le score below, cap, terminal, budget, token, mintW, destW, mint⟩ ready
  exact ⟨ok, tokens d mintL destL ok⟩

/-! ## The old registry: the invariant, genesis and each step -/

theorem weight_le_reservation (active pending activate : UInt64) (e : Nat) :
    (inForce active pending activate e).toNat ≤ reserved active pending activate := by
  unfold inForce reserved
  split <;> split
  · exact Nat.le_refl _
  · rename_i h n
    have : ¬active.toNat < pending.toNat := fun lt => n ⟨h.1, UInt64.lt_iff_toNat_lt.mpr lt⟩
    omega
  · rename_i h
    exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h.2)
  · exact Nat.le_refl _

theorem weights_le_reserved (targets : List IncentiveTarget) (e : Nat) :
    (targets.map fun t => (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch e).toNat).sum ≤
    (targets.map fun t => reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum := by
  induction targets with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (weight_le_reservation ..) ih

/-- `registry_trace_preserved`, over real histories: the reserve is exactly what some targets of the distributor hold,
no list of its targets holds more, and it is within the whole. -/
theorem registry_invariant (whole : WeightsWithinWhole) (held : ReserveHeld) (dep : Deployment) (c : Chain)
    (cfg : Pubkey) (reached : Reached entry dep c)
    (rec : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG) :
    (∃ targets : List Pubkey, targets.Nodup ∧
      (∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
        (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) ∧
      (targets.map fun k =>
        let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
        reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum = (configAt c cfg).weightReserve.toNat) ∧
    (configAt c cfg).weightReserve.toNat ≤ FULL :=
  ⟨held dep c cfg reached rec, (whole dep c cfg [] reached List.nodup_nil rec (by simp)).2⟩

/-- `registry_empty`, `born_registry`: a new config holds nothing. -/
theorem registry_born (allowed : Init.OnlyIf) (effect : Init.Effect) (d : Init) (ok : d.ok) :
    d.cfg.after.weightReserve = 0 ∧ d.cfg.after.targetCount = 0 := by
  obtain ⟨count, -, -, -, -, -, -, -, reserve, -⟩ := born_and_mint allowed effect d ok
  exact ⟨reserve, count⟩

/-- `genesis_registry`: each first target adds its active weight, within the whole. -/
theorem registry_first (allowed : AddFirst.OnlyIf) (effect : AddFirst.Effect) (d : AddFirst) (ok : d.ok) :
    d.cfg.after.weightReserve.toNat = d.cfg.before.weightReserve.toNat + d.weight.toNat ∧
    d.cfg.after.weightReserve.toNat ≤ FULL ∧ d.target.after.activeWeight = d.weight ∧
    d.target.after.pendingWeight = 0 ∧ d.target.after.pendingActivateEpoch = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, room, -⟩ := allowed d ok
  obtain ⟨-, -, -, -, -, -, -, active, pending, activate, -, -, -, reserve, -⟩ := effect d ok
  exact ⟨reserve, reserve ▸ room, active, pending, activate⟩

/-- `addTarget_registry_preserved`: the reserve grows by exactly what the new target holds. The other three steps
(`setWeight_reserve_accounted`, `veto_reserve_nat`, the add-veto) are `applied_weight`, `veto_weight`, `veto_add`. -/
theorem registry_add (allowed : AddTarget.OnlyIf) (effect : AddTarget.Effect) (d : AddTarget) (ok : d.ok) :
    d.cfg.after.weightReserve.toNat = d.cfg.before.weightReserve.toNat +
      reserved d.target.after.activeWeight d.target.after.pendingWeight d.target.after.pendingActivateEpoch ∧
    d.cfg.after.weightReserve.toNat ≤ FULL := by
  obtain ⟨checked, -, -, -, -, zero, pending, activate, -, -, -, top, -⟩ := added_target allowed effect d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, reserve, -⟩ := effect d ok
  refine ⟨?_, top⟩
  have delay := checked.2.2.2.2.1
  have nz : d.target.after.pendingActivateEpoch ≠ 0 := by
    intro z
    rw [z] at activate
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have held : reserved d.target.after.activeWeight d.target.after.pendingWeight d.target.after.pendingActivateEpoch =
      d.prop.before.newValue.toNat := by
    rw [zero, pending]
    unfold reserved
    split
    · rfl
    · rename_i n
      have : ¬(0 : UInt64) < d.prop.before.newValue := fun lt => n ⟨nz, lt⟩
      rw [UInt64.lt_iff_toNat_lt] at this
      have : (0 : UInt64).toNat = 0 := rfl
      omega
  rw [held]
  exact reserve

/-- `veto_reserve_nat`. -/
theorem veto_reserve (allowed : VetoWeight.OnlyIf) (effect : VetoWeight.Effect) (d : VetoWeight) (ok : d.ok)
    (bounded : d.cfg.before.weightReserve.toNat ≤ FULL) :
    d.cfg.after.weightReserve.toNat = d.cfg.before.weightReserve.toNat -
      reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch +
      d.target.before.activeWeight.toNat ∧ d.cfg.after.weightReserve.toNat ≤ FULL := by
  obtain ⟨-, -, -, -, pending, -⟩ := allowed d ok
  obtain ⟨-, sum, -⟩ := effect d ok
  have fits := pending.2.2.2.2.2
  have low : d.target.before.activeWeight.toNat ≤
      reserved d.target.before.activeWeight d.target.before.pendingWeight d.target.before.pendingActivateEpoch := by
    unfold reserved
    split
    · rename_i h
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h.2)
    · exact Nat.le_refl _
  omega

/-- `reserved_global_epoch_cap`, `registry_trace_global_cap`: the targets' slices of the epoch's budget fit in it, and
it fits in the schedule. -/
theorem global_epoch_cap (whole : WeightsWithinWhole) (dep : Deployment) (c : Chain) (cfg : Pubkey)
    (targets : List Pubkey) (reached : Reached entry dep c) (nodup : targets.Nodup)
    (rec : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (all : ∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
      (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) (e rate : Nat) (le : rate ≤ FULL) :
    let budget := scheduled (configAt c cfg) e * rate / FULL
    let weights := targets.map fun k =>
      let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
      (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch e).toNat
    weights.sum ≤ FULL ∧ (weights.map fun w => budget * w / FULL).sum ≤ budget ∧
      budget ≤ scheduled (configAt c cfg) e := by
  have within := weights_within whole dep c cfg targets reached nodup rec all e
  exact ⟨within, slices_within _ _ within,
    Nat.div_le_of_le_mul (Nat.mul_comm (scheduled (configAt c cfg) e) FULL ▸ Nat.mul_le_mul_left _ le)⟩

/-- `effectiveEpochMint_bounded_and_zero_capable`. -/
theorem effective_mint (rates : RatesWithinWhole) (dep : Deployment) (c : Chain) (cfg : Pubkey)
    (reached : Reached entry dep c) (rec : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (e : Nat) :
    let a := configAt c cfg
    let rate := (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch e).toNat
    rate ≤ FULL ∧ scheduled a e * rate / FULL ≤ scheduled a e ∧
    scheduled a e ≤ a.terminalEpochMint.toNat ∧ scheduled a e * 0 / FULL = 0 := by
  obtain ⟨x, y⟩ := rates dep c cfg reached rec
  have full : (10000 : UInt64).toNat = FULL := rfl
  have le : (inForce (configAt c cfg).activeMintBps (configAt c cfg).pendingMintBps
      (configAt c cfg).pendingMintActivateEpoch e).toNat ≤ FULL :=
    full ▸ inForce_le (bound := 10000) (full ▸ x) (full ▸ y)
  exact ⟨le, Nat.div_le_of_le_mul (Nat.mul_comm (scheduled _ e) FULL ▸ Nat.mul_le_mul_left _ le),
    Nat.min_le_left .., by simp⟩

/-! ## New 1: "the record may give another value for the previous epoch" (old `no_open_epoch_rewrite`)

The old theorem covered the previous epoch only during the half epoch of grace (accepted loss a). Nothing reads that
value: the only op that reads a rate or weight of a given epoch is `OpenPool`, at the running epoch, and after an apply
no earlier epoch can be opened; `Submit` and `Claim` do not read rates or weights at all. -/

theorem no_earlier_pool (fixed : ScheduleFixed) (opened : OpenPool.OnlyIf) (dep : Deployment) (c₁ c₂ : Chain)
    (es : List TxEntry) (cfg : Pubkey) (slot : UInt64) (reached : Reached entry dep c₁)
    (rec : IsRecord (c₁.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (path : HistoryPath (EntryStep dep) c₁ es c₂) (before : slot.toNat ≤ c₁.slot.toNat)
    (e : OpenPool) (at_ : e.c = c₂) (same : e.cfg.key = cfg) (ok : e.ok) :
    epochAt (configAt c₁ cfg) slot ≤ e.epoch := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, current, -⟩ := opened e ok
  obtain ⟨-, kept⟩ := fixed dep c₁ c₂ es cfg reached path rec
  have now : e.cfg.before = configAt c₂ cfg := by
    subst at_ same
    rfl
  have slots := Percolator.Incentives.path_slot path
  have g : (configAt c₂ cfg).genesisSlot = (configAt c₁ cfg).genesisSlot := by rw [kept]
  have l : (configAt c₂ cfg).epochLenSlots = (configAt c₁ cfg).epochLenSlots := by rw [kept]
  rw [current, now, at_]
  unfold epochAt
  rw [g, l]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.le_trans before slots) _)

/-- The fields of a config that rates, weights and their votes write. -/
def noRates (c : IncentiveConfig) : IncentiveConfig :=
  { c with activeMintBps := 0, pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0,
           targetCount := 0, weightReserve := 0 }
def noWeights (t : IncentiveTarget) : IncentiveTarget :=
  { t with activeWeight := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 }

/-- `Submit.Allowed` with the config and target it asks about as arguments. -/
def SubmitAsks (c : IncentiveConfig) (t : IncentiveTarget) (d : Submit) : Prop :=
  let paper := receiptOf t.targetKind d.receipt.old.data
  let k := d.chk.before
  let p := d.pool.before
  let added := (paper.shares - paper.queued) *
    (min d.c.slot.toNat (epochStart c (p.epoch.toNat + 1)) -
      max (max paper.start (epochStart c p.epoch.toNat)) k.lastCountedSlot.toNat) / c.epochLenSlots.toNat
  d.Distinct ∧ d.metas.length = 6 ∧ d.ix.size = 2 ∧ d.pool.writable ∧ d.chk.writable ∧ d.owner.signed ∧
  ((IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧ IsRecord d.target.old d.pid IncentiveTarget.size TARGET ∧
      t.cfg = d.cfg.key ∧ t.targetKind.toNat ≤ 2 ∧ d.receipt.old.owner = t.receiptProgram ∧
      d.receipt.old.lamports ≠ 0 ∧ d.receipt.old.data.size = (if t.targetKind = 0 then 152 else 128) ∧
      byteArrayReadU32 d.receipt.old.data 0 = (if t.targetKind = 0 then 0x524C5650 else 0x52534E49) ∧
      paper.target = t.targetKey ∧ d.owner.key = paper.owner) ∧
    IsRecord d.pool.old d.pid EpochPool.size POOL ∧ p.cfg = d.cfg.key ∧ p.target = d.target.key) ∧
  (IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT ∧ k.cfg = d.cfg.key ∧ k.target = d.target.key ∧
    k.receiptKey = d.receipt.key ∧ k.lastEpoch ≤ p.epoch ∧
    (k.lastEpoch = p.epoch → k.hasClaimed = 0 ∧ k.owner = d.owner.key ∧ k.epochScore.toNat + added < 2 ^ 64) ∧
    (k.lastEpoch < p.epoch → k.hasClaimed = 0 → k.epochScore ≠ 0 →
      k.owner = d.owner.key ∧ byteArrayRead d.ix 1 = 1)) ∧
  0 < c.epochLenSlots.toNat ∧ 0 < p.epochMintCap.toNat ∧ claimOpen c p.epoch.toNat < 2 ^ 64 ∧
  d.c.slot.toNat < claimOpen c p.epoch.toNat ∧ p.totalScore.toNat + added < 2 ^ 64

/-- What makes a submission succeed does not depend on any rate or weight. -/
theorem submit_reads_no_rate (d : Submit) :
    d.Allowed ↔ SubmitAsks (noRates d.cfg.before) (noWeights d.target.before) d := Iff.rfl

/-- `Claim.Allowed` with the config it asks about as an argument. -/
def ClaimAsks (c : IncentiveConfig) (d : Claim) : Prop :=
  let p := d.pool.before
  let k := d.chk.before
  d.Distinct ∧ d.metas.length = 8 ∧ d.ix.size = 1 ∧ d.owner.signed ∧ d.pool.writable ∧ d.chk.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧ IsRecord d.pool.old d.pid EpochPool.size POOL ∧
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT ∧
  p.cfg = d.cfg.key ∧ k.cfg = d.cfg.key ∧ p.target = k.target ∧ k.owner = d.owner.key ∧
  AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key ∧
  claimOpen c p.epoch.toNat < 2 ^ 64 ∧ claimOpen c p.epoch.toNat ≤ d.c.slot.toNat ∧
  k.lastEpoch = p.epoch ∧ k.hasClaimed = 0 ∧ 0 < k.epochScore.toNat ∧ 0 < p.totalScore.toNat ∧
  0 < p.epochMintCap.toNat ∧ p.epochMintCap ≤ c.terminalEpochMint ∧
  p.totalMinted.toNat + d.payout ≤ p.epochMintCap.toNat ∧
  d.token.key = splTokenProgId ∧ d.mint.writable ∧ d.dest.writable ∧ d.mint.key = c.mint

theorem claim_reads_no_rate (d : Claim) : d.Allowed ↔ ClaimAsks (noRates d.cfg.before) d := Iff.rfl

/-! ## New 2: "`VetoAdd` matches the number and the target key"

Old `vetoPendingActivation_spec` asked the same of an add-veto: the target at the canonical address of the proposal's
target key, and `pendingPropId = proposalId`. It is not weaker. -/

theorem old_veto_add (allowed : VetoAdd.OnlyIf) (stays : RecordsAtTheirAddress) (dep : Deployment) (d : VetoAdd)
    (reached : Reached entry dep d.c) (mine : d.pid = dep.progId) (ok : d.ok) :
    d.prop.old.owner = d.cfg.before.govProgram ∧ d.prop.before.magic = PROPOSAL ∧
    d.prop.before.realm = d.cfg.before.govRealm ∧ d.prop.before.passed = VETOED ∧
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.prop.before.targetKey)
      d.pid d.target.key ∧
    epochAt d.cfg.before d.c.slot < d.target.before.pendingActivateEpoch.toNat ∧
    d.target.before.pendingPropId = d.prop.before.proposalId ∧ d.target.before.activeWeight = 0 ∧
    0 < d.cfg.before.targetCount.toNat := by
  obtain ⟨-, -, -, vetoed, pending, -, zero, count, -⟩ := allowed d ok
  obtain ⟨-, -, owner, -, -, magic, realm, passed, -⟩ := vetoed
  exact ⟨owner, magic, realm, passed, veto_add_address allowed stays dep d reached mine ok, pending.2.2.2.1,
    pending.2.2.2.2.1, zero, count⟩

/-! ## The claim before its call (old `claim_prefix`) -/

theorem claim_prefix (effect : Claim.Effect) (d : Claim) (ok : d.ok) :
    d.chk.after.hasClaimed = 1 ∧ d.pool.after.totalMinted.toNat = d.pool.before.totalMinted.toNat + d.payout ∧
    ∃ made, d.calls = [made] ∧
      made.Is d.token.key [(d.mint.key, true, false), (d.dest.key, true, false), (d.auth.key, false, true)]
        (7 :: u64ToLeBytes (UInt64.ofNat d.payout)) := by
  obtain ⟨chk, -, minted, -, -, call, -⟩ := effect d ok
  exact ⟨by rw [chk], minted, call⟩

/-! ## Creating a record (old `allocRecord_system_only_and_canonical_pda`; here the pool, the others are alike) -/

theorem alloc_pool (allowed : OpenPool.OnlyIf) (effect : OpenPool.Effect) (calls : OnlyClaimCallsToken)
    (d : OpenPool) (ok : d.ok) :
    AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes d.target.key ++ u64ToLeBytes (byteArrayReadU64 d.ix 1))
      d.pid d.pool.key ∧ Unused d.pool ∧ New d.c.rent d.pid EpochPool.size d.pool ∧
    (∀ call ∈ d.calls, call.programIs systemProgId) ∧ d.OnlyChanges [d.pool.key, d.payer.key] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, canon, unused, -⟩ := allowed d ok
  obtain ⟨new, -, -, -, -, -, -, -, -, -, only⟩ := effect d ok
  exact ⟨canon, unused, new, (only_capped_mint calls).2.2.2.1 d ok, only⟩

/-! ## The three Core-rely theorems (old `inc_op1_coreRely`, `inc_op8_coreRely`, `incentives_nonCpi_coreRely`)

They said that Incentives leaves Core's accounts and the vault alone, which the old proofs of Core had to assume. The
sentences of Core assume it of no program: they hold over histories in which any other program takes steps, and
`core_rely` says what such a step does to Core's accounts. For the vault it is `VaultFallsOnlyForSigners`. -/

theorem core_rely {core : Deployment} {c c' : Chain} {p : Pubkey} (step : EntryStep core c (.other p) c')
    {k : Pubkey} {a : ChainAcct} (there : c.accts k = some a) (owned : a.owner = core.progId) :
    ∃ lamports, a.lamports.toNat ≤ lamports.toNat ∧ c'.accts k = some { a with lamports } := by
  cases step with
  | other notOurs rules _ => exact rules.ownerRule k a there fun same => notOurs (same.symm.trans owned)

example (h : Percolator.Core.Audit.Never.VaultFallsOnlyForSigners) := h

#print axioms registry_invariant
#print axioms registry_add
#print axioms global_epoch_cap
#print axioms no_earlier_pool
#print axioms submit_reads_no_rate
#print axioms claim_reads_no_rate
#print axioms old_veto_add
#print axioms core_rely

#print axioms submitted
#print axioms gov_trace
#print axioms claim_epoch
#print axioms added_once
#print axioms closed_no_reapply_weight
#print axioms cumulative
#print axioms global_epoch_cap
#print axioms claim_prefix
#print axioms alloc_pool
end DeriveIncentives
