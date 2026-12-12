import Percolator.Verify.TypedGovernanceSpecs
import Percolator.IncentivesModule
import Percolator.PercolatorVault
import Percolator.InsuranceModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
namespace Percolator.Verify.TypedIncentivesSpecs
/-! ## 1. Pure schedule -/
/-- Natural-number schedule `min(terminal, init + e * ramp)`. -/
def baseEpochMintNat (init ramp terminal e : Nat) : Nat := min terminal (init + e * ramp)
/-- Emission of epoch `e` at a rate of `bps` basis points. -/
def effectiveEpochMintNat (init ramp terminal bps e : Nat) : Nat := baseEpochMintNat init ramp terminal e * bps / 10_000
/-- The compiled schedule equals the natural-number schedule whenever `init ≤ terminal`. -/
theorem baseEpochMint_toNat (i r t e : UInt64) (le : i.toNat ≤ t.toNat) :
    (baseEpochMint i r t e).toNat = baseEpochMintNat i.toNat r.toNat t.toNat e.toNat := by
  have bound := t.toNat_lt
  have quot : ((t - i) / r).toNat = (t.toNat - i.toNat) / r.toNat := by
    rw [UInt64.toNat_div, MathAuto.toNat_sub_eq le]
  unfold baseEpochMint baseEpochMintNat
  rw [Nat.min_def]
  split
  · rename_i zero
    rw [beq_iff_eq.mp zero]
    simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    split
    all_goals omega
  rename_i nonzero
  have pos : 0 < r.toNat := Nat.pos_of_ne_zero fun z => nonzero (beq_iff_eq.mpr (UInt64.toNat_inj.mp z))
  have under := Nat.div_mul_le_self (t.toNat - i.toNat) r.toNat
  have over := Nat.lt_mul_div_succ (t.toNat - i.toNat) pos
  split
  · rename_i late
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, quot] at late
    have step := Nat.mul_le_mul_left r.toNat (show (t.toNat - i.toNat) / r.toNat + 1 ≤ e.toNat from late)
    rw [Nat.mul_comm r.toNat e.toNat] at step
    split
    all_goals omega
  · rename_i early
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, quot, Nat.not_lt] at early
    have step := Nat.mul_le_mul_right r.toNat early
    rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (a := e.toNat * r.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    split
    all_goals omega
theorem incentives_baseEpochMint_monotone_and_capped (init ramp terminal : Nat) :
    (∀ e, baseEpochMintNat init ramp terminal e ≤ terminal) ∧
    (∀ e later, e ≤ later → baseEpochMintNat init ramp terminal e ≤ baseEpochMintNat init ramp terminal later) ∧
    ∀ i r t e : UInt64, i.toNat ≤ t.toNat →
      (baseEpochMint i r t e).toNat = baseEpochMintNat i.toNat r.toNat t.toNat e.toNat := by
  refine ⟨fun e => Nat.min_le_left .., fun e later le => ?_, baseEpochMint_toNat⟩
  have step := Nat.mul_le_mul_right ramp le
  unfold baseEpochMintNat
  omega
/-- The compiled rate selector never exceeds the larger of its two inputs. -/
theorem effValue_le {active pending activate e bound : UInt64} (ha : active.toNat ≤ bound.toNat)
    (hp : pending.toNat ≤ bound.toNat) : (effValue active pending activate e).toNat ≤ bound.toNat := by
  unfold effValue
  split
  all_goals assumption
theorem incentives_effectiveEpochMint_bounded_and_zero_capable (init ramp terminal bps e : Nat) :
    (bps ≤ 10_000 → effectiveEpochMintNat init ramp terminal bps e ≤ baseEpochMintNat init ramp terminal e ∧
      baseEpochMintNat init ramp terminal e ≤ terminal) ∧
    effectiveEpochMintNat init ramp terminal 0 e = 0 ∧
    ∀ active pending activate epoch : UInt64, active.toNat ≤ 10_000 → pending.toNat ≤ 10_000 →
      (effValue active pending activate epoch).toNat ≤ 10_000 := by
  refine ⟨fun le => ⟨?_, Nat.min_le_left ..⟩, ?_, fun _ _ _ _ ha hp => effValue_le (bound := 10_000) ha hp⟩
  · exact Nat.div_le_of_le_mul (Nat.mul_comm 10_000 _ ▸ Nat.mul_le_mul_left _ le)
  · unfold effectiveEpochMintNat
    omega
/-- A governance write at `cur` promotes the value in force and schedules `next` at `cur + delay`. Until then,
    every epoch (past, current, or inside the delay) reads the value that was in force at `cur`. -/
theorem effValue_window {active pending activate cur delay next e : UInt64}
    (fits : cur.toNat + delay.toNat < 2 ^ 64) (early : e.toNat < cur.toNat + delay.toNat) :
    effValue (effValue active pending activate cur) next (cur + delay) e =
      effValue active pending activate cur := by
  have late : ¬ cur + delay ≤ e := by
    rw [UInt64.le_iff_toNat_le, MathAuto.toNat_add_eq fits]
    omega
  generalize effValue active pending activate cur = now
  simp only [effValue, ge_iff_le, late, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
/-- An epoch `e ≤ cur` reads the same value as `cur` when the pending value is settled for it: nothing is
    pending, or it activated at or before `e`, or it has not activated by `cur`. -/
theorem effValue_settled {active pending activate e cur : UInt64} (past : e.toNat ≤ cur.toNat)
    (settled : activate = 0 ∨ activate.toNat ≤ e.toNat ∨ cur.toNat < activate.toNat) :
    effValue active pending activate e = effValue active pending activate cur := by
  unfold effValue
  by_cases zero : activate = 0
  · subst zero
    rfl
  · have same : decide (e ≥ activate) = decide (cur ≥ activate) := by
      rw [decide_eq_decide, ge_iff_le, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
      rcases settled with none | done | later
      · exact (zero none).elim
      all_goals omega
    rw [same]
/-- Limit of the two-slot design: an epoch strictly before an activation that has already happened is not
    settled, and a later governance write changes what `effValue` reads for it. Here the rate was `10_000`
    until epoch `5` and `5_000` from then on. A write at epoch `7` promotes `5_000`, and epoch `3` then reads
    `5_000` instead of `10_000`. The handlers never read such an epoch: a pool opens only during its own epoch
    and `incentives_no_open_epoch_rewrite` covers every epoch that still accepts receipts. -/
theorem effValue_unsettled_past_epoch_can_change :
    effValue (effValue 10_000 5_000 5 7) 0 (7 + 1) 3 ≠ effValue 10_000 5_000 5 3 := by
  decide
/-- A timelocked slot pair: `active` now and `pending` from epoch `activate` on (`0`: nothing pending). The mint
    rate of a config and the weight of a target are both stored this way. -/
structure Sched where
  active : UInt64
  pending : UInt64
  activate : UInt64
/-- The value in force at epoch `e`. -/
def Sched.inForce (x : Sched) (e : UInt64) : UInt64 := effValue x.active x.pending x.activate e
/-- The governance write at epoch `cur`: promote the value in force, schedule `next` at `cur + delay`. -/
def Sched.apply (x : Sched) (cur delay next : UInt64) : Sched := ⟨x.inForce cur, next, cur + delay⟩
/-- Any sequence of governance writes to one slot pair, each at a current epoch in `[lo, hi)` with a rate or
    weight of at most `10_000`: exactly the guards `ApplyGovProposal` enforces. -/
inductive SchedTrace (delay : UInt64) (lo hi : Nat) : Sched → Sched → Prop
  | start (x : Sched) : SchedTrace delay lo hi x x
  | apply {x y : Sched} (cur next : UInt64) : SchedTrace delay lo hi x y → lo ≤ cur.toNat → cur.toNat < hi →
      cur.toNat + delay.toNat < 2 ^ 64 → next.toNat ≤ 10_000 → SchedTrace delay lo hi x (y.apply cur delay next)
/-- No sequence of governance writes lifts a rate or weight above `10_000`, at any epoch. -/
theorem schedTrace_bounded {delay : UInt64} {lo hi : Nat} {x y : Sched} (trace : SchedTrace delay lo hi x y)
    (ha : x.active.toNat ≤ 10_000) (hp : x.pending.toNat ≤ 10_000) (e : UInt64) :
    (y.inForce e).toNat ≤ 10_000 := by
  have both : y.active.toNat ≤ 10_000 ∧ y.pending.toNat ≤ 10_000 := by
    induction trace with
    | start => exact ⟨ha, hp⟩
    | apply cur next _ _ _ _ rate ih => exact ⟨effValue_le (bound := 10_000) ih.1 ih.2, rate⟩
  exact effValue_le (bound := 10_000) both.1 both.2
/-- Timelock over a whole trace: if every write lands in `[lo, lo + delay)`, every epoch before `lo + delay`
    still reads the value `v` it read before the trace. -/
theorem schedTrace_timelocked {delay : UInt64} {lo hi : Nat} {x y : Sched} {v : UInt64}
    (trace : SchedTrace delay lo hi x y) (short : hi ≤ lo + delay.toNat)
    (held : ∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) :
    ∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v := by
  induction trace with
  | start => exact held
  | apply cur next _ low high fits _ ih =>
    intro e early
    exact (effValue_window fits (by omega)).trans (ih cur (Nat.lt_of_lt_of_le high short))
/-! ## 2. Cumulative issuance -/
/-- Per-epoch minted totals and the cumulative supply after any sequence of claims in epochs `< E`. Each step
    carries exactly the guard proven for `ClaimEpoch`: `totalMinted + payout ≤ epochMintCap`. -/
inductive ClaimTrace (cap : Nat → Nat) (E : Nat) : (Nat → Nat) → Nat → Prop
  | genesis : ClaimTrace cap E (fun _ => 0) 0
  | claim {minted : Nat → Nat} {total : Nat} (e payout : Nat) : ClaimTrace cap E minted total → e < E →
      minted e + payout ≤ cap e →
      ClaimTrace cap E (fun x => if x = e then minted e + payout else minted x) (total + payout)
private theorem sumTo_le {f g : Nat → Nat} (le : ∀ e, f e ≤ g e) (n : Nat) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (le k)
private theorem sumTo_le_mul {f : Nat → Nat} {bound : Nat} (le : ∀ e, f e ≤ bound) (n : Nat) :
    sumTo f n ≤ n * bound := by
  induction n with
  | zero => exact Nat.le_of_eq (Nat.zero_mul _).symm
  | succ k ih => exact Nat.succ_mul k bound ▸ Nat.add_le_add ih (le k)
private theorem sumTo_zero (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih
private theorem sumTo_bump (f : Nat → Nat) (e p n : Nat) :
    sumTo (fun x => if x = e then f e + p else f x) n = sumTo f n + if e < n then p else 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, ih]
    by_cases same : k = e
    · subst same
      simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one]
      omega
    · have shift : e < k + 1 ↔ e < k := by omega
      simp only [same, ↓reduceIte, shift]
      omega
theorem incentives_cumulative_issuance_bounded {init ramp terminal E total : Nat} {cap minted : Nat → Nat}
    (capped : ∀ e, cap e ≤ baseEpochMintNat init ramp terminal e) (trace : ClaimTrace cap E minted total) :
    total ≤ sumTo (baseEpochMintNat init ramp terminal) E ∧
    sumTo (baseEpochMintNat init ramp terminal) E ≤ E * terminal := by
  have inv : total = sumTo minted E ∧ ∀ e, minted e ≤ cap e := by
    induction trace with
    | genesis => exact ⟨(sumTo_zero E).symm, fun _ => Nat.zero_le _⟩
    | claim e payout _ early guard ih =>
      refine ⟨by simp only [sumTo_bump, ih.1, early, ↓reduceIte], fun x => ?_⟩
      dsimp only
      split
      · rename_i same
        exact same ▸ guard
      · exact ih.2 x
  exact ⟨inv.1 ▸ sumTo_le (fun e => Nat.le_trans (inv.2 e) (capped e)) E, sumTo_le_mul (fun _ => Nat.min_le_left ..) E⟩
/-! ## 3. Handler theorems -/
/-- First slot at which epoch `e` can be claimed and from which it accepts no receipt:
    `epochEnd(e) + epochLen / 2`. -/
def claimOpenSlotNat (genesis epochLen epoch : Nat) : Nat := genesis + epoch * epochLen + epochLen + epochLen / 2
theorem submitGraceSlots_toNat (epochLen : UInt64) : (submitGraceSlots epochLen).toNat = epochLen.toNat / 2 := by
  rw [submitGraceSlots, UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow ..
/-- What a successful `ClaimEpoch` checked in `s` and wrote before its only CPI. `mid` is the state handed
    to SPL `MintTo`, and `payout` the minted amount. The claim ran at or after `claimOpenSlot` of the pool's epoch,
    when `totalScore` no longer changes. -/
abbrev Claimed (s mid : SvmState) (cfg pool chk owner : AccountView) (payout : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ k.owner = readPubkey s (keyPtr owner) ∧
  k.cfg = readPubkey s (keyPtr cfg) ∧ p.cfg = readPubkey s (keyPtr cfg) ∧ k.lastEpoch = p.epoch ∧
  p.target = k.target ∧ k.hasClaimed = 0 ∧
  claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ≤ s.slot.toNat ∧
  payout.toNat = k.epochScore.toNat * p.epochMintCap.toNat / p.totalScore.toNat ∧
  p.totalMinted.toNat + payout.toNat ≤ p.epochMintCap.toNat ∧ payout.toNat ≤ p.epochMintCap.toNat ∧
  p.epochMintCap.toNat ≤ c.terminalEpochMint.toNat ∧
  (SpanValid (dataPtr pool) EpochPool.size → SpanValid (dataPtr chk) ReceiptCheckpoint.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    (ReceiptCheckpoint.read mid (dataPtr chk)).hasClaimed = 1 ∧
    (EpochPool.read mid (dataPtr pool)).totalMinted.toNat = p.totalMinted.toNat + payout.toNat)
theorem incentives_claimEpoch_strictly_bounded (input : Ptr) (s s' : SvmState) (hLo : 49 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleClaimEpoch input s = .ok () s') :
    ∃ n cfg ix progId pool chk owner args mid, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok owner s ∧
      claimPrefix input s = .ok args mid ∧ Claimed s mid cfg pool chk owner args.2.2.2.2.1 := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold claimPrefix claimOpenSlot checkRec at pre
  simp only [bind_assoc, pure_bind] at pre
  svm_symexec pre
  subst hret
  have minted := MathAuto.toNat_add_eq hadd_3
  have guard := minted ▸ UInt64.le_iff_toNat_le.mp hreq_17
  have ended := UInt64.le_iff_toNat_le.mp hreq_13
  rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
    MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at ended
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, owner, _, mid, hparse, hcursor, hcursor_1, hcursor_2, run,
    hreq_10, hkey_3, hkey_2, hkey, hreq_14.1, hkey_1, hreq_14.2, ended, hmulDiv_2, guard,
    Nat.le_trans (Nat.le_add_left ..) guard, UInt64.le_iff_toNat_le.mp hreq_16, fun _ _ _ => ?_⟩
  have claimed : (ReceiptCheckpoint.read mid (dataPtr chk)).hasClaimed = 1 := by svm_struct_update
  have total : (EpochPool.read mid (dataPtr pool)).totalMinted =
      (EpochPool.read s (dataPtr pool)).totalMinted + payout := by svm_struct_update
  exact ⟨claimed, total ▸ minted⟩
/-- Promoting at `cur` and scheduling a new value at `cur + delay` (`delay ≥ 1`) leaves the value in force at
    `cur` unchanged. -/
theorem effValue_timelocked {active pending activate cur delay next : UInt64} (one : 1 ≤ delay.toNat)
    (fits : cur.toNat + delay.toNat < 2 ^ 64) :
    effValue (effValue active pending activate cur) next (cur + delay) cur =
      effValue active pending activate cur :=
  effValue_window fits (by omega)
/-- Which epochs are still open for `SubmitReceipt` at slot `now`: none before `currentEpoch - 1`, and
    `currentEpoch - 1` only during the first `epochLen / 2` slots of the current epoch. -/
theorem open_submission_epochs {now g L e : Nat} (pos : 0 < L) (started : g ≤ now)
    (open_ : now < claimOpenSlotNat g L e) :
    (now - g) / L ≤ e + 1 ∧ ((now - g) / L = e + 1 → (now - g) % L < L / 2) := by
  have split := Nat.div_add_mod (now - g) L
  have small := Nat.mod_lt (now - g) pos
  unfold claimOpenSlotNat at open_
  rw [Nat.mul_comm e L] at open_
  have near : (now - g) / L ≤ e + 1 := Nat.le_of_not_lt fun far => by
    have step := Nat.mul_le_mul_left L (show e + 2 ≤ (now - g) / L from far)
    rw [Nat.mul_add] at step
    omega
  refine ⟨near, fun last => ?_⟩
  rw [last, Nat.mul_add] at split
  omega
/-- The grace-window rule of `ApplyGovProposal`, on a slot pair: nothing is pending, or the pending value did not
    activate exactly at the current epoch, or the previous epoch is closed for submissions. -/
abbrev GraceRule (x : Sched) (cur : UInt64) (now g L : Nat) : Prop :=
  x.activate = 0 ∨ x.activate ≠ cur ∨ L / 2 ≤ (now - g) % L
/-- The reported promotion is rejected. With `genesis = 0` and `epochLen = 2`, slot `2` is epoch `1` and still
    inside the grace window of epoch `0` (`2 < 3`). A pending `10_000` that activates at epoch `1` fails the rule
    there, so `ApplyGovProposal` cannot copy it into `active`, where epoch `0` would read it instead of `100`. -/
theorem graceRule_rejects_grace_window_promotion :
    ¬ GraceRule ⟨100, 10_000, 1⟩ 1 2 0 2 ∧ 2 < claimOpenSlotNat 0 2 0 ∧ GraceRule ⟨100, 10_000, 1⟩ 1 3 0 2 := by
  decide
/-- No open epoch is rewritten. Under the grace-window rule, a governance write at the current epoch leaves the
    value read by every started epoch that still accepts receipts (the current one, and the previous one inside
    its grace window) exactly as it was. -/
theorem Sched.apply_keeps_open_epoch {x : Sched} {cur delay next e : UInt64} {now g L : Nat}
    (one : 1 ≤ delay.toNat) (fits : cur.toNat + delay.toNat < 2 ^ 64) (pos : 0 < L) (started : g ≤ now)
    (current : cur.toNat = (now - g) / L) (past : e.toNat ≤ cur.toNat)
    (open_ : now < claimOpenSlotNat g L e.toNat) (rule : GraceRule x cur now g L) :
    (x.apply cur delay next).inForce e = x.inForce e := by
  obtain ⟨near, grace⟩ := open_submission_epochs pos started open_
  refine Eq.trans (b := x.inForce cur) (effValue_window fits (by omega)) (effValue_settled past ?_).symm
  by_cases same : e.toNat = cur.toNat
  · omega
  · rcases rule with none | other | closed
    · exact .inl none
    · have apart : x.activate.toNat ≠ cur.toNat := fun eq => other (UInt64.toNat_inj.mp eq)
      omega
    · have inside := grace (by omega)
      omega
/-- The mint-rate slot pair of a config. -/
abbrev rateOf (c : IncentiveConfig) : Sched := ⟨c.activeMintBps, c.pendingMintBps, c.pendingMintActivateEpoch⟩
/-- The weight slot pair of a target. -/
abbrev weightOf (t : IncentiveTarget) : Sched := ⟨t.activeWeight, t.pendingWeight, t.pendingActivateEpoch⟩
/-- The birth-frozen fields of a config are the same in `c` and `c'`. -/
abbrev Frozen (c c' : IncentiveConfig) : Prop :=
  c'.pdaBump = c.pdaBump ∧ c'.mint = c.mint ∧ c'.govProgram = c.govProgram ∧ c'.govRealm = c.govRealm ∧
  c'.initEpochMint = c.initEpochMint ∧ c'.rampStep = c.rampStep ∧
  c'.terminalEpochMint = c.terminalEpochMint ∧ c'.epochLenSlots = c.epochLenSlots ∧
  c'.genesisSlot = c.genesisSlot ∧ c'.activationDelayEpochs = c.activationDelayEpochs ∧
  c'.maxTargets = c.maxTargets
/-- Config-level effect of an applied proposal: exactly one of the three governance actions. -/
abbrev GovStep (c c' : IncentiveConfig) (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) : Prop :=
  (p.actionKind = 1 ∧ c' = { c with weightReserve := c'.weightReserve } ∧
    c'.weightReserve.toNat ≤ BPS_DEN.toNat ∧
    ∃ oldB newB : Nat,
      oldB = (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat ∧
      newB = (if p.newValue > effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
        then p.newValue else effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur).toNat ∧
      oldB ≤ c.weightReserve.toNat ∧ c'.weightReserve.toNat = c.weightReserve.toNat - oldB + newB) ∨
  (p.actionKind = 0 ∧ c.targetCount.toNat < c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧
    c' = { c with
      targetCount := c.targetCount + 1
      weightReserve := c.weightReserve + p.newValue }) ∨
  (p.actionKind = 2 ∧ c' = { c with
    activeMintBps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
    pendingMintBps := p.newValue
    pendingMintActivateEpoch := cur + c.activationDelayEpochs
    pendingMintPropId := p.proposalId })
/-- Safety of a governance step: the birth-frozen fields are preserved, the target count stays within
    `maxTargets ≤ 1024`, the pending rate stays `≤ 10_000`, and the rate in force at the current epoch is
    unchanged because any new rate activates at `cur + activationDelayEpochs`. -/
abbrev GovSafe (c c' : IncentiveConfig) (cur : UInt64) : Prop :=
  Frozen c c' ∧
  (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
  (c'.targetCount ≠ c.targetCount → c'.maxTargets.toNat ≤ 1024) ∧
  (c.pendingMintBps.toNat ≤ 10_000 → c'.pendingMintBps.toNat ≤ 10_000) ∧
  (c'.pendingMintActivateEpoch = c.pendingMintActivateEpoch ∨
    c'.pendingMintActivateEpoch.toNat = cur.toNat + c.activationDelayEpochs.toNat) ∧
  effValue c'.activeMintBps c'.pendingMintBps c'.pendingMintActivateEpoch cur =
    effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
theorem govStep_safe {c c' : IncentiveConfig} {t : IncentiveTarget} {p : GovProposal} {cur : UInt64}
    (step : GovStep c c' t p cur)
    (one : 1 ≤ c.activationDelayEpochs.toNat) (fits : cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64)
    (rate : p.newValue.toNat ≤ 10_000) : GovSafe c c' cur := by
  rcases step with ⟨-, same, -⟩ | ⟨-, room, top, rfl⟩ | ⟨-, rfl⟩
  · rw [same]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id,
      fun ne => (ne rfl).elim, id, .inl rfl, rfl⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ?_, fun _ => top, id, .inl rfl, rfl⟩
    have next : (c.targetCount + 1).toNat = c.targetCount.toNat + 1 :=
      MathAuto.toNat_add_eq (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt room) c.maxTargets.toNat_lt)
    exact next ▸ room
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id, fun ne => (ne rfl).elim, fun _ => rate,
      .inr (MathAuto.toNat_add_eq fits), effValue_timelocked one fits⟩
/-- Any sequence of applied proposals on one config, each at a current epoch in `[lo, hi)`. Every step carries
    exactly the facts `ApplyGovProposal` is proven to check: its `GovStep`, a delay of at least one epoch, no
    epoch overflow, and a new value of at most `10_000`. -/
inductive GovTrace (lo hi : Nat) : IncentiveConfig → IncentiveConfig → Prop
  | start (c : IncentiveConfig) : GovTrace lo hi c c
  | step {c c' c'' : IncentiveConfig} (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) :
      GovTrace lo hi c c' → GovStep c' c'' t p cur → lo ≤ cur.toNat → cur.toNat < hi →
      1 ≤ c'.activationDelayEpochs.toNat →
      cur.toNat + c'.activationDelayEpochs.toNat < 2 ^ 64 → p.newValue.toNat ≤ 10_000 → GovTrace lo hi c c''
/-- Over any sequence of applied proposals the birth-frozen fields never change, the target count stays within
    `maxTargets`, and the mint rate evolves only by timelocked writes of at most `10_000`. -/
theorem govTrace_safe {lo hi : Nat} {c c' : IncentiveConfig} (trace : GovTrace lo hi c c') :
    Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    SchedTrace c.activationDelayEpochs lo hi (rateOf c) (rateOf c') := by
  induction trace with
  | start => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id, .start _⟩
  | step t p cur _ move low high one fits rate ih =>
    obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩, count, sched⟩ := ih
    obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, room, -, -, -, -⟩ := govStep_safe move one fits rate
    refine ⟨⟨g1.trans f1, g2.trans f2, g3.trans f3, g4.trans f4, g5.trans f5, g6.trans f6, g7.trans f7,
      g8.trans f8, g9.trans f9, g10.trans f10, g11.trans f11⟩, fun le => room (count le), ?_⟩
    rcases move with ⟨-, same, -⟩ | ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩
    · rw [same]
      exact sched
    · exact sched
    · exact f10 ▸ sched.apply cur p.newValue low high (f10 ▸ fits) rate
/-- The three records written by `ApplyGovProposal` are valid, pairwise disjoint account data spans. -/
abbrev ApplyGeometry (cfg applied target : AccountView) : Prop :=
  SpanValid (dataPtr cfg) IncentiveConfig.size ∧ SpanValid (dataPtr applied) AppliedProposal.size ∧
  SpanValid (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr cfg) IncentiveConfig.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size
/-- The current epoch read by `ApplyGovProposal`. -/
abbrev currentEpoch (s : SvmState) (cfg : AccountView) : UInt64 :=
  (s.slot - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot) / (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots

private theorem applyDeadlineFitNat {endSlot delay epochLen : UInt64}
    (hadd : delay.toNat + 2 < 2 ^ 64)
    (hmul : (delay + 2).toNat * epochLen.toNat < 2 ^ 64)
    (hadd_1 : endSlot.toNat + ((delay + 2) * epochLen).toNat < 2 ^ 64) :
    endSlot.toNat + (delay.toNat + 2) * epochLen.toNat < 2 ^ 64 := by
  rw [MathAuto.toNat_mul_eq hmul, MathAuto.toNat_add_eq hadd] at hadd_1
  exact hadd_1

private theorem applyDeadlineLtNat {now endSlot delay epochLen : UInt64}
    (hadd : delay.toNat + 2 < 2 ^ 64)
    (hmul : (delay + 2).toNat * epochLen.toNat < 2 ^ 64)
    (hadd_1 : endSlot.toNat + ((delay + 2) * epochLen).toNat < 2 ^ 64)
    (hlt : now < endSlot + (delay + 2) * epochLen) :
    now.toNat < endSlot.toNat + (delay.toNat + 2) * epochLen.toNat := by
  have hltNat := UInt64.lt_iff_toNat_lt.mp hlt
  rw [MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_mul_eq hmul, MathAuto.toNat_add_eq hadd] at hltNat
  exact hltNat

section Apply
variable {input : Ptr} {s s' : SvmState} {n : UInt64} {cfg prop applied target : AccountView}
  {ix : LeanSVM.ByteSlice} {progId : Ptr} (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
  (h : handleApplyGovProposal input s = .ok () s') (hp : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
  (h1 : nextCursor cfg s = .ok prop s) (h2 : nextCursor prop s = .ok applied s)
  (h3 : nextCursor applied s = .ok target s) (geo : ApplyGeometry cfg applied target)
include hLo hHi h hp h1 h2 h3 geo
set_option hygiene false in
/-- Run every branch of `ApplyGovProposal` on the named accounts, with slots read at entry. -/
local macro "apply_run" : tactic => `(tactic| (
  unfold handleApplyGovProposal applyAddTarget applySetWeight applyDeadlineSlot promotable checkRec checkSized
    checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  rotate_left 3
  cases h
  all_goals
    cases hparse.symm.trans hp
    cases hcursor.symm.trans h1
    cases hcursor_1.symm.trans h2
    cases hcursor_2.symm.trans h3
    try simp only [hF₂.slotEq] at *
    simp only [hF₁.slotEq] at *))
omit geo in
/-- Checks of `ApplyGovProposal` that follow its first branch: fresh marker, delay, bound on the new value, no
    epoch overflow, and for `AddTarget` the canonical target address. -/
private theorem apply_checks :
    (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧
    1 ≤ (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat ∧
    (GovProposal.read s (dataPtr prop)).newValue.toNat ≤ 10_000 ∧
    (currentEpoch s cfg).toNat + (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat < 2 ^ 64 ∧
    (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat < 2 ^ 64 ∧
    s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
      (dataPtr prop + GovProposal.targetKeyOff) 32) := by
  apply_run
  · exact ⟨hreq_15, UInt64.le_iff_toNat_le.mp hreq_17.1, UInt64.le_iff_toNat_le.mp hreq_17.2, hadd_2,
      applyDeadlineFitNat hadd hmul hadd_1, applyDeadlineLtNat hadd hmul hadd_1 hreq_18,
      fun _ => atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_14⟩
  all_goals exact ⟨hreq_14, UInt64.le_iff_toNat_le.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2, hadd_2,
    applyDeadlineFitNat hadd hmul hadd_1, applyDeadlineLtNat hadd hmul hadd_1 hreq_17,
    fun kind => absurd kind hc⟩
set_option hygiene false in
/-- `apply_run`, then name the record spans and drop the facts the readbacks do not use. -/
local macro "apply_exec" : tactic => `(tactic| (
  apply_run
  all_goals
    obtain ⟨validCfg, validApplied, validTarget, _, _, _⟩ := geo
    try clear hderivePda_1
    clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13
      hreq_14 hreq_15 hreq_16 hparse hcursor hcursor_1 hcursor_2 hrequireNonDup hrequireNonDup_1
      hrequireNonDup_2 hp h1 h2 h3 hadd hderivePda))
private theorem apply_marks : (AppliedProposal.read s' (dataPtr applied)).applied = 1 := by
  apply_exec
  all_goals svm_struct_update
/-- `ApplyGovProposal` writes only the config, the applied marker and the target record. -/
private theorem apply_frame : WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size),
    (dataPtr applied, AppliedProposal.size), (dataPtr target, IncentiveTarget.size)] := by
  apply_exec
  all_goals
    intro x high outside
    refine hframe.mem x fun bad => ?_
  · rcases bad with low | ((((((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      | w) | w) | w) | w)
    · omega
    iterate 5 exact outside_field outside (.tail _ (.head _)) validApplied (by decide) w
    iterate 10 exact outside_field outside (.tail _ (.tail _ (.head _))) validTarget (by decide) w
    iterate 2 exact outside_field outside (.head _) validCfg (by decide) w
  · rcases bad with low | (((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    iterate 5 exact outside_field outside (.tail _ (.head _)) validApplied (by decide) w
    iterate 4 exact outside_field outside (.tail _ (.tail _ (.head _))) validTarget (by decide) w
    exact outside_field outside (.head _) validCfg (by decide) w
  · rcases bad with low | ((((((((w | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    iterate 5 exact outside_field outside (.tail _ (.head _)) validApplied (by decide) w
    iterate 4 exact outside_field outside (.head _) validCfg (by decide) w
/-- `AddTarget` starts the new target at weight zero with the proposed weight pending. -/
private theorem apply_added (kind : (GovProposal.read s (dataPtr prop)).actionKind = 0) :
    (IncentiveTarget.read s' (dataPtr target)).activeWeight = 0 ∧
    (IncentiveTarget.read s' (dataPtr target)).pendingWeight = (GovProposal.read s (dataPtr prop)).newValue := by
  apply_exec
  · clear hreq_17 hreq_18 hreq_19 hreq_20 hreq_21 hreq_22 hreq_23
    have zero : (IncentiveTarget.read s' (dataPtr target)).activeWeight = 0 := by svm_struct_update
    have next : (IncentiveTarget.read s' (dataPtr target)).pendingWeight =
        s.readU64 (dataPtr prop + GovProposal.newValueOff) := by svm_struct_update
    exact ⟨zero, next⟩
  all_goals exact absurd kind hc
private theorem apply_added_receiptProgram (kind : (GovProposal.read s (dataPtr prop)).actionKind = 0)
    (validProp : SpanValid (dataPtr prop) GovProposal.size)
    (djCfg : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr prop) GovProposal.size)
    (djApplied : spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr prop) GovProposal.size)
    (djTarget : spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr prop) GovProposal.size) :
    (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
      (GovProposal.read s (dataPtr prop)).receiptProgram := by
  have djTC := geo.2.2.2.2.2
  apply_exec
  · clear hreq_17 hreq_18 hreq_19 hreq_20 hreq_21 hreq_22 hreq_23
    have srcFits : (dataPtr prop + GovProposal.receiptProgramOff).toNat + 32 ≤ 2 ^ 64 :=
      (validProp.field_noWrap (off := GovProposal.receiptProgramOff) (w := 32) (by decide)).2.1
    have dstFits : (dataPtr target + IncentiveTarget.receiptProgramOff).toNat + 32 ≤ 2 ^ 64 :=
      (validTarget.field_noWrap (off := IncentiveTarget.receiptProgramOff) (w := 32) (by decide)).2.1
    have tailMem : ∀ y, ¬ (SymExec.WSpan (dataPtr cfg + IncentiveConfig.weightReserveOff) 8 y ∨
        SymExec.WSpan (dataPtr cfg + IncentiveConfig.targetCountOff) 8 y ∨
        SymExec.WSpan (dataPtr target + IncentiveTarget.pendingPropIdOff) 8 y ∨
        SymExec.WSpan (dataPtr target + IncentiveTarget.targetIndexOff) 8 y ∨
        SymExec.WSpan (dataPtr target + IncentiveTarget.pendingActivateEpochOff) 8 y ∨
        SymExec.WSpan (dataPtr target + IncentiveTarget.pendingWeightOff) 8 y ∨
        SymExec.WSpan (dataPtr target + IncentiveTarget.activeWeightOff) 8 y) →
        s'.mem y = s₁₃.mem y := fun y out => by
      rw [hs₂₀, mem_writeU64_outside_span _ _ y _ (field_fits validCfg (by decide)) fun w =>
          out (.inl (wspan_of_inSpan w))]
      have out := fun h => out (.inr h)
      rw [hs₁₉, mem_writeU64_outside_span _ _ y _ (field_fits validCfg (by decide)) fun w =>
          out (.inl (wspan_of_inSpan w)),
        hs₁₈, mem_writeU64_outside_span _ _ y _ (field_fits validTarget (by decide)) fun w =>
          out (.inr (.inl (wspan_of_inSpan w))),
        hs₁₇, mem_writeU64_outside_span _ _ y _ (field_fits validTarget (by decide)) fun w =>
          out (.inr (.inr (.inl (wspan_of_inSpan w)))),
        hs₁₆, mem_writeU64_outside_span _ _ y _ (field_fits validTarget (by decide)) fun w =>
          out (.inr (.inr (.inr (.inl (wspan_of_inSpan w))))),
        hs₁₅, mem_writeU64_outside_span _ _ y _ (field_fits validTarget (by decide)) fun w =>
          out (.inr (.inr (.inr (.inr (.inl (wspan_of_inSpan w)))))),
        hs₁₄, mem_writeU64_outside_span _ _ y _ (field_fits validTarget (by decide)) fun w =>
          out (.inr (.inr (.inr (.inr (.inr (wspan_of_inSpan w))))))]
    have dstAfter : readPubkey s' (dataPtr target + IncentiveTarget.receiptProgramOff) =
        readPubkey s₁₃ (dataPtr target + IncentiveTarget.receiptProgramOff) := by
      refine readPubkey_eq_of_mem_eq_outside dstFits tailMem fun y inDst bad => ?_
      rcases bad with w | w | w | w | w | w | w
      iterate 2
        have h1 := inSpan_of_field validTarget (by decide) (wspan_of_inSpan inDst)
        have h2 := inSpan_of_field validCfg (by decide) w
        unfold spansDisjoint at djTC
        unfold inSpan at h1 h2
        omega
      all_goals exact (field_misses_key validTarget (by decide) (by decide) (by decide) w).2 inDst
    have srcAfter : readPubkey s' (dataPtr prop + GovProposal.receiptProgramOff) =
        readPubkey s₁₃ (dataPtr prop + GovProposal.receiptProgramOff) := by
      refine readPubkey_eq_of_mem_eq_outside srcFits tailMem fun y inSrc bad => ?_
      have inProp : inSpan (dataPtr prop) GovProposal.size y :=
        inSpan_of_field validProp (by decide) (wspan_of_inSpan inSrc)
      rcases bad with w | w | w | w | w | w | w
      iterate 2
        have hw := inSpan_of_field validCfg (by decide) w
        unfold spansDisjoint at djCfg
        unfold inSpan at inProp hw
        omega
      all_goals
        have hw := inSpan_of_field validTarget (by decide) w
        unfold spansDisjoint at djTarget
        unfold inSpan at inProp hw
        omega
    have srcCopy : readPubkey s₁₃ (dataPtr prop + GovProposal.receiptProgramOff) =
        readPubkey s₁₂ (dataPtr prop + GovProposal.receiptProgramOff) := by
      refine readPubkey_eq_of_mem_eq_outside srcFits
        (WritesWithin.pubkeyCopy _ _ dstFits s₁₂ () s₁₃ hcopy_4) fun y inSrc inDst => ?_
      have h1 := inSpan_of_field validProp (by decide) (wspan_of_inSpan inSrc)
      have h2 := inSpan_of_field validTarget (by decide) (wspan_of_inSpan inDst)
      unfold spansDisjoint at djTarget
      unfold inSpan at h1 h2
      omega
    have srcEntry : readPubkey s' (dataPtr prop + GovProposal.receiptProgramOff) =
        readPubkey s (dataPtr prop + GovProposal.receiptProgramOff) := by
      refine readPubkey_eq_of_mem_eq_outside srcFits hframe.mem fun y inSrc bad => ?_
      have inProp : inSpan (dataPtr prop) GovProposal.size y :=
        inSpan_of_field validProp (by decide) (wspan_of_inSpan inSrc)
      rcases bad with low | ((((((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
          | w) | w) | w) | w)
      · exact absurd (Nat.le_trans validProp.1 inProp.1) (by omega)
      iterate 5
        have hw := inSpan_of_field validApplied (by decide) w
        unfold spansDisjoint at djApplied
        unfold inSpan at inProp hw
        omega
      iterate 10
        have hw := inSpan_of_field validTarget (by decide) w
        unfold spansDisjoint at djTarget
        unfold inSpan at inProp hw
        omega
      all_goals
        have hw := inSpan_of_field validCfg (by decide) w
        unfold spansDisjoint at djCfg
        unfold inSpan at inProp hw
        omega
    have djFields : spansDisjoint (dataPtr target + IncentiveTarget.receiptProgramOff) 32
        (dataPtr prop + GovProposal.receiptProgramOff) 32 := by
      have hT := (validTarget.field_noWrap (off := IncentiveTarget.receiptProgramOff)
        (w := 32) (by decide)).1
      have hP := (validProp.field_noWrap (off := GovProposal.receiptProgramOff)
        (w := 32) (by decide)).1
      have hTi : IncentiveTarget.receiptProgramOff.toNat + 32 ≤ IncentiveTarget.size.toNat := by decide
      have hPi : GovProposal.receiptProgramOff.toNat + 32 ≤ GovProposal.size.toNat := by decide
      have h32 : (32 : UInt64).toNat = 32 := rfl
      unfold spansDisjoint at djTarget ⊢
      rw [hT, hP, h32]
      omega
    have copied : readPubkey s₁₃ (dataPtr target + IncentiveTarget.receiptProgramOff) =
        readPubkey s₁₂ (dataPtr prop + GovProposal.receiptProgramOff) :=
      (copyPubkeyAt_spec validTarget (by decide) djFields srcFits hcopy_4).1
    exact dstAfter.trans (copied.trans (srcCopy.symm.trans (srcAfter.symm.trans srcEntry)))
  all_goals exact absurd kind hc
private theorem apply_kind :
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 ∧
      (IncentiveConfig.read s (dataPtr cfg)).targetCount.toNat <
        (IncentiveConfig.read s (dataPtr cfg)).maxTargets.toNat ∧
      (IncentiveConfig.read s (dataPtr cfg)).maxTargets.toNat ≤ 1024) ∨
    (GovProposal.read s (dataPtr prop)).actionKind = 1 ∨ (GovProposal.read s (dataPtr prop)).actionKind = 2 := by
  apply_exec
  · exact .inl ⟨hc, UInt64.lt_iff_toNat_lt.mp hreq_24.1, UInt64.le_iff_toNat_le.mp hreq_24.2⟩
  · exact .inr (.inl hc_1)
  · exact .inr (.inr hc_2)
private theorem apply_add (kind : (GovProposal.read s (dataPtr prop)).actionKind = 0) :
    IncentiveConfig.read s' (dataPtr cfg) = { IncentiveConfig.read s (dataPtr cfg) with
      targetCount := (IncentiveConfig.read s (dataPtr cfg)).targetCount + 1
      weightReserve := (IncentiveConfig.read s (dataPtr cfg)).weightReserve +
        (GovProposal.read s (dataPtr prop)).newValue } := by
  apply_exec
  · have kept : IncentiveConfig.read s₁₈ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    have keptReserve : IncentiveConfig.read s₈ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    have reserve := congrArg IncentiveConfig.weightReserve keptReserve
    subst hs₂₀ hs₁₉
    rw [(IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1,
      (IncentiveConfig.read_after_set_targetCount _ _ _ _ validCfg rfl).1, kept]
    exact congrArg (fun r => { IncentiveConfig.read s (dataPtr cfg) with
      targetCount := (IncentiveConfig.read s (dataPtr cfg)).targetCount + 1
      weightReserve := r + (GovProposal.read s (dataPtr prop)).newValue }) reserve
  all_goals exact absurd kind hc
private theorem apply_weight (kind : (GovProposal.read s (dataPtr prop)).actionKind = 1) :
    IncentiveConfig.read s' (dataPtr cfg) = { IncentiveConfig.read s (dataPtr cfg) with
      weightReserve := (IncentiveConfig.read s' (dataPtr cfg)).weightReserve } := by
  apply_exec
  · exact absurd (hc.symm.trans kind) (by decide)
  · have kept : IncentiveConfig.read s₁₁ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    subst hs₁₂
    rw [(IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1, kept]
  · exact absurd kind hc_1
private theorem apply_rate (kind : (GovProposal.read s (dataPtr prop)).actionKind = 2) :
    IncentiveConfig.read s' (dataPtr cfg) = { IncentiveConfig.read s (dataPtr cfg) with
      activeMintBps := effValue (IncentiveConfig.read s (dataPtr cfg)).activeMintBps
        (IncentiveConfig.read s (dataPtr cfg)).pendingMintBps
        (IncentiveConfig.read s (dataPtr cfg)).pendingMintActivateEpoch (currentEpoch s cfg)
      pendingMintBps := (GovProposal.read s (dataPtr prop)).newValue
      pendingMintActivateEpoch := currentEpoch s cfg +
        (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs
      pendingMintPropId := (GovProposal.read s (dataPtr prop)).proposalId } := by
  apply_exec
  · exact absurd (hc.symm.trans kind) (by decide)
  · exact absurd (hc_1.symm.trans kind) (by decide)
  · have kept : IncentiveConfig.read s₇ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    subst hs₁₁ hs₁₀ hs₉ hs₈
    refine (IncentiveConfig.read_after_set_pendingMintPropId _ _ _ _ validCfg rfl).1.trans ?_
    rw [(IncentiveConfig.read_after_set_pendingMintActivateEpoch _ _ _ _ validCfg rfl).1,
      (IncentiveConfig.read_after_set_pendingMintBps _ _ _ _ validCfg rfl).1,
      (IncentiveConfig.read_after_set_activeMintBps _ _ s₇ _ validCfg rfl).1, kept]
    rfl
private theorem apply_weight_reservation (kind : (GovProposal.read s (dataPtr prop)).actionKind = 1) :
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat ≤ BPS_DEN.toNat ∧
    ∃ oldB newB : Nat,
      oldB = (targetWeightBound (IncentiveTarget.read s (dataPtr target)).activeWeight
        (IncentiveTarget.read s (dataPtr target)).pendingWeight
        (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch).toNat ∧
      newB = (if (GovProposal.read s (dataPtr prop)).newValue >
          effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
            (IncentiveTarget.read s (dataPtr target)).pendingWeight
            (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch (currentEpoch s cfg)
        then (GovProposal.read s (dataPtr prop)).newValue
        else effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
          (IncentiveTarget.read s (dataPtr target)).pendingWeight
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch (currentEpoch s cfg)).toNat ∧
      oldB ≤ (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat ∧
      (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat =
        (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat - oldB + newB := by
  apply_exec
  · exact absurd (hc.symm.trans kind) (by decide)
  · have value : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve =
        s₇.readU64 (dataPtr cfg + IncentiveConfig.weightReserveOff) -
          targetWeightBound (s₇.readU64 (dataPtr target + IncentiveTarget.activeWeightOff))
            (s₇.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff))
            (s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff)) +
          (if (GovProposal.read s (dataPtr prop)).newValue >
              effValue (s₇.readU64 (dataPtr target + IncentiveTarget.activeWeightOff))
                (s₇.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff))
                (s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff)) (currentEpoch s cfg)
            then (GovProposal.read s (dataPtr prop)).newValue
            else effValue (s₇.readU64 (dataPtr target + IncentiveTarget.activeWeightOff))
              (s₇.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff))
              (s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff)) (currentEpoch s cfg)) := by
      svm_struct_update
    have kept : (IncentiveConfig.read s₇ (dataPtr cfg)).weightReserve =
        (IncentiveConfig.read s (dataPtr cfg)).weightReserve := by svm_struct_update
    have keptT : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    have sum := MathAuto.toNat_add_eq hadd_3
    rw [MathAuto.toNat_sub_eq hsub] at sum
    rw [show s₇.readU64 (dataPtr target + IncentiveTarget.activeWeightOff) = _ from
        congrArg IncentiveTarget.activeWeight keptT,
      show s₇.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff) = _ from
        congrArg IncentiveTarget.pendingWeight keptT,
      show s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
        congrArg IncentiveTarget.pendingActivateEpoch keptT] at value hreq_24 sum hsub
    dsimp only [GovProposal.read, currentEpoch, IncentiveConfig.read] at value kept ⊢
    constructor
    · rw [value]
      exact UInt64.le_iff_toNat_le.mp hreq_24
    · have equation := (congrArg UInt64.toNat value).trans sum
      rw [kept] at equation
      exact ⟨_, _, rfl, rfl, kept ▸ hsub, equation⟩
  · exact absurd kind hc_1
private theorem apply_cfg : GovStep (IncentiveConfig.read s (dataPtr cfg)) (IncentiveConfig.read s' (dataPtr cfg))
    (IncentiveTarget.read s (dataPtr target)) (GovProposal.read s (dataPtr prop)) (currentEpoch s cfg) := by
  rcases apply_kind hLo hHi h hp h1 h2 h3 geo with ⟨kind, room, top⟩ | kind | kind
  · exact .inr (.inl ⟨kind, room, top, apply_add hLo hHi h hp h1 h2 h3 geo kind⟩)
  · exact .inl ⟨kind, apply_weight hLo hHi h hp h1 h2 h3 geo kind,
      apply_weight_reservation hLo hHi h hp h1 h2 h3 geo kind⟩
  · exact .inr (.inr ⟨kind, apply_rate hLo hHi h hp h1 h2 h3 geo kind⟩)
private theorem apply_target (targeted : (GovProposal.read s (dataPtr prop)).actionKind ≠ 2) :
    (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch =
      currentEpoch s cfg + (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs := by
  apply_exec
  · clear hreq_17 hreq_18 hreq_19 hreq_20 hreq_21 hreq_22 hreq_23
    svm_struct_update
  · clear hreq_17 hreq_18 hreq_19 hreq_20 hreq_21 hkey
    svm_struct_update
  · exact (targeted hc_2).elim
private theorem apply_reweight (kind : (GovProposal.read s (dataPtr prop)).actionKind = 1) :
    (IncentiveTarget.read s' (dataPtr target)).activeWeight =
      effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
        (IncentiveTarget.read s (dataPtr target)).pendingWeight
        (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch (currentEpoch s cfg) ∧
    (IncentiveTarget.read s' (dataPtr target)).pendingWeight = (GovProposal.read s (dataPtr prop)).newValue := by
  apply_exec
  · exact absurd (hc.symm.trans kind) (by decide)
  · clear hreq_17 hreq_18 hreq_19 hreq_20 hreq_21 hkey
    have kept : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (dataPtr target + IncentiveTarget.activeWeightOff) = _ from
        congrArg IncentiveTarget.activeWeight kept,
      show s₇.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff) = _ from
        congrArg IncentiveTarget.pendingWeight kept,
      show s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
        congrArg IncentiveTarget.pendingActivateEpoch kept] at hs₈
    have final : IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s₁₁ (dataPtr target) := by
      svm_struct_update
    rw [final]
    subst hs₁₁ hs₁₀ hs₉ hs₈
    rw [(IncentiveTarget.read_after_set_pendingPropId _ _ _ _ validTarget rfl).1,
      (IncentiveTarget.read_after_set_pendingActivateEpoch _ _ _ _ validTarget rfl).1,
      (IncentiveTarget.read_after_set_pendingWeight _ _ _ _ validTarget rfl).1,
      (IncentiveTarget.read_after_set_activeWeight _ _ s₇ _ validTarget rfl).1, kept]
    exact ⟨rfl, rfl⟩
  · exact absurd kind hc_1
/-- The grace-window rule in machine words, as `ApplyGovProposal` evaluates it. -/
abbrev GraceWord (s : SvmState) (cfg : AccountView) (activate : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  (activate = 0 ∨ activate ≠ currentEpoch s cfg) ∨
    (s.slot - c.genesisSlot) % c.epochLenSlots ≥ submitGraceSlots c.epochLenSlots
/-- Checks of `ApplyGovProposal` behind its second branch: the epoch clock is running, a weight or rate action
    passed the grace-window rule on the slot pair it promotes, and an added target was not a target before. -/
private theorem apply_guard :
    0 < (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 1 →
      GraceWord s cfg (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch) ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 2 →
      GraceWord s cfg (IncentiveConfig.read s (dataPtr cfg)).pendingMintActivateEpoch) := by
  apply_run
  all_goals obtain ⟨validCfg, validApplied, validTarget, _, _, _⟩ := geo
  · have kept : IncentiveTarget.read s₈ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2,
      fun _ => (congrArg IncentiveTarget.magic kept).symm.trans hreq_22,
      fun kind => absurd (hc.symm.trans kind) (by decide),
      fun kind => absurd (hc.symm.trans kind) (by decide)⟩
  · have kept : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
      congrArg IncentiveTarget.pendingActivateEpoch kept] at hreq_23
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2, fun kind => absurd kind hc,
      fun _ => hreq_23, fun kind => absurd (hc_1.symm.trans kind) (by decide)⟩
  · exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2, fun kind => absurd kind hc,
      fun kind => absurd kind hc_1, fun _ => hreq_18⟩
/-- A rate action leaves the target record it was handed untouched. -/
private theorem apply_rate_keeps_target (kind : (GovProposal.read s (dataPtr prop)).actionKind = 2) :
    IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
  apply_exec
  · exact absurd (hc.symm.trans kind) (by decide)
  · exact absurd (hc_1.symm.trans kind) (by decide)
  · svm_struct_update
omit hLo hHi h hp h1 h2 h3 geo
/-- What a successful `ApplyGovProposal` checked in `s` and wrote in `s'`. The replay marker sits at the canonical
    address of `["inca", cfg.key, prop.key]`, so a proposal has exactly one marker per distributor, and an added
    target sits at the canonical address of `["inct", cfg.key, prop.targetKey]`. The handler writes only the
    config, the marker and the target record, so by `WritesOnly.kept` every `EpochPool` and `ReceiptCheckpoint`
    is untouched. A weight change is the timelocked write `Sched.apply` on the target, a new target starts at
    weight zero, and a rate change is the same write on the config (`GovStep`). -/
abbrev Applied (s s' : SvmState) (cfg prop applied target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr prop)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr prop) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧ p.realm = c.govRealm ∧ p.passed = 1 ∧
  (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  p.newValue.toNat ≤ 10_000 ∧ cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64 ∧
  p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat ∧
  AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr prop + GovProposal.targetKeyOff) 32) ∧
  (ApplyGeometry cfg applied target →
    (AppliedProposal.read s' (dataPtr applied)).applied = 1 ∧
    GovStep c (IncentiveConfig.read s' (dataPtr cfg)) (IncentiveTarget.read s (dataPtr target)) p cur ∧
    GovSafe c (IncentiveConfig.read s' (dataPtr cfg)) cur ∧
    (p.actionKind = 0 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      ⟨0, p.newValue, cur + c.activationDelayEpochs⟩) ∧
    (p.actionKind = 1 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      (weightOf (IncentiveTarget.read s (dataPtr target))).apply cur c.activationDelayEpochs p.newValue) ∧
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr applied, AppliedProposal.size),
      (dataPtr target, IncentiveTarget.size)])
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    CpiHandlerFree (handleApplyGovProposal input) ∧ ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      Applied s s' cfg prop applied target progId := by
  refine ⟨by cpi_free, ?_⟩
  have run := h
  unfold handleApplyGovProposal applyDeadlineSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨fresh, one, rate, fits, deadlineFit, deadlineLt, placed⟩ :=
    apply_checks hLo hHi run hparse hcursor hcursor_1 hcursor_2
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2, hreq_8,
    hreq_10, hreq_11, hreq_12, fresh, one, rate, fits, deadlineFit, deadlineLt,
    atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13, placed, fun geo => ?_⟩
  have step := apply_cfg hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo
  refine ⟨apply_marks hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo, step, govStep_safe step one fits rate,
    fun kind => ?_, fun kind => ?_, apply_frame hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo⟩
  · obtain ⟨zero, next⟩ := apply_added hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo kind
    show Sched.mk _ _ _ = Sched.mk _ _ _
    rw [zero, next, apply_target hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo (kind ▸ by decide)]
  · obtain ⟨active, pending⟩ := apply_reweight hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo kind
    show Sched.mk _ _ _ = Sched.mk _ _ _
    rw [active, pending, apply_target hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo (kind ▸ by decide)]
    rfl
end Apply

theorem incentives_applyGov_before_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧
      nextCursor applied s = .ok target s ∧
      s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
        ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
          (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3,
    hApplied⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  rcases hApplied with ⟨-, -, -, -, -, -, -, -, deadlineFit, deadlineLt, -, -, -⟩
  exact ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, deadlineLt⟩
/-- The machine-word grace rule is the natural-number `GraceRule` at the handler's current epoch. -/
theorem graceWord_rule {s : SvmState} {cfg : AccountView} {x : Sched}
    (started : (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat)
    (word : GraceWord s cfg x.activate) :
    (currentEpoch s cfg).toNat = (s.slot.toNat - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat) /
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    GraceRule x (currentEpoch s cfg) s.slot.toNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  refine ⟨by rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started], ?_⟩
  rcases word with (none | other) | closed
  · exact .inl none
  · exact .inr (.inl other)
  · refine .inr (.inr ?_)
    rw [ge_iff_le, UInt64.le_iff_toNat_le, submitGraceSlots_toNat, UInt64.toNat_mod,
      MathAuto.toNat_sub_eq started] at closed
    exact closed
/-- No open submission epoch is rewritten by governance, directly over the compiled `ApplyGovProposal`.
    Take any started epoch `e ≤ currentEpoch` that still accepts `SubmitReceipt` at the slot of the call
    (`nowSlot < claimOpenSlot(e)`). By `open_submission_epochs` that is the current epoch, or the previous one
    during its grace window. After the call, the mint rate in force at `e` and the weight in force at `e` of the
    target record are exactly what they were before the call, for every action kind. An `AddTarget` writes a
    record that was not a target before (`magic = 0`), so no receipt could be scored against it.
    Epochs after the current one have no pool yet (`InitEpochPool` needs `epoch = currentEpoch`), so no epoch
    that can take a submission ever has its `effValue` weight or rate changed by this instruction. -/
theorem incentives_no_open_epoch_rewrite (input : Ptr) (s s' : SvmState) (hLo : 249 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        let c := IncentiveConfig.read s (dataPtr cfg)
        let kind := (GovProposal.read s (dataPtr prop)).actionKind
        (kind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
        ∀ e : UInt64, e.toNat ≤ (currentEpoch s cfg).toNat →
          s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat →
          (currentEpoch s cfg).toNat ≤ e.toNat + 1 ∧
          effValue (IncentiveConfig.read s' (dataPtr cfg)).activeMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch e =
            effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch e ∧
          (kind ≠ 0 → effValue (IncentiveTarget.read s' (dataPtr target)).activeWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch e =
            effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
              (IncentiveTarget.read s (dataPtr target)).pendingWeight
              (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch e)) := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, one, -, fits,
    -, -, -, -, post⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, fun geo => ?_⟩
  obtain ⟨-, step, -, -, reweigh, -⟩ := post geo
  obtain ⟨pos, started, fresh, weightRule, rateRule⟩ := apply_guard hLo hHi h hp h1 h2 h3 geo
  refine ⟨fresh, fun e past open_ => ⟨?_, ?_, fun targeted => ?_⟩⟩
  · rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started]
    exact (open_submission_epochs pos started open_).1
  · rcases step with ⟨-, same, -⟩ | ⟨-, -, -, same⟩ | ⟨kind, same⟩
    · rw [same]
    · rw [same]
    · obtain ⟨current, rule⟩ :=
        graceWord_rule (x := rateOf (IncentiveConfig.read s (dataPtr cfg))) started (rateRule kind)
      rw [same]
      exact Sched.apply_keeps_open_epoch one fits pos started current past open_ rule
  · rcases apply_kind hLo hHi h hp h1 h2 h3 geo with ⟨kind, -, -⟩ | kind | kind
    · exact absurd kind targeted
    · obtain ⟨current, rule⟩ := graceWord_rule (x := weightOf (IncentiveTarget.read s (dataPtr target))) started
        (weightRule kind)
      have moved := reweigh kind
      exact (congrArg (Sched.inForce · e) moved).trans
        (Sched.apply_keeps_open_epoch one fits pos started current past open_ rule)
    · rw [apply_rate_keeps_target hLo hHi h hp h1 h2 h3 geo kind]
/-- A nonzero `forfeitPrev` needs a sixth account that signed and whose key is the receipt owner at `ownerKey`. -/
abbrev ForfeitSigned (s : SvmState) (receipt : AccountView) (ownerKey : Ptr) (forfeitPrev : UInt8) : Prop :=
  forfeitPrev ≠ 0 → ∃ owner, nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr owner) = readPubkey s ownerKey
@[svm_symexec_rule]
theorem step_checkForfeit {β : Type} {n : UInt64} {receipt : AccountView} {ownerKey : Ptr} {forfeitPrev : UInt8}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (h : (checkForfeit n receipt ownerKey forfeitPrev >>= f) s = .ok r t) :
    ForfeitSigned s receipt ownerKey forfeitPrev ∧ f () s = .ok r t := by
  obtain ⟨u, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  unfold checkForfeit at run
  svm_symexec +split run
  all_goals cases hpost
  · exact ⟨fun _ => ⟨owner, hcursor, hreq_1, hreq_2⟩, rest⟩
  · exact ⟨fun live => (hc live).elim, rest⟩
/-- Score credited for `dt` uncounted slots: `floor(shares * dt / epochLen)`. -/
def receiptScoreNat (shares dt epochLen : Nat) : Nat := shares * dt / epochLen
/-- Once the watermark has advanced to `max(min(now, epochEnd), counted)`, a resubmission at the same slot
    finds zero uncounted slots, whatever the receipt start and epoch start. -/
theorem uncountedSlots_resubmit (start epochStart counted now epochEnd req : UInt64) :
    uncountedSlots start epochStart (maxU64 (minU64 now epochEnd) counted) now epochEnd req = 0 := by
  unfold uncountedSlots
  dsimp only
  split
  all_goals
    split
    · rename_i more
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at more
      simp only [maxU64_toNat, minU64_toNat] at more
      omega
    · rfl
/-- Queued shares are excluded: the scored share count is `shares - pendingWithdrawShares`, floored at zero. -/
theorem activeShares_toNat (shares pending : UInt64) :
    (activeShares shares pending).toNat = shares.toNat - pending.toNat := by
  unfold activeShares
  split
  · rename_i more
    exact MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp more))
  · rename_i less
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, Nat.not_lt] at less
    exact (Nat.sub_eq_zero_of_le less).symm
/-- Counted slots never reach past `min(now, epochEnd)`, and once a withdrawal was requested before the epoch
    ended (`req ≠ 0`, `req < epochEnd`) they never reach past the request slot. -/
theorem uncountedSlots_clipped (start epochStart counted now epochEnd req : UInt64) :
    (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
    (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      req.toNat - max (max start.toNat epochStart.toNat) counted.toNat) := by
  unfold uncountedSlots
  dsimp only
  split
  all_goals split
  all_goals rename_i clip more
  · rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at more
    rw [MathAuto.toNat_sub_eq (Nat.le_of_lt more)]
    simp only [maxU64_toNat, minU64_toNat] at more ⊢
    exact ⟨by omega, fun _ _ => by omega⟩
  · exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  · rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at more
    rw [MathAuto.toNat_sub_eq (Nat.le_of_lt more)]
    simp only [maxU64_toNat, minU64_toNat] at more ⊢
    exact ⟨by omega, fun live late => (clip (Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr live, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr late)⟩)).elim⟩
  · exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
/-- No pool or checkpoint is touched by frame: an `EpochPool` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.pool_kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e : Ptr} (valid : SpanValid e EpochPool.size) (apart : ∀ w ∈ written, spansDisjoint e EpochPool.size w.1 w.2) :
    EpochPool.read s' e = EpochPool.read s e :=
  EpochPool.read_congr valid (only.kept valid apart)
/-- A `ReceiptCheckpoint` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.checkpoint_kept {s s' : SvmState} {written : List (Ptr × UInt64)}
    (only : WritesOnly s s' written) {e : Ptr} (valid : SpanValid e ReceiptCheckpoint.size)
    (apart : ∀ w ∈ written, spansDisjoint e ReceiptCheckpoint.size w.1 w.2) :
    ReceiptCheckpoint.read s' e = ReceiptCheckpoint.read s e :=
  ReceiptCheckpoint.read_congr valid (only.kept valid apart)
/-- No fake receipt: what `SubmitReceipt` checked of the target and of the external receipt. The target is a
    program-owned record at the canonical address of `["inct", cfg.key, targetKey]`. The receipt is owned by the
    target's receipt program, has the exact size and live magic of its layout (so an uninitialized or closed
    receipt is rejected), and names the target's vault or pool key. -/
abbrev ReceiptGenuine (s : SvmState) (cfg target receipt : AccountView) (progId : Ptr) : Prop :=
  let t := IncentiveTarget.read s (dataPtr target)
  readPubkey s (ownerPtr target) = readPubkey s progId ∧ t.magic = INC_TARGET_MAGIC ∧
  t.cfg = readPubkey s (keyPtr cfg) ∧
  AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg) (dataPtr target + IncentiveTarget.targetKeyOff) 32 ∧
  readPubkey s (ownerPtr receipt) = t.receiptProgram ∧
  s.readU64 (receipt + ABI.accDataLenOffset) = (if t.targetKind = 0 then 152 else 136) ∧
  s.readU32 (dataPtr receipt + 0) = (if t.targetKind = 0 then VAULT_RECEIPT_MAGIC else INS_RECEIPT_MAGIC) ∧
  readPubkey s (dataPtr receipt + if t.targetKind = 0 then 8 else 16) = t.targetKey
/-- What `SubmitReceipt` checked of an already initialized checkpoint: it belongs to this config, receipt and
    target, its epoch never moves backwards, it is unclaimed when it stays in its epoch, and moving it to a newer
    epoch with an unclaimed nonzero score needs `forfeitPrev = 1`. -/
abbrev CheckpointBound (s : SvmState) (cfg target pool chk receipt : AccountView) (forfeitPrev : UInt8) : Prop :=
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  k.magic ≠ 0 → k.magic = INC_CHK_MAGIC ∧ k.cfg = readPubkey s (keyPtr cfg) ∧
    k.receiptKey = readPubkey s (keyPtr receipt) ∧ k.target = readPubkey s (keyPtr target) ∧
    k.lastEpoch.toNat ≤ p.epoch.toNat ∧ (k.lastEpoch = p.epoch → k.hasClaimed = 0) ∧
    (k.lastEpoch ≠ p.epoch → k.hasClaimed = 1 ∨ k.epochScore = 0 ∨ forfeitPrev = 1)
/-- Copy readback with an independently framed source key and a tail that misses both keys. -/
private theorem copied_key_preserved_source {W : Ptr → Prop} {s t u s' : SvmState}
    {base size off src : Ptr} (valid : SpanValid base size) (fit : off.toNat + 32 ≤ size.toNat)
    (apart : spansDisjoint (base + off) 32 src 32) (srcFit : src.toNat + 32 ≤ 2 ^ 64)
    (source : readPubkey s' src = readPubkey s src)
    (copy : pubkeyCopy (base + off) src t = .ok () u)
    (after : ∀ x, ¬ W x → s'.mem x = u.mem x)
    (miss : ∀ x, W x → ¬ inSpan (base + off) 32 x ∧ ¬ inSpan src 32 x) :
    readPubkey s' (base + off) = readPubkey s src := by
  have addr := (valid.field_noWrap (off := off) (w := 32) fit).1
  have dstFit : (base + off).toNat + 32 ≤ 2 ^ 64 := by
    rw [addr]
    have room := valid.2
    omega
  have dst := readPubkey_eq_of_mem_eq_outside dstFit after fun x hit w => (miss x w).1 hit
  have srcAfter := readPubkey_eq_of_mem_eq_outside srcFit after fun x hit w => (miss x w).2 hit
  have srcCopy : readPubkey u src = readPubkey t src :=
    readPubkey_eq_of_mem_eq_outside srcFit (WritesWithin.pubkeyCopy _ _ dstFit t () u copy)
      fun x inSrc inDst => by
        unfold spansDisjoint at apart
        unfold inSpan at inSrc inDst
        omega
  exact dst.trans ((copyPubkeyAt_spec valid fit apart srcFit copy).1.trans
    (srcCopy.symm.trans (srcAfter.symm.trans source)))

/-- What a successful `SubmitReceipt` read in `s` and wrote in `s'`. `prevCounted` is the watermark in force
    (zero for a fresh checkpoint) and `epochEnd` the first slot after the pool's epoch. The checkpoint sits at the
    canonical address of `["incc", cfg.key, receipt.key]`, so a receipt has exactly one checkpoint per
    distributor, and the submission ran strictly before `claimOpenSlot` of the pool's epoch. The credited score
    uses only the shares not queued for withdrawal and the slots clipped by `uncountedSlots`. A positive score
    advances the watermark past every credited slot. Zero score preserves the watermark and both score ledgers
    relative to the checkpoint's epoch-adjusted previous score. -/
abbrev Submitted (s s' : SvmState) (cfg target pool chk receipt : AccountView) (progId : Ptr) (forfeitPrev : UInt8) :
    Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let t := IncentiveTarget.read s (dataPtr target)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
  let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
  let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
    (s.readU64 (dataPtr receipt + 88))
  let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
    (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
  let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
  let prevScore := if k.magic = 0 ∨ k.lastEpoch < p.epoch then 0 else k.epochScore
  ReceiptGenuine s cfg target receipt progId ∧ p.cfg = readPubkey s (keyPtr cfg) ∧
  p.target = readPubkey s (keyPtr target) ∧ p.epochMintCap.toNat > 0 ∧
  s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ∧
  AtCanonicalPda s chk progId TAG_INC_CHK (keyPtr cfg) (keyPtr receipt) 32 ∧
  CheckpointBound s cfg target pool chk receipt forfeitPrev ∧
  ForfeitSigned s receipt (dataPtr receipt + if t.targetKind = 0 then 40 else 48) forfeitPrev ∧
  (SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch = p.epoch ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot =
      (if delta > 0 then maxU64 (minU64 s.slot (epochStart + c.epochLenSlots)) prevCounted else prevCounted) ∧
    prevCounted.toNat ≤ (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot.toNat ∧
    (EpochPool.read s' (dataPtr pool)).totalScore.toNat = p.totalScore.toNat +
      receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat ∧
    ((delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = prevScore ∧
      (EpochPool.read s' (dataPtr pool)).totalScore = p.totalScore) ∧
    (delta > 0 → ∀ start later req : UInt64,
      uncountedSlots start later (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot
        s.slot (epochStart + c.epochLenSlots) req = 0)) ∧
    (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target)))
/-- Every successful submission authenticates account five against the live receipt's stored owner. -/
theorem submitReceipt_requires_owner_signer (input : Ptr) (s s' : SvmState)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt owner,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ n ≥ 6 ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      nextCursor receipt s = .ok owner s ∧
      s.readU8 owner = 255 ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (keyPtr owner) = readPubkey s
        (dataPtr receipt + if (IncentiveTarget.read s (dataPtr target)).targetKind = 0 then 40 else 48) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized at h
  simp only [bind_assoc, pure_bind] at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, _, hparse, hreq_20, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, ?_, hreq_21, hreq_22⟩
  unfold AccountView.requireNonDup at hrequireNonDup_5
  svm_symexec hrequireNonDup_5
  assumption

theorem incentives_submitReceipt_readonly_and_anti_double_count (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧
      nextCursor chk s = .ok receipt s ∧
      Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1)) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc, pure_bind] at h
  svm_symexec h
  have placed := atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_23
  have canonical := atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_24
  clear hderivePda hderivePda_1
  simp only [hF₂.slotEq, hF₁.slotEq] at *
  have early := UInt64.lt_iff_toNat_lt.mp hreq_26
  rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
    MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at early
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    ⟨hreq_4, hreq_6, hkey, placed, hreq_14, hreq_16, hreq_17, hreq_18⟩,
    hkey_1, hkey_2, UInt64.lt_iff_toNat_lt.mp hreq_30,
    early, canonical, fun live => ?_,
    (fun _ => ⟨owner, hcursor_4, hreq_21, hreq_22⟩), fun validChk validPool disjoint => ?_⟩
  · obtain ⟨⟨sameCfg, sameReceipt⟩, sameTarget⟩ := hreq_19.resolve_left live
    obtain ⟨magic, order⟩ := hreq_27.resolve_left live
    refine ⟨magic, sameCfg, sameReceipt, sameTarget, UInt64.le_iff_toNat_le.mp order, fun same => ?_, fun moved => ?_⟩
    · rcases hreq_29 with (fresh | before) | unclaimed
      · exact (live fresh).elim
      · exact (Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp before) (congrArg UInt64.toNat same)).elim
      · exact unclaimed
    · rcases hreq_28 with (((fresh | same) | claimed) | empty) | forfeit
      · exact (live fresh).elim
      · exact (moved same).elim
      · exact .inl claimed
      · exact .inr (.inl empty)
      · exact .inr (.inr forfeit)
  have frame : WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] := by
    intro x high outside
    refine hframe.mem x fun bad => ?_
    rcases bad with low | (((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    iterate 9 exact outside_field outside (.head _) validChk (by decide) w
    exact outside_field outside (.tail _ (.head _)) validPool (by decide) w
  have boundTarget : AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target) := by
    intro above fromChk fromPool
    have srcFits : (keyPtr target).toNat + 32 ≤ 2 ^ 64 := Nat.le_of_lt above.2
    have dstApart : spansDisjoint (dataPtr chk + ReceiptCheckpoint.targetOff) 32 (keyPtr target) 32 := by
      have addr := (validChk.field_noWrap (off := ReceiptCheckpoint.targetOff) (w := 32) (by decide)).1
      unfold spansDisjoint at fromChk ⊢
      rw [addr]
      change (dataPtr chk).toNat + 160 ≤ (keyPtr target).toNat ∨
        (keyPtr target).toNat + 32 ≤ (dataPtr chk).toNat at fromChk
      change (dataPtr chk).toNat + 40 + 32 ≤ (keyPtr target).toNat ∨
        (keyPtr target).toNat + 32 ≤ (dataPtr chk).toNat + 40
      omega
    have source : readPubkey s' (keyPtr target) = readPubkey s (keyPtr target) := by
      apply readPubkey_eq_of_memEqRange srcFits
      intro x hit
      apply frame.kept (show SpanValid (keyPtr target) 32 from above) _ x hit
      intro w member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact spansDisjoint_symm fromChk
      · exact spansDisjoint_symm fromPool
    let tailWrites := fun x => x.toNat < STACK_MEM_HI.toNat ∨
      SymExec.WSpan (dataPtr chk + ReceiptCheckpoint.receiptKeyOff) 32 x ∨
      SymExec.WSpan (dataPtr chk + ReceiptCheckpoint.ownerOff) 32 x ∨
      SymExec.WSpan (dataPtr chk + ReceiptCheckpoint.lastEpochOff) 8 x ∨
      SymExec.WSpan (dataPtr chk + ReceiptCheckpoint.lastCountedSlotOff) 8 x ∨
      SymExec.WSpan (dataPtr chk + ReceiptCheckpoint.epochScoreOff) 8 x ∨
      SymExec.WSpan (dataPtr pool + EpochPool.totalScoreOff) 8 x
    have top₄ : s₄.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_trans hF₄.spLe (Nat.le_trans hF₃.spLe (Nat.le_trans hF₂.spLe (Nat.le_trans hF₁.spLe hHi)))
    have top₆ : s₆.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hs₆, hs₅]
      exact top₄
    have top₈ := Nat.le_trans hF₈.spLe (Nat.le_trans hF₇.spLe top₆)
    have top₉ := Nat.le_trans hF₉.spLe top₈
    have after : ∀ x, ¬ tailWrites x → s'.mem x = s₈.mem x := by
      intro x outside
      simp only [tailWrites, not_or] at outside
      obtain ⟨low, receiptKey, owner, epoch, counted, score, total⟩ := outside
      rw [hs₁₄, mem_writeU64_outside_span _ (dataPtr pool + EpochPool.totalScoreOff) x _
          (field_fits validPool (by decide)) (fun w => total (wspan_of_inSpan w)),
        hs₁₃, mem_writeU64_outside_span _ (dataPtr chk + ReceiptCheckpoint.epochScoreOff) x _
          (field_fits validChk (by decide)) (fun w => score (wspan_of_inSpan w)),
        hs₁₂, mem_writeU64_outside_span _ (dataPtr chk + ReceiptCheckpoint.lastCountedSlotOff) x _
          (field_fits validChk (by decide)) (fun w => counted (wspan_of_inSpan w)),
        hs₁₁, mem_writeU64_outside_span _ (dataPtr chk + ReceiptCheckpoint.lastEpochOff) x _
          (field_fits validChk (by decide)) (fun w => epoch (wspan_of_inSpan w))]
      exact (hF₁₀.mem x (by
        intro bad
        rcases bad with stack | write
        · omega
        · exact owner write)).trans (hF₉.mem x (by
          intro bad
          rcases bad with stack | write
          · omega
          · exact receiptKey write))
    apply copied_key_preserved_source validChk (by decide) dstApart srcFits source hcopy_1 after
    intro x write
    rcases write with low | receiptKey | owner | epoch | counted | score | total
    · have dst := (validChk.field_noWrap (off := ReceiptCheckpoint.targetOff) (w := 32) (by decide)).1
      constructor
      · intro hit
        unfold inSpan at hit
        rw [dst] at hit
        have lower := validChk.1
        omega
      · intro hit
        unfold inSpan at hit
        have lower := above.1
        omega
    · have location := inSpan_of_field validChk (off := ReceiptCheckpoint.receiptKeyOff) (by decide) receiptKey
      refine ⟨(field_misses_key validChk (off := ReceiptCheckpoint.targetOff)
        (by decide) (by decide) (by decide) receiptKey).2, ?_⟩
      intro hit
      unfold spansDisjoint at fromChk
      unfold inSpan at location hit
      omega
    · have location := inSpan_of_field validChk (off := ReceiptCheckpoint.ownerOff) (by decide) owner
      refine ⟨(field_misses_key validChk (off := ReceiptCheckpoint.targetOff)
        (by decide) (by decide) (by decide) owner).2, ?_⟩
      intro hit
      unfold spansDisjoint at fromChk
      unfold inSpan at location hit
      omega
    · have location := inSpan_of_field validChk (off := ReceiptCheckpoint.lastEpochOff) (by decide) epoch
      refine ⟨(field_misses_key validChk (off := ReceiptCheckpoint.targetOff)
        (by decide) (by decide) (by decide) epoch).2, ?_⟩
      intro hit
      unfold spansDisjoint at fromChk
      unfold inSpan at location hit
      omega
    · have location := inSpan_of_field validChk (off := ReceiptCheckpoint.lastCountedSlotOff) (by decide) counted
      refine ⟨(field_misses_key validChk (off := ReceiptCheckpoint.targetOff)
        (by decide) (by decide) (by decide) counted).2, ?_⟩
      intro hit
      unfold spansDisjoint at fromChk
      unfold inSpan at location hit
      omega
    · have location := inSpan_of_field validChk (off := ReceiptCheckpoint.epochScoreOff) (by decide) score
      refine ⟨(field_misses_key validChk (off := ReceiptCheckpoint.targetOff)
        (by decide) (by decide) (by decide) score).2, ?_⟩
      intro hit
      unfold spansDisjoint at fromChk
      unfold inSpan at location hit
      omega
    · have location := inSpan_of_field validPool (by decide) total
      constructor
      · intro hit
        have inChk := inSpan_of_field validChk (by decide) (wspan_of_inSpan hit)
        unfold spansDisjoint at disjoint
        unfold inSpan at location inChk
        omega
      · intro hit
        unfold spansDisjoint at fromPool
        unfold inSpan at location hit
        omega
  simp only [beq_iff_eq] at hs₁₂
  generalize mark : (if delta > 0 then maxU64 _ _ else _) = watermark at hs₁₂
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs₁₃
  generalize scoreMark : (if s.readU32 (dataPtr chk + ReceiptCheckpoint.magicOff) = 0 ∨
    s.readU64 (dataPtr chk + ReceiptCheckpoint.lastEpochOff) <
      s.readU64 (dataPtr pool + EpochPool.epochOff) then (0 : UInt64)
    else s.readU64 (dataPtr chk + ReceiptCheckpoint.epochScoreOff)) = previousScore at hs₁₃
  revert hmulDiv_2 hadd_4
  clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13 hreq_14
    hreq_15 hreq_16 hreq_17 hreq_18 hreq_19 hreq_23 hreq_24 hreq_25 hreq_26 hreq_27 hreq_28 hreq_29 hkey hkey_1 hkey_2
    hparse hcursor hcursor_1 hcursor_2 hcursor_3 hmul hadd hadd_1 hadd_2 hadd_3 early canonical placed hmulDiv
    hmulDiv_1
  have epoch : (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch =
      s.readU64 (dataPtr pool + EpochPool.epochOff) := by svm_struct_update
  have counted : (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = watermark := by svm_struct_update
  have total : (EpochPool.read s' (dataPtr pool)).totalScore =
      (EpochPool.read s (dataPtr pool)).totalScore + delta := by svm_struct_update
  have checkpointScore : (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = previousScore + delta := by
    svm_struct_update
  intro fits score
  rw [counted, total, ← mark]
  dsimp +instances only [IncentiveConfig.read, IncentiveTarget.read, EpochPool.read,
    ReceiptCheckpoint.read, receiptScoreNat] at checkpointScore ⊢
  rw [MathAuto.toNat_add_eq fits, score]
  have positive : delta > 0 ↔ delta.toNat > 0 := UInt64.lt_iff_toNat_lt
  simp only [positive, score]
  refine ⟨frame, epoch, True.intro, ?_, True.intro, ⟨?_, ?_⟩, boundTarget⟩
  · by_cases pos : delta.toNat > 0
    · rw [score] at pos
      rw [ite_eq_left pos, maxU64_toNat]
      exact Nat.le_max_right ..
    · rw [score] at pos
      rw [ite_eq_right pos]
      exact Nat.le_refl _
  · intro zero
    have empty : delta = 0 := UInt64.toNat_inj.mp (score.trans zero)
    rw [checkpointScore, empty, UInt64.add_zero, ← scoreMark]
    exact ⟨rfl, UInt64.add_zero _⟩
  · intro pos
    simp only [ite_eq_left pos]
    exact fun _ _ _ => uncountedSlots_resubmit ..
/-- A successful zero-score submission retains the previous watermark, including zero for a fresh checkpoint.
    The checked score increment is the natural-number `delta` below. -/
theorem submitReceipt_zero_delta_preserves_watermark (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      let c := IncentiveConfig.read s (dataPtr cfg)
      let t := IncentiveTarget.read s (dataPtr target)
      let p := EpochPool.read s (dataPtr pool)
      let k := ReceiptCheckpoint.read s (dataPtr chk)
      let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
      let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
      let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
        (s.readU64 (dataPtr receipt + 88))
      let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
        (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
      let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
      SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
      delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = prevCounted := by
  obtain ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, ?_⟩
  dsimp only
  intro validChk validPool apart zero
  obtain ⟨_, _, watermark, _⟩ := info.2.2.2.2.2.2.2.2 validChk validPool apart
  simpa only [zero, Nat.lt_irrefl, ite_false] using watermark

/-- What a successful `InitEpochPool` wrote: the pool cap is this target's share
    `targetCap = floor(epochBudget * targetWeight / 10_000)` of the effective emission of the pool's epoch (not the
    whole epoch budget), within the birth-frozen schedule, and nothing is minted yet. The pool's epoch is the
    current epoch, so the cap uses the rate in force while that epoch runs, which no governance write changes
    (`effValue_timelocked`), and a past epoch can never be opened later at a different rate. The pool sits at the
    canonical address of
    `["incp", target.key, epoch]`, so each target has exactly one pool per epoch. -/
abbrev PoolOpened (s s' : SvmState) (cfg target pool : AccountView) (ix progId : Ptr) : Prop :=
  let epoch := s.readU64 (ix + 1)
  let c := IncentiveConfig.read s (dataPtr cfg)
  let bps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch epoch
  let t := IncentiveTarget.read s (dataPtr target)
  let weight := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch
  let base := baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat epoch.toNat
  bps.toNat ≤ 10_000 ∧ base ≤ c.terminalEpochMint.toNat ∧ epoch = currentEpoch s cfg ∧
  AtCanonicalPda s pool progId TAG_INC_POOL (keyPtr target) (ix + 1) 8 ∧
  (SpanValid (dataPtr pool) EpochPool.size →
    (EpochPool.read s' (dataPtr pool)).totalMinted = 0 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat =
      base * bps.toNat / 10_000 * weight.toNat / 10_000 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat ≤ base ∧
    (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (EpochPool.read s' (dataPtr pool)).target = readPubkey s (keyPtr target)))
theorem incentives_initEpochPool_cap_within_schedule (input : Ptr) (s s' : SvmState)
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      PoolOpened s s' cfg target pool ix.ptr progId := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have rate : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_14.2
  have weight : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_15
  rw [baseEpochMint_toNat _ _ _ _ (UInt64.le_iff_toNat_le.mp hreq_14.1),
    show IncentivesModule.BPS_DEN.toNat = 10_000 from rfl] at hmulDiv_2
  have canonical := atCanonicalPda (len := 8) hF₁ hHi hderivePda hreq_10
  clear hderivePda
  rw [hF₁.slotEq] at hreq_13
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1,
    rate, Nat.min_le_left .., hreq_13, canonical, fun validPool => ?_⟩
  clear canonical
  have minted : (EpochPool.read s' (dataPtr pool)).totalMinted = 0 := by svm_struct_update
  have capEq : (EpochPool.read s' (dataPtr pool)).epochMintCap = targetCap := by svm_struct_update
  have budgetBound : epochBudget.toNat ≤
      baseEpochMintNat (IncentiveConfig.read s (dataPtr v.2.1)).initEpochMint.toNat
        (IncentiveConfig.read s (dataPtr v.2.1)).rampStep.toNat
        (IncentiveConfig.read s (dataPtr v.2.1)).terminalEpochMint.toNat
        (s.readU64 (v.2.2.1.ptr + 1)).toNat := by
    rw [hmulDiv_2]
    exact Nat.div_le_of_le_mul (Nat.mul_comm 10_000 _ ▸ Nat.mul_le_mul_left _ rate)
  have targetBound : targetCap.toNat ≤ epochBudget.toNat := by
    rw [hmulDiv_2_1]
    exact Nat.div_le_of_le_mul (Nat.mul_comm 10_000 _ ▸ Nat.mul_le_mul_left _ weight)
  refine ⟨minted, ?_, ?_, ?_⟩
  · rw [capEq, hmulDiv_2_1, hmulDiv_2]
    rfl
  · rw [capEq]
    exact Nat.le_trans targetBound budgetBound
  · intro above apart
    apply copied_key_at_entry validPool (by decide) apart above hHi hframe
    · intro x w
      rcases w with ((((((w | w) | w) | w) | w) | w) | w)
      all_goals exact inSpan_of_field validPool (by decide) w
    · exact hcopy_1
/-- Freeze before claim. A successful `SubmitReceipt` ran strictly before `claimOpenSlot` of its pool's epoch and
    a successful `ClaimEpoch` ran at or after it. For one schedule and epoch every accepted submission therefore
    precedes every claim: the target's `totalScore` cannot grow once claims are open, so all claimants of that
    target's pool share one per-target score denominator (other targets' pools have their own).
    The grace window `epochLen / 2` is at least one slot and shorter than an epoch once `epochLen ≥ 2`. -/
theorem incentives_submit_claim_disjoint_windows (input input' : Ptr) (s s' t t' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hLo' : 49 ≤ t.stackSp.toNat)
    (hHi' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (submit : handleSubmitReceipt input s = .ok () s')
    (claim : handleClaimEpoch input' t = .ok () t') :
    ∃ n cfg ix progId target pool n' cfg' ix' progId' pool', parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      parseIxOnly input' t = .ok (n', cfg', ix', progId') t ∧ nextCursor cfg' t = .ok pool' t ∧
      let c := IncentiveConfig.read s (dataPtr cfg)
      let c' := IncentiveConfig.read t (dataPtr cfg')
      let e := (EpochPool.read s (dataPtr pool)).epoch
      let e' := (EpochPool.read t (dataPtr pool')).epoch
      s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat ∧
      claimOpenSlotNat c'.genesisSlot.toNat c'.epochLenSlots.toNat e'.toNat ≤ t.slot.toNat ∧
      (c'.genesisSlot = c.genesisSlot → c'.epochLenSlots = c.epochLenSlots → e' = e → s.slot.toNat < t.slot.toNat) ∧
      (2 ≤ c.epochLenSlots.toNat → 1 ≤ c.epochLenSlots.toNat / 2 ∧ c.epochLenSlots.toNat / 2 < c.epochLenSlots.toNat ∧
        (submitGraceSlots c.epochLenSlots).toNat = c.epochLenSlots.toNat / 2) := by
  obtain ⟨n, cfg, ix, progId, target, pool, _, _, hp, h1, h2, _, _, _, _, _, _, early, _⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi submit
  obtain ⟨n', cfg', ix', progId', pool', _, _, _, _, hp', h1', _, _, _, _, _, _, _, _, _, _, late, _⟩ :=
    incentives_claimEpoch_strictly_bounded input' t t' hLo' hHi' claim
  refine ⟨n, cfg, ix, progId, target, pool, n', cfg', ix', progId', pool', hp, h1, h2, hp', h1', early, late,
    fun genesis len epoch => ?_, fun two => ⟨by omega, by omega, submitGraceSlots_toNat _⟩⟩
  rw [genesis, len, epoch] at late
  exact Nat.lt_of_lt_of_le early late
/-- What a successful `InitIncentives` wrote: an empty target set, a target bound within `1 ..= 1024`, a delay of
    at least one epoch, epochs of at least two slots, the full emission rate and no pending rate. -/
abbrev Born (s' : SvmState) (cfg : AccountView) : Prop :=
  let c := IncentiveConfig.read s' (dataPtr cfg)
  c.targetCount = 0 ∧ 1 ≤ c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  c.activeMintBps = 10_000 ∧ 2 ≤ c.epochLenSlots.toNat ∧ c.pendingMintActivateEpoch = 0 ∧
  c.pendingMintBps = 0 ∧ c.weightReserve = 0
theorem incentives_init_birth_bounds (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      (SpanValid (dataPtr cfg) IncentiveConfig.size → Born s' cfg) := by
  unfold handleInitIncentives checkRec checkSplMint at h
  simp only [bind_assoc] at h
  svm_symexec h
  have len := UInt64.le_iff_toNat_le.mp hreq_11.1
  have delay := UInt64.le_iff_toNat_le.mp hreq_11.2
  have low := UInt64.le_iff_toNat_le.mp hreq_12.1
  have top := UInt64.le_iff_toNat_le.mp hreq_12.2
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hparse, fun _ => ?_⟩
  revert len delay low top
  clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13 hreq_14
    hparse hcursor hcursor_1 hrequireNonDup hrequireNonDup_1 hrequireNonDup_2 htokProg hderivePda
  have count : (IncentiveConfig.read s' (dataPtr v.2.1)).targetCount = 0 := by svm_struct_update
  have most : (IncentiveConfig.read s' (dataPtr v.2.1)).maxTargets = s.readU64 (v.2.2.1.ptr + 41) := by
    svm_struct_update
  have wait : (IncentiveConfig.read s' (dataPtr v.2.1)).activationDelayEpochs = s.readU64 (v.2.2.1.ptr + 33) := by
    svm_struct_update
  have rate : (IncentiveConfig.read s' (dataPtr v.2.1)).activeMintBps = 10_000 := by svm_struct_update
  have span : (IncentiveConfig.read s' (dataPtr v.2.1)).epochLenSlots = s.readU64 (v.2.2.1.ptr + 25) := by
    svm_struct_update
  have idle : (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintActivateEpoch = 0 := by svm_struct_update
  have none : (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintBps = 0 := by svm_struct_update
  have reserve : (IncentiveConfig.read s' (dataPtr v.2.1)).weightReserve = 0 := by svm_struct_update
  intro len delay low top
  rw [Born, most, wait, span]
  exact ⟨count, low, top, delay, rate, len, idle, none, reserve⟩
/-- The receipt offsets read by `SubmitReceipt` are the live `PvReceipt` and `InsReceipt` layouts, including the
    queued-withdrawal fields at `88` and `112`, and neither live magic is zero or the closed-receipt tombstone. -/
theorem incentives_receipt_layout_parity :
    PercolatorVault.PvRecOff.size = 152 ∧ PercolatorVault.PvRecOff.vault = 8 ∧
    PercolatorVault.PvRecOff.owner = 40 ∧ PercolatorVault.PvRecOff.shares = 72 ∧
    PercolatorVault.PvRecOff.startSlot = 104 ∧ PercolatorVault.MAGIC_PVREC = VAULT_RECEIPT_MAGIC ∧
    InsuranceModule.InsRecOff.size = 136 ∧ InsuranceModule.InsRecOff.pool = 16 ∧
    InsuranceModule.InsRecOff.owner = 48 ∧ InsuranceModule.InsRecOff.shares = 8 ∧
    InsuranceModule.InsRecOff.startSlot = 104 ∧ InsuranceModule.MAGIC_INS_RECPT = INS_RECEIPT_MAGIC ∧
    PercolatorVault.PvRecOff.pendingWithdrawShares = 88 ∧ PercolatorVault.PvRecOff.withdrawRequestSlot = 112 ∧
    InsuranceModule.InsRecOff.pendingWithdrawShares = 88 ∧ InsuranceModule.InsRecOff.withdrawRequestSlot = 112 ∧
    VAULT_RECEIPT_MAGIC ≠ 0 ∧ VAULT_RECEIPT_MAGIC ≠ MAGIC_CLOSED ∧ INS_RECEIPT_MAGIC ≠ 0 ∧
    INS_RECEIPT_MAGIC ≠ MAGIC_CLOSED := by
  decide
/-- The only token-program CPI of the incentives program is the capped `MintTo` of `ClaimEpoch`, reached after a
    CPI-free prefix. Initialization, pool creation, receipt submission and governance application are CPI-free.
    `AllocRecord` invokes only the System program (`incentives_allocRecord_system_only_and_canonical_pda`). -/
theorem incentives_only_cpi_is_capped_mint (input : Ptr) :
    CpiHandlerFree (handleInitIncentives input) ∧ CpiHandlerFree (handleInitEpochPool input) ∧
    CpiHandlerFree (handleSubmitReceipt input) ∧ CpiHandlerFree (handleApplyGovProposal input) ∧
    CpiHandlerFree (claimPrefix input) ∧
    handleClaimEpoch input = (claimPrefix input >>= fun a =>
      tokenMintToSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 TAG_INC_MINT a.2.2.2.2.2.1 a.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl⟩
/-- Governance can at best reallocate weights among at most `maxTargets` targets or dial future emissions down.
    1. Compiled step: `ApplyGovProposal` is CPI-free (it cannot mint or move funds), writes only the config, the
       applied marker and the target record (`Applied`, so every `EpochPool` and `ReceiptCheckpoint` is
       untouched), keeps every birth-frozen field (`GovSafe`), and changes a rate or weight only by the
       timelocked write `Sched.apply` at `currentEpoch + activationDelayEpochs`.
    2. One write: every epoch before `cur + delay`, the current one included, reads the value that was in force at
       `cur`. A past epoch `e ≤ cur` reads exactly what it read before whenever its pending value was settled.
       `effValue_unsettled_past_epoch_can_change` shows that this side condition is needed, and
       `incentives_no_open_epoch_rewrite` shows the handler enforces it for every epoch still open to receipts.
    3. Any sequence of applied proposals: the frozen fields never change, the target count stays within
       `maxTargets`, and at every epoch `0 ≤ effectiveEpochMint ≤ baseEpochMint ≤ terminalEpochMint`. While all
       writes land within one delay window, every epoch before its end keeps its value.
    4. The same bound and timelock hold for the weight of any target. -/
theorem gov_at_best_future_tail_emissions_only :
    (∀ input s s', 249 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleApplyGovProposal input s = .ok () s' → CpiHandlerFree (handleApplyGovProposal input) ∧
        ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
        nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧
        nextCursor applied s = .ok target s ∧ Applied s s' cfg prop applied target progId) ∧
    (∀ (x : Sched) (cur delay next e : UInt64), cur.toNat + delay.toNat < 2 ^ 64 →
      (e.toNat < cur.toNat + delay.toNat → (x.apply cur delay next).inForce e = x.inForce cur) ∧
      (e.toNat ≤ cur.toNat → 1 ≤ delay.toNat →
        x.activate = 0 ∨ x.activate.toNat ≤ e.toNat ∨ cur.toNat < x.activate.toNat →
        (x.apply cur delay next).inForce e = x.inForce e)) ∧
    (∀ (lo hi : Nat) (c c' : IncentiveConfig), GovTrace lo hi c c' →
      Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
      (c.activeMintBps.toNat ≤ 10_000 → c.pendingMintBps.toNat ≤ 10_000 → ∀ e : UInt64,
        effectiveEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat
            ((rateOf c').inForce e).toNat e.toNat ≤
          baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat e.toNat ∧
        baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat e.toNat ≤
          c.terminalEpochMint.toNat) ∧
      (hi ≤ lo + c.activationDelayEpochs.toNat → ∀ v : UInt64,
        (∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c).inForce e = v) →
        ∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c').inForce e = v)) ∧
    (∀ (delay : UInt64) (lo hi : Nat) (x y : Sched), SchedTrace delay lo hi x y →
      (x.active.toNat ≤ 10_000 → x.pending.toNat ≤ 10_000 → ∀ e : UInt64, (y.inForce e).toNat ≤ 10_000) ∧
      (hi ≤ lo + delay.toNat → ∀ v : UInt64, (∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) →
        ∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v)) := by
  refine ⟨incentives_applyGov_cpi_free_timelocked_and_schedule_immutable, fun x cur delay next e fits =>
    ⟨fun early => effValue_window fits early, fun past one settled =>
      Eq.trans (b := x.inForce cur) (effValue_window fits (by omega)) (effValue_settled past settled).symm⟩,
    fun lo hi c c' trace => ?_, fun delay lo hi x y trace =>
      ⟨fun ha hp => schedTrace_bounded trace ha hp, fun short v held => schedTrace_timelocked trace short held⟩⟩
  obtain ⟨frozen, count, sched⟩ := govTrace_safe trace
  exact ⟨frozen, count, fun ha hp e =>
    (incentives_effectiveEpochMint_bounded_and_zero_capable _ _ _ _ _).1 (schedTrace_bounded sched ha hp e),
    fun short v held => schedTrace_timelocked sched short held⟩
/-- Receipts cannot be faked or spent twice, directly over the compiled handlers.
    No fake receipt (`ReceiptGenuine` in `Submitted`): the target is a program-owned record at the canonical
    address of `["inct", cfg, targetKey]`, the receipt is owned by `target.receiptProgram`, has the exact size
    (`152` or `136`) and live magic of its layout, and names `target.targetKey`. By
    `incentives_receipt_layout_parity` a live magic is neither zero nor the closed-receipt tombstone.
    No double spend: the checkpoint sits at the canonical address of `["incc", cfg, receipt]`, the pool at that of
    `["incp", target.key, epoch]` (`PoolOpened`), and one key tuple has one canonical address. An existing checkpoint is
    bound to its config, receipt and target, `lastEpoch` never decreases, the counted-slot watermark only grows
    and a resubmission at the same or an earlier slot scores zero, only shares not queued for withdrawal score
    and only up to the request slot, `forfeitPrev ≠ 0` needs the receipt owner's signature (`ForfeitSigned`),
    and a claim needs `hasClaimed = 0` and sets it to `1` (`Claimed`). -/
theorem incentives_receipt_no_fake_and_no_double_spend :
    (∀ input s s', 265 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleSubmitReceipt input s = .ok () s' → ∃ n cfg ix progId target pool chk receipt,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok target s ∧
        nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
        Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1))) ∧
    (∀ input s s', 49 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleClaimEpoch input s = .ok () s' → ∃ n cfg ix progId pool chk owner args mid,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok pool s ∧
        nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok owner s ∧ claimPrefix input s = .ok args mid ∧
        Claimed s mid cfg pool chk owner args.2.2.2.2.1) ∧
    (∀ input s s', 161 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitEpochPool input s = .ok () s' → ∃ n cfg ix progId target pool,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok target s ∧
        nextCursor target s = .ok pool s ∧ PoolOpened s s' cfg target pool ix.ptr progId) ∧
    (∀ (s : SvmState) (tag : UInt32) (k1 k2 len pid : UInt64) (a b : Pubkey),
      CanonicalPda s tag k1 k2 len pid a → CanonicalPda s tag k1 k2 len pid b → a = b) ∧
    (∀ shares pending : UInt64, (activeShares shares pending).toNat = shares.toNat - pending.toNat) ∧
    (∀ start epochStart counted now epochEnd req : UInt64,
      (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
        min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
      (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
        req.toNat - max (max start.toNat epochStart.toNat) counted.toNat)) :=
  ⟨incentives_submitReceipt_readonly_and_anti_double_count, incentives_claimEpoch_strictly_bounded,
    incentives_initEpochPool_cap_within_schedule, fun _ _ _ _ _ _ _ _ => canonicalPda_unique, activeShares_toNat,
    uncountedSlots_clipped⟩
/-- What `InitIncentives` checked of the reward mint in `s` and stored in `s'`. The mint is a classic SPL mint
    account (owned by the pinned token program, `82` bytes, initialized). Its `mint_authority` is
    `COption::Some` (tag `1` at offset `0`) of the canonical program address of `["incm", cfg.key]` (key at offset
    `4`), so only this program's `ClaimEpoch` can mint. Its `freeze_authority` is `COption::None` (tag `0` at
    offset `46`), so no holder's token account can be frozen: a plain SPL mint, the kind `RewardModule` burns
    with `burnMode = 0`. The config stores exactly this mint's key. -/
abbrev MintBound (s s' : SvmState) (cfg mint tokProg : AccountView) (progId : Ptr) : Prop :=
  accKey s tokProg = splTokenProgId ∧ readPubkey s (ownerPtr mint) = readPubkey s (keyPtr tokProg) ∧
  s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ s.readU8 (dataPtr mint + 45) = 1 ∧
  s.readU32 (dataPtr mint + 0) = 1 ∧ s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (keyPtr cfg) 32 → AboveStack progId 32 → AboveStack (dataPtr mint + 4) 32 →
    CanonicalPda s TAG_INC_MINT (keyPtr cfg) (keyPtr cfg) 0 progId (readPubkey s (dataPtr mint + 4))) ∧
  (SpanValid (dataPtr cfg) IncentiveConfig.size →
    spansDisjoint (dataPtr cfg) IncentiveConfig.size (keyPtr mint) 32 → AboveStack (keyPtr mint) 32 →
    (IncentiveConfig.read s' (dataPtr cfg)).mint = readPubkey s (keyPtr mint))
theorem incentives_init_checks_mint_and_freeze_auth (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId mint tokProg, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok mint s ∧ nextCursor mint s = .ok tokProg s ∧
      MintBound s s' cfg mint tokProg progId := by
  unfold handleInitIncentives checkRec checkSplMint at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, mint, tokProg, hparse, hcursor, hcursor_1, htokProg, hreq_6, hreq_7, hreq_8,
    hreq_13, hreq_9, fun aboveCfg aboveProg aboveAuth => ?_, fun valid apart aboveKey => ?_⟩
  · have found := hderivePda aboveCfg ⟨aboveCfg.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) aboveCfg.2⟩ aboveProg
    rw [← hreq_14, input_pubkey_kept hF₁ hHi aboveAuth] at found
    exact found
  · refine copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x w => ?_) hcopy_2
    rcases w with ((((((((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) |
      w) | w) | w) | w) | w) | w) | w) | w) | w)
    all_goals exact inSpan_of_field valid (by decide) w
/-- `AllocRecord` (op 5) checks the canonical record address and invokes only the System program, for each of
    the four record kinds: `0` epoch pool `["incp", target, epoch]` (8-byte second seed), `1` checkpoint
    `["incc", cfg, receipt]`, `2` applied marker `["inca", cfg, proposal]` and `3` target `["inct", cfg, targetKey]`.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `record` at that canonical
    address and writes no account data (`Allocated`). The rest of the instruction is `allocTail`: SDK `Transfer`,
    `Allocate` and `Assign` calls, and every invocation in the CPI trace names `sysProg.key`. No token-program
    call exists on this path, so it cannot `MintTo`, and by `WritesOnly.kept` no `IncentiveConfig` or `EpochPool`
    byte is written by the program. -/
theorem incentives_allocRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocRecord input s = .ok () s') :
    CpiHandlerFree (allocRecPrefix input) ∧
    handleAllocRecord input = (allocRecPrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    ∃ n payer ix progId record sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok record s ∧ nextCursor record s = .ok sysProg s ∧
      allocRecPrefix input s = .ok args mid ∧ args.2.1 = record ∧ args.2.2.1 = sysProg ∧
      s.readU8 (ix.ptr + 1) ≤ 3 ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Allocated s mid s' record sysProg progId TAG_INC_POOL (ix.ptr + 10) (ix.ptr + 42) 8) ∧
      (s.readU8 (ix.ptr + 1) = 1 →
        Allocated s mid s' record sysProg progId TAG_INC_CHK (ix.ptr + 10) (ix.ptr + 42) 32) ∧
      (s.readU8 (ix.ptr + 1) = 2 →
        Allocated s mid s' record sysProg progId TAG_INC_APPLIED (ix.ptr + 10) (ix.ptr + 42) 32) ∧
      (s.readU8 (ix.ptr + 1) = 3 →
        Allocated s mid s' record sysProg progId TAG_INC_TARGET (ix.ptr + 10) (ix.ptr + 42) 32) := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocRecPrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, done⟩ := (bind_ok_iff ..).mp pre
  obtain ⟨ret, same⟩ := SvmStep.ok.inj (show SvmStep.ok _ u = _ from done)
  subst ret same
  have all := allocated hLo hHi alloc tail
  refine ⟨n, payer, ix, progId, record, sysProg, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, hreq_1,
    ?_, ?_, ?_, ?_⟩
  all_goals
    intro kind
    rw [kind] at all
    exact all

theorem incentives_drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : IncentivesModule.drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = IncentivesModule.DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold IncentivesModule.drainClosedAccount at h
  svm_symexec h
  have hAccMagicDisj' : spansDisjoint (acc + ABI.accLamportsOffset) 8 (acc.dataPtr + 0) 4 := by
    simpa [AccountView.dataPtr] using hAccMagicDisj
  have hDestMagicDisj' : spansDisjoint (dest + ABI.accLamportsOffset) 8 (acc.dataPtr + 0) 4 := by
    simpa [AccountView.dataPtr] using hDestMagicDisj
  have hMagic' : (acc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64 := by
    simpa using hMagic
  let fin := s₂.writeU32 (acc.dataPtr + 0) IncentivesModule.DEAD_MAGIC
  have keepAcc : fin.readU64 (acc + ABI.accLamportsOffset) = s₂.readU64 (acc + ABI.accLamportsOffset) := by
    unfold fin
    exact readU64_eq_of_memEqRange hAccLam fun x hx => by
      exact mem_writeU32_outside s₂ (acc.dataPtr + 0) x IncentivesModule.DEAD_MAGIC hMagic' (by
        intro hin
        unfold spansDisjoint at hAccMagicDisj'
        unfold inSpan at hx hin
        omega)
  have keepDest : fin.readU64 (dest + ABI.accLamportsOffset) = s₂.readU64 (dest + ABI.accLamportsOffset) := by
    unfold fin
    exact readU64_eq_of_memEqRange hDestLam fun x hx => by
      exact mem_writeU32_outside s₂ (acc.dataPtr + 0) x IncentivesModule.DEAD_MAGIC hMagic' (by
        intro hin
        unfold spansDisjoint at hDestMagicDisj'
        unfold inSpan at hx hin
        omega)
  subst hs₃ hs₂ hs₁
  refine ⟨by simp, ?_, ?_⟩
  · rw [keepAcc, SvmState.readU64_writeU64_same]
  · rw [keepDest, readU64_writeU64_disjoint_span _ _ _ _ hAccLam hDestLam hLamDisj,
      SvmState.readU64_writeU64_same]

abbrev IncentivesDrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner

theorem incentives_closeReceiptCheckpoint_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseReceiptCheckpoint input s = .ok () s') :
    ∃ n cfg ix progId chk owner dest target pre,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok chk s ∧
      nextCursor chk s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (ReceiptCheckpoint.read s (dataPtr chk)).cfg = readPubkey s (keyPtr cfg) ∧
      (ReceiptCheckpoint.read s (dataPtr chk)).owner = readPubkey s (keyPtr owner) ∧
      claimOpenSlotNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat
        (ReceiptCheckpoint.read s (dataPtr chk)).lastEpoch.toNat ≤ s.slot.toNat ∧
      ((ReceiptCheckpoint.read s (dataPtr chk)).hasClaimed = 1 ∨
        (ReceiptCheckpoint.read s (dataPtr chk)).epochScore = 0 ∨
        (if 2 ≤ ix.len.toNat then s.readU8 (ix.ptr + 1) else 0) = 1) ∧
      IncentivesDrainTargetChoice pre owner dest target 2 ∧
      (SpanValid (dataPtr chk) ReceiptCheckpoint.size →
        (ReceiptCheckpoint.read pre (dataPtr chk)).epochScore = 0 ∧
        (ReceiptCheckpoint.read pre (dataPtr chk)).hasClaimed = 0) ∧
      IncentivesModule.drainClosedAccount chk target pre = .ok () s' := by
  unfold handleCloseReceiptCheckpoint claimOpenSlot checkRec at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  · have endedRaw : claimOpenSlotNat
        (s.readU64 (dataPtr v.2.fst + IncentiveConfig.genesisSlotOff)).toNat
        (s.readU64 (dataPtr v.2.fst + IncentiveConfig.epochLenSlotsOff)).toNat
        (s.readU64 (dataPtr chk + ReceiptCheckpoint.lastEpochOff)).toNat ≤ s.slot.toNat := by
      have ended := UInt64.le_iff_toNat_le.mp hreq_9
      unfold claimOpenSlotNat at ended
      rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
        MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at ended
      exact ended
    have ended : claimOpenSlotNat (IncentiveConfig.read s (dataPtr v.2.fst)).genesisSlot.toNat
        (IncentiveConfig.read s (dataPtr v.2.fst)).epochLenSlots.toNat
        (ReceiptCheckpoint.read s (dataPtr chk)).lastEpoch.toNat ≤ s.slot.toNat := by
      simpa [IncentiveConfig.read, ReceiptCheckpoint.read] using endedRaw
    have settled : (ReceiptCheckpoint.read s (dataPtr chk)).hasClaimed = 1 ∨
        (ReceiptCheckpoint.read s (dataPtr chk)).epochScore = 0 ∨
        (if 2 ≤ v.2.2.fst.len.toNat then s.readU8 (v.2.2.fst.ptr + 1) else 0) = 1 := by
      have hcNat : 2 ≤ v.2.2.fst.len.toNat := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le] at hc
        exact hc
      rcases hreq_10 with (claimed | empty) | forfeit
      · exact Or.inl claimed
      · exact Or.inr <| Or.inl empty
      · exact Or.inr <| Or.inr (by simpa [hcNat] using forfeit)
    unfold IncentivesModule.resolveDrainDest at h
    simp only [bind_assoc] at h
    svm_symexec +split h
    · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, dest, s₃, hparse, hcursor,
        hcursor_1, hcursor_2, hreq_8, (by simpa [ReceiptCheckpoint.read] using hkey),
        (by simpa [ReceiptCheckpoint.read] using hkey_1), ended, settled, Or.inl rfl, ?_, h⟩
      intro valid
      have hs₂' : ReceiptCheckpoint.set_epochScore (dataPtr chk) 0 s₁ = .ok () s₂ := by
        simpa [ReceiptCheckpoint.set_epochScore] using hs₂
      have hs₃' : ReceiptCheckpoint.set_hasClaimed (dataPtr chk) 0 s₂ = .ok () s₃ := by
        simpa [ReceiptCheckpoint.set_hasClaimed] using hs₃
      have scoreStep := ReceiptCheckpoint.set_epochScore_read (dataPtr chk) 0 valid hs₂'
      have claimedStep := ReceiptCheckpoint.set_hasClaimed_read (dataPtr chk) 0 valid hs₃'
      have zeroScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore = 0 := by
        have keepScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore =
            (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore := by
          simpa using congrArg ReceiptCheckpoint.epochScore claimedStep
        have setScore : (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore = 0 := by
          simpa using congrArg ReceiptCheckpoint.epochScore scoreStep
        exact keepScore.trans setScore
      have zeroClaimed : (ReceiptCheckpoint.read s₃ (dataPtr chk)).hasClaimed = 0 := by
        simpa using congrArg ReceiptCheckpoint.hasClaimed claimedStep
      exact ⟨zeroScore, zeroClaimed⟩
    · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, owner, s₃, hparse, hcursor,
        hcursor_1, hcursor_2, hreq_8, (by simpa [ReceiptCheckpoint.read] using hkey),
        (by simpa [ReceiptCheckpoint.read] using hkey_1), ended, settled, Or.inr rfl, ?_, h⟩
      intro valid
      have hs₂' : ReceiptCheckpoint.set_epochScore (dataPtr chk) 0 s₁ = .ok () s₂ := by
        simpa [ReceiptCheckpoint.set_epochScore] using hs₂
      have hs₃' : ReceiptCheckpoint.set_hasClaimed (dataPtr chk) 0 s₂ = .ok () s₃ := by
        simpa [ReceiptCheckpoint.set_hasClaimed] using hs₃
      have scoreStep := ReceiptCheckpoint.set_epochScore_read (dataPtr chk) 0 valid hs₂'
      have claimedStep := ReceiptCheckpoint.set_hasClaimed_read (dataPtr chk) 0 valid hs₃'
      have zeroScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore = 0 := by
        have keepScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore =
            (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore := by
          simpa using congrArg ReceiptCheckpoint.epochScore claimedStep
        have setScore : (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore = 0 := by
          simpa using congrArg ReceiptCheckpoint.epochScore scoreStep
        exact keepScore.trans setScore
      have zeroClaimed : (ReceiptCheckpoint.read s₃ (dataPtr chk)).hasClaimed = 0 := by
        simpa using congrArg ReceiptCheckpoint.hasClaimed claimedStep
      exact ⟨zeroScore, zeroClaimed⟩
  · have endedRaw : claimOpenSlotNat
        (s.readU64 (dataPtr v.2.fst + IncentiveConfig.genesisSlotOff)).toNat
        (s.readU64 (dataPtr v.2.fst + IncentiveConfig.epochLenSlotsOff)).toNat
        (s.readU64 (dataPtr chk + ReceiptCheckpoint.lastEpochOff)).toNat ≤ s.slot.toNat := by
      have ended := UInt64.le_iff_toNat_le.mp hreq_9
      unfold claimOpenSlotNat at ended
      rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
        MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at ended
      exact ended
    have ended : claimOpenSlotNat (IncentiveConfig.read s (dataPtr v.2.fst)).genesisSlot.toNat
        (IncentiveConfig.read s (dataPtr v.2.fst)).epochLenSlots.toNat
        (ReceiptCheckpoint.read s (dataPtr chk)).lastEpoch.toNat ≤ s.slot.toNat := by
      simpa [IncentiveConfig.read, ReceiptCheckpoint.read] using endedRaw
    have settled : (ReceiptCheckpoint.read s (dataPtr chk)).hasClaimed = 1 ∨
        (ReceiptCheckpoint.read s (dataPtr chk)).epochScore = 0 ∨
        (if 2 ≤ v.2.2.fst.len.toNat then s.readU8 (v.2.2.fst.ptr + 1) else 0) = 1 := by
      have hcNat : ¬2 ≤ v.2.2.fst.len.toNat := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le] at hc
        exact hc
      rcases hreq_10 with (claimed | empty) | impossible
      · exact Or.inl claimed
      · exact Or.inr <| Or.inl empty
      · exact False.elim impossible
    unfold IncentivesModule.resolveDrainDest at h
    simp only [bind_assoc] at h
    svm_symexec +split h
    · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, dest, s₃, hparse, hcursor,
        hcursor_1, hcursor_2, hreq_8, (by simpa [ReceiptCheckpoint.read] using hkey),
        (by simpa [ReceiptCheckpoint.read] using hkey_1), ended, settled, Or.inl rfl, ?_, h⟩
      intro valid
      have hs₂' : ReceiptCheckpoint.set_epochScore (dataPtr chk) 0 s₁ = .ok () s₂ := by
        simpa [ReceiptCheckpoint.set_epochScore] using hs₂
      have hs₃' : ReceiptCheckpoint.set_hasClaimed (dataPtr chk) 0 s₂ = .ok () s₃ := by
        simpa [ReceiptCheckpoint.set_hasClaimed] using hs₃
      have scoreStep := ReceiptCheckpoint.set_epochScore_read (dataPtr chk) 0 valid hs₂'
      have claimedStep := ReceiptCheckpoint.set_hasClaimed_read (dataPtr chk) 0 valid hs₃'
      have zeroScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore = 0 := by
        have keepScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore =
            (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore := by
          simpa using congrArg ReceiptCheckpoint.epochScore claimedStep
        have setScore : (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore = 0 := by
          simpa using congrArg ReceiptCheckpoint.epochScore scoreStep
        exact keepScore.trans setScore
      have zeroClaimed : (ReceiptCheckpoint.read s₃ (dataPtr chk)).hasClaimed = 0 := by
        simpa using congrArg ReceiptCheckpoint.hasClaimed claimedStep
      exact ⟨zeroScore, zeroClaimed⟩
    · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, owner, s₃, hparse, hcursor,
        hcursor_1, hcursor_2, hreq_8, (by simpa [ReceiptCheckpoint.read] using hkey),
        (by simpa [ReceiptCheckpoint.read] using hkey_1), ended, settled, Or.inr rfl, ?_, h⟩
      intro valid
      have hs₂' : ReceiptCheckpoint.set_epochScore (dataPtr chk) 0 s₁ = .ok () s₂ := by
        simpa [ReceiptCheckpoint.set_epochScore] using hs₂
      have hs₃' : ReceiptCheckpoint.set_hasClaimed (dataPtr chk) 0 s₂ = .ok () s₃ := by
        simpa [ReceiptCheckpoint.set_hasClaimed] using hs₃
      have scoreStep := ReceiptCheckpoint.set_epochScore_read (dataPtr chk) 0 valid hs₂'
      have claimedStep := ReceiptCheckpoint.set_hasClaimed_read (dataPtr chk) 0 valid hs₃'
      have zeroScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore = 0 := by
        have keepScore : (ReceiptCheckpoint.read s₃ (dataPtr chk)).epochScore =
            (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore := by
          simpa using congrArg ReceiptCheckpoint.epochScore claimedStep
        have setScore : (ReceiptCheckpoint.read s₂ (dataPtr chk)).epochScore = 0 := by
          simpa using congrArg ReceiptCheckpoint.epochScore scoreStep
        exact keepScore.trans setScore
      have zeroClaimed : (ReceiptCheckpoint.read s₃ (dataPtr chk)).hasClaimed = 0 := by
        simpa using congrArg ReceiptCheckpoint.hasClaimed claimedStep
      exact ⟨zeroScore, zeroClaimed⟩

theorem incentives_closeReceiptCheckpoint_later_slots_cannot_resubmit_last_epoch
    (inputClose inputSub : Ptr) (sClose sClose' sSub sSub' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoSub : 265 ≤ sSub.stackSp.toNat) (hHiSub : sSub.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseReceiptCheckpoint inputClose sClose = .ok () sClose')
    (sub : handleSubmitReceipt inputSub sSub = .ok () sSub') :
    ∃ nClose cfgClose ixClose progIdClose chkClose ownerClose destClose
      nSub cfgSub ixSub progIdSub targetSub poolSub chkSub receiptSub,
      parseIxOnly inputClose sClose = .ok (nClose, cfgClose, ixClose, progIdClose) sClose ∧
      nextCursor cfgClose sClose = .ok chkClose sClose ∧
      nextCursor chkClose sClose = .ok ownerClose sClose ∧
      nextCursor ownerClose sClose = .ok destClose sClose ∧
      parseIxOnly inputSub sSub = .ok (nSub, cfgSub, ixSub, progIdSub) sSub ∧
      nextCursor cfgSub sSub = .ok targetSub sSub ∧
      nextCursor targetSub sSub = .ok poolSub sSub ∧
      nextCursor poolSub sSub = .ok chkSub sSub ∧
      nextCursor chkSub sSub = .ok receiptSub sSub ∧
      (sClose.slot.toNat ≤ sSub.slot.toNat →
        (IncentiveConfig.read sClose (dataPtr cfgClose)).genesisSlot =
          (IncentiveConfig.read sSub (dataPtr cfgSub)).genesisSlot →
        (IncentiveConfig.read sClose (dataPtr cfgClose)).epochLenSlots =
          (IncentiveConfig.read sSub (dataPtr cfgSub)).epochLenSlots →
        (ReceiptCheckpoint.read sClose (dataPtr chkClose)).lastEpoch =
          (EpochPool.read sSub (dataPtr poolSub)).epoch →
        False) := by
  obtain ⟨nClose, cfgClose, ixClose, progIdClose, chkClose, ownerClose, destClose, _, preClose,
    hpClose, hc1, hc2, hc3, -, -, -, hCloseLate, -, -⟩ :=
    incentives_closeReceiptCheckpoint_owner_signed_and_drains
      inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨nSub, cfgSub, ixSub, progIdSub, targetSub, poolSub, chkSub, receiptSub, hpSub,
    hs1, hs2, hs3, hs4, hSubInfo⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count inputSub sSub sSub' hLoSub hHiSub sub
  rcases hSubInfo with ⟨_, _, _, _, hSubEarly, _, _, _, _⟩
  refine ⟨nClose, cfgClose, ixClose, progIdClose, chkClose, ownerClose, destClose,
    nSub, cfgSub, ixSub, progIdSub, targetSub, poolSub, chkSub, receiptSub,
    hpClose, hc1, hc2, hc3, hpSub, hs1, hs2, hs3, hs4, ?_⟩
  intro hLater sameGenesis sameLen sameEpoch
  have hCloseLate' : claimOpenSlotNat
      (IncentiveConfig.read sClose (dataPtr cfgClose)).genesisSlot.toNat
      (IncentiveConfig.read sClose (dataPtr cfgClose)).epochLenSlots.toNat
      (ReceiptCheckpoint.read sClose (dataPtr chkClose)).lastEpoch.toNat ≤ sSub.slot.toNat :=
    Nat.le_trans hCloseLate hLater
  have hSubLate : claimOpenSlotNat
      (IncentiveConfig.read sSub (dataPtr cfgSub)).genesisSlot.toNat
      (IncentiveConfig.read sSub (dataPtr cfgSub)).epochLenSlots.toNat
      (EpochPool.read sSub (dataPtr poolSub)).epoch.toNat ≤ sSub.slot.toNat := by
    simpa [sameGenesis, sameLen, sameEpoch] using hCloseLate'
  exact Nat.not_lt_of_ge hSubLate hSubEarly

theorem incentives_future_epoch_starts_after_last_counted {genesis epochLen lastEpoch epoch lastCounted : Nat}
    (hEpoch : lastEpoch < epoch)
    (hCounted : lastCounted ≤ genesis + lastEpoch * epochLen + epochLen) :
    genesis + lastEpoch * epochLen + epochLen ≤ genesis + epoch * epochLen ∧
    lastCounted ≤ genesis + epoch * epochLen := by
  have hStart : genesis + lastEpoch * epochLen + epochLen ≤ genesis + epoch * epochLen := by
    have step : lastEpoch + 1 ≤ epoch := Nat.succ_le_of_lt hEpoch
    have mulStep : (lastEpoch + 1) * epochLen ≤ epoch * epochLen := Nat.mul_le_mul_right epochLen step
    have addStep : genesis + (lastEpoch + 1) * epochLen ≤ genesis + epoch * epochLen :=
      Nat.add_le_add_left mulStep genesis
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.succ_mul] using addStep
  exact ⟨hStart, Nat.le_trans hCounted hStart⟩

theorem incentives_closeAppliedProposal_drains_after_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseAppliedProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied dest entry pre,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧
      nextCursor applied s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      readPubkey s (ownerPtr prop) =
        readPubkey s (dataPtr cfg + IncentiveConfig.govProgramOff) ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC ∧
      readPubkey s (dataPtr prop + GovProposal.realmOff) =
        readPubkey s (dataPtr cfg + IncentiveConfig.govRealmOff) ∧
      readPubkey s (dataPtr applied + AppliedProposal.cfgOff) = readPubkey s (keyPtr cfg) ∧
      AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
      (AppliedProposal.read entry (dataPtr applied)).proposalId =
        (GovProposal.read entry (dataPtr prop)).proposalId ∧
      (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat +
          ((IncentiveConfig.read entry (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
            (IncentiveConfig.read entry (dataPtr cfg)).epochLenSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat +
          ((IncentiveConfig.read entry (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
            (IncentiveConfig.read entry (dataPtr cfg)).epochLenSlots.toNat ≤ entry.slot.toNat ∧
      (SpanValid (dataPtr applied) AppliedProposal.size →
        (AppliedProposal.read pre (dataPtr applied)).applied = 0) ∧
      IncentivesModule.drainClosedAccount applied dest pre = .ok () s' := by
  unfold handleCloseAppliedProposal applyDeadlineSlot checkRec checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  all_goals try omega
  have fitDeadline : (GovProposal.read s₁ (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s₁ (dataPtr v.2.fst)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s₁ (dataPtr v.2.fst)).epochLenSlots.toNat < 2 ^ 64 := by
    simpa [GovProposal.read, IncentiveConfig.read] using applyDeadlineFitNat hadd hmul hadd_1
  have closed : (GovProposal.read s₁ (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s₁ (dataPtr v.2.fst)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s₁ (dataPtr v.2.fst)).epochLenSlots.toNat ≤ s₁.slot.toNat := by
    have closed := UInt64.le_iff_toNat_le.mp hreq_15
    have addEq :
        (s₁.readU64 (v.2.fst.dataPtr + IncentiveConfig.activationDelayEpochsOff) + 2).toNat =
          (s₁.readU64 (v.2.fst.dataPtr + IncentiveConfig.activationDelayEpochsOff)).toNat + 2 :=
      MathAuto.toNat_add_eq hadd
    rw [MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_mul_eq hmul, addEq] at closed
    simpa [GovProposal.read, IncentiveConfig.read] using closed
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, s₁, s₃, hparse, hcursor,
    hcursor_1, hcursor_2, hF₁, hreq_8, hreq_9, hreq_10, hreq_11, hreq_12,
    atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13,
    by simpa [AppliedProposal.read, GovProposal.read] using hreq_14,
    fitDeadline, closed, fun valid => by
      have hs₃' : AppliedProposal.set_applied (dataPtr applied) 0 s₂ = .ok () s₃ := by
        simpa [AppliedProposal.set_applied] using hs₃
      have step := AppliedProposal.set_applied_read (dataPtr applied) 0 valid hs₃'
      simpa using congrArg AppliedProposal.applied step, h⟩

theorem incentives_closeAppliedProposal_later_slots_cannot_reapply
    (inputClose inputApp : Ptr) (sClose sClose' sApp sApp' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoApp : 249 ≤ sApp.stackSp.toNat) (hHiApp : sApp.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseAppliedProposal inputClose sClose = .ok () sClose')
    (app : handleApplyGovProposal inputApp sApp = .ok () sApp') :
    ∃ nClose cfgClose ixClose progIdClose propClose appliedClose destClose entryClose
      nApp cfgApp ixApp progIdApp propApp appliedApp targetApp,
      parseIxOnly inputClose sClose = .ok (nClose, cfgClose, ixClose, progIdClose) sClose ∧
      nextCursor cfgClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok appliedClose sClose ∧
      nextCursor appliedClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputApp sApp = .ok (nApp, cfgApp, ixApp, progIdApp) sApp ∧
      nextCursor cfgApp sApp = .ok propApp sApp ∧
      nextCursor propApp sApp = .ok appliedApp sApp ∧
      nextCursor appliedApp sApp = .ok targetApp sApp ∧
      (sClose.slot.toNat ≤ sApp.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sApp (dataPtr propApp)).votingEndSlot →
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).activationDelayEpochs =
          (IncentiveConfig.read sApp (dataPtr cfgApp)).activationDelayEpochs →
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).epochLenSlots =
          (IncentiveConfig.read sApp (dataPtr cfgApp)).epochLenSlots →
        False) := by
  obtain ⟨nClose, cfgClose, ixClose, progIdClose, propClose, appliedClose, destClose, entryClose,
    preClose, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, -, -, -, -, hCloseLate, -, -⟩ :=
    incentives_closeAppliedProposal_drains_after_deadline
      inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨nApp, cfgApp, ixApp, progIdApp, propApp, appliedApp, targetApp, hpApp, ha1, ha2,
    ha3, hAppEarly⟩ :=
    incentives_applyGov_before_deadline inputApp sApp sApp' hLoApp hHiApp app
  refine ⟨nClose, cfgClose, ixClose, progIdClose, propClose, appliedClose, destClose, entryClose,
    nApp, cfgApp, ixApp, progIdApp, propApp, appliedApp, targetApp,
    hpClose, hc1, hc2, hc3, hEntryClose, hpApp, ha1, ha2, ha3, ?_⟩
  intro hLater sameEnd sameDelay sameLen
  have hCloseLate' : (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot.toNat +
      ((IncentiveConfig.read entryClose (dataPtr cfgClose)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).epochLenSlots.toNat ≤
      sApp.slot.toNat := by
    exact Nat.le_trans (by simpa [hEntryClose.slotEq] using hCloseLate) hLater
  have hAppLate : (GovProposal.read sApp (dataPtr propApp)).votingEndSlot.toNat +
      ((IncentiveConfig.read sApp (dataPtr cfgApp)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read sApp (dataPtr cfgApp)).epochLenSlots.toNat ≤ sApp.slot.toNat := by
    simpa [sameEnd, sameDelay, sameLen] using hCloseLate'
  exact Nat.not_lt_of_ge hAppLate hAppEarly
/-- User story: governance reaches future emissions only. It cannot mint, move funds, change the frozen curve or
    lift any epoch above it, a new value is not in force before `currentEpoch + delay`
    (`gov_at_best_future_tail_emissions_only`), and no epoch that still accepts receipts has its weight or rate
    rewritten (`incentives_no_open_epoch_rewrite`). -/
story_theorem story_gov_future_emissions_only := gov_at_best_future_tail_emissions_only ∧
  incentives_no_open_epoch_rewrite
/-- User story: issuance is strictly capped. A pool opens only during its own epoch with a cap inside the
    birth-frozen schedule, a claim keeps the pool within that cap, any sequence of claims mints at most the summed
    schedule, the mint's only authority is this program's address and it has no freeze authority, the only token
    CPI is the capped `MintTo`, and record allocation calls only the System program. -/
story_theorem story_incentives_issuance_strictly_capped := incentives_initEpochPool_cap_within_schedule ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_cumulative_issuance_bounded ∧
  incentives_init_checks_mint_and_freeze_auth ∧ incentives_only_cpi_is_capped_mint ∧
  incentives_allocRecord_system_only_and_canonical_pda
/-- User story: earning needs no close or move of a position, and the split is fair. `SubmitReceipt` reads the
    live receipt and writes only the checkpoint and the pool, every submission of an epoch precedes every claim of
    it so all claimants of a target's pool share that target's score denominator (the pool pays at most
    `targetCap = floor(epochBudget * targetWeight / 10_000)`), and governance cannot change the weight or rate of
    an epoch that still accepts receipts. -/
story_theorem story_incentives_no_close_and_fair_split := incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_submit_claim_disjoint_windows ∧ incentives_no_open_epoch_rewrite
/-- User story: no fake receipt and no receipt spent twice, over the compiled handlers and the live receipt
    layouts. -/
story_theorem story_incentives_no_fake_or_double_spend_receipt := incentives_receipt_no_fake_and_no_double_spend ∧
  incentives_receipt_layout_parity
/-- Canceling a pending change (`pending := 0, activate := 0`) before it activates (`cur < activate`)
    preserves every current and past epoch (`e ≤ cur`) and eliminates the pending change for all future
    epochs (`activate ≤ e`), leaving `active` in force everywhere while keeping it bounded by `10_000`. -/
theorem effValue_veto_pending {active pending activate cur e : UInt64}
    (hpend : cur.toNat < activate.toNat) (hact : active.toNat ≤ 10_000) :
    effValue active 0 0 e = active ∧
    (e.toNat ≤ cur.toNat → effValue active 0 0 e = effValue active pending activate e) ∧
    (activate.toNat ≤ e.toNat → effValue active 0 0 e = active) ∧
    (effValue active 0 0 e).toNat ≤ 10_000 := by
  have hz : effValue active 0 0 e = active := by
    unfold effValue
    simp
  refine ⟨hz, fun hpast => ?_, fun _ => hz, ?_⟩
  · rw [hz]
    unfold effValue
    have hnot : ¬ (activate != 0 && e >= activate) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ge_iff_le, decide_eq_true_eq,
        UInt64.le_iff_toNat_le, not_and, Nat.not_le]
      intro _
      omega
    simp [hnot]
  · rw [hz]
    exact hact

/-- A vetoed proposal (`passed = 2`) can never pass `ApplyGovProposal`. -/
theorem incentives_applyGov_rejects_vetoed {input : Ptr} {s s' : SvmState}
    {n : UInt64} {cfg prop : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hp : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
    (hc : nextCursor cfg s = .ok prop s)
    (hveto : (GovProposal.read s (dataPtr prop)).passed = 2) :
    handleApplyGovProposal input s ≠ .ok () s' := by
  intro h
  obtain ⟨-, _, _, _, _, prop', _, _, hp', hc', -, -, hApplied⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  cases hp'.symm.trans hp
  cases hc'.symm.trans hc
  have h1 : (GovProposal.read s (dataPtr prop)).passed = 1 := hApplied.2.2.2.1
  rw [hveto] at h1
  cases h1

/-- Releasing a target's pending reservation restores its active bound. -/
abbrev vetoWeightReserve (c : IncentiveConfig) (t : IncentiveTarget) : UInt64 :=
  let oldBound := targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch
  c.weightReserve - oldBound + t.activeWeight

/-- What a successful `VetoPendingActivation` checked in `s` and wrote in `s'`. -/
abbrev VetoPending (s s' : SvmState) (cfg origProp target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr origProp)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr origProp) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧
  p.realm = c.govRealm ∧ p.passed = 2 ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ s.slot.toNat ∧
  (p.actionKind = 2 ∨ p.actionKind = 0 ∨ p.actionKind = 1) ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr origProp + GovProposal.targetKeyOff) 32) ∧
  (p.actionKind = 1 → AboveStack (keyPtr target) 32 →
    AboveStack (dataPtr origProp + GovProposal.targetKeyOff) 32 →
    readPubkey s (keyPtr target) = p.targetKey) ∧
  (SpanValid (dataPtr cfg) IncentiveConfig.size →
    SpanValid (dataPtr target) IncentiveTarget.size →
    spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size →
    let c' := IncentiveConfig.read s' (dataPtr cfg)
    let t := IncentiveTarget.read s (dataPtr target)
    let t' := IncentiveTarget.read s' (dataPtr target)
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size),
      (dataPtr target, IncentiveTarget.size)] ∧
    Frozen c c' ∧
    (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    (c.activeMintBps.toNat ≤ 10_000 → c.pendingMintBps.toNat ≤ 10_000 →
      (c'.activeMintBps.toNat ≤ 10_000 ∧ c'.pendingMintBps.toNat ≤ 10_000 ∧
        ∀ e : UInt64, (effValue c'.activeMintBps c'.pendingMintBps
          c'.pendingMintActivateEpoch e).toNat ≤ 10_000)) ∧
    (p.actionKind = 2 →
      cur.toNat < c.pendingMintActivateEpoch.toNat ∧
      c.pendingMintPropId = p.proposalId ∧
      c' = { c with
        pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } ∧
      t' = t ∧
      ∀ e : UInt64, effValue c'.activeMintBps c'.pendingMintBps
        c'.pendingMintActivateEpoch e = c.activeMintBps) ∧
    (p.actionKind = 0 →
      cur.toNat < t.pendingActivateEpoch.toNat ∧
      t.pendingPropId = p.proposalId ∧
      t.activeWeight = 0 ∧ 0 < c.targetCount.toNat ∧
      c' = { c with
        targetCount := c.targetCount - 1
        weightReserve := vetoWeightReserve c t } ∧
      t' = { t with
        magic := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
      ∀ e : UInt64, effValue t'.activeWeight t'.pendingWeight
        t'.pendingActivateEpoch e = 0) ∧
    (p.actionKind = 1 →
      cur.toNat < t.pendingActivateEpoch.toNat ∧
      t.pendingPropId = p.proposalId ∧
      c' = { c with weightReserve := vetoWeightReserve c t } ∧
      t' = { t with pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
      ∀ e : UInt64, effValue t'.activeWeight t'.pendingWeight
        t'.pendingActivateEpoch e = t.activeWeight))

theorem incentives_vetoPendingActivation_spec (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    CpiHandlerFree (handleVetoPendingActivation input) ∧ ∃ n cfg ix progId origProp target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok origProp s ∧ nextCursor origProp s = .ok target s ∧
      VetoPending s s' cfg origProp target progId := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleVetoPendingActivation checkRec checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  rotate_left 3
  cases h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
      hreq_5, hreq_7, hreq_8, hreq_9,
      UInt64.lt_iff_toNat_lt.mp hreq_10.1, UInt64.le_iff_toNat_le.mp hreq_10.2,
      .inl hc, fun kind => absurd (kind.symm.trans hc) (by decide),
      fun kind => absurd (kind.symm.trans hc) (by decide),
      fun validCfg validTarget apart => ?_⟩
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) =
        { IncentiveConfig.read s (dataPtr v.2.1) with
          pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } := by
      svm_struct_update
    have ht' : IncentiveTarget.read s' (dataPtr target) =
        IncentiveTarget.read s (dataPtr target) := by svm_struct_update
    have hc₁ : IncentiveConfig.read s₁ (dataPtr v.2.1) =
        IncentiveConfig.read s (dataPtr v.2.1) :=
      IncentiveConfig.read_congr validCfg fun x hx =>
        input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validCfg.1 hx.1))
    have hpendEpoch : (currentEpoch s v.2.1).toNat <
        (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintActivateEpoch.toNat := by
      have hlt := UInt64.lt_iff_toNat_lt.mp hreq_11
      have hfld : s₁.readU64 (v.2.1.dataPtr + IncentiveConfig.pendingMintActivateEpochOff) =
          (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintActivateEpoch :=
        congrArg IncentiveConfig.pendingMintActivateEpoch hc₁
      simpa [IncentiveConfig.read, hfld] using hlt
    have hpendPid : (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintPropId =
        (GovProposal.read s (dataPtr origProp)).proposalId := by
      have hfld : s₁.readU64 (v.2.1.dataPtr + IncentiveConfig.pendingMintPropIdOff) =
          (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintPropId :=
        congrArg IncentiveConfig.pendingMintPropId hc₁
      simpa [GovProposal.read, hfld] using hreq_12
    have hframe' : WritesOnly s s' [(dataPtr v.2.1, IncentiveConfig.size),
        (dataPtr target, IncentiveTarget.size)] := fun x high outside => hframe.mem x fun bad => by
      rcases bad with low | ((w | w) | w)
      · omega
      all_goals exact outside_field outside (.head _) validCfg (by decide) w
    have hact : (IncentiveConfig.read s (dataPtr v.2.1)).activeMintBps.toNat ≤ 10_000 →
        ∀ e, (effValue (IncentiveConfig.read s' (dataPtr v.2.1)).activeMintBps
          (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintBps
          (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintActivateEpoch e).toNat ≤ 10_000 := by
      intro hb e
      rw [hc']
      dsimp only
      have hvp := effValue_veto_pending
        (pending := (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintBps)
        hpendEpoch hb (e := e)
      exact hvp.2.2.2
    refine ⟨hframe', ?_,
      fun hle => by
        rw [hc']
        exact hle,
      fun ha _ => ⟨by
          rw [hc']
          exact ha,
        by
          rw [hc']
          exact Nat.zero_le _,
        hact ha⟩,
      fun _ => ⟨hpendEpoch, hpendPid, hc', ht', fun e => by
        rw [hc']
        unfold effValue
        simp⟩,
      fun kind => absurd (kind.symm.trans hc) (by decide),
      fun kind => absurd (kind.symm.trans hc) (by decide)⟩
    rw [hc']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have placed := atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda hreq_15
    clear hderivePda
    try simp only [hF₂.slotEq, hF₁.slotEq] at *
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
      hreq_5, hreq_7, hreq_8, hreq_9,
      UInt64.lt_iff_toNat_lt.mp hreq_10.1, UInt64.le_iff_toNat_le.mp hreq_10.2,
      .inr (.inl hc_2), fun _ => placed, fun kind => absurd (kind.symm.trans hc_2) (by decide),
      fun validCfg validTarget apart => ?_⟩
    have sp₁ : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₁.spLe hHi
    have hc₁ : IncentiveConfig.read s₁ (dataPtr v.2.1) =
        IncentiveConfig.read s (dataPtr v.2.1) :=
      IncentiveConfig.read_congr validCfg fun x hx =>
        input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validCfg.1 hx.1))
    have hc₂ : IncentiveConfig.read s₂ (dataPtr v.2.1) =
        IncentiveConfig.read s (dataPtr v.2.1) :=
      (IncentiveConfig.read_congr validCfg fun x hx =>
        input_mem_kept hF₂ sp₁ x (Nat.not_lt_of_ge (Nat.le_trans validCfg.1 hx.1))).trans hc₁
    have ht₁ : IncentiveTarget.read s₁ (dataPtr target) =
        IncentiveTarget.read s (dataPtr target) :=
      IncentiveTarget.read_congr validTarget fun x hx =>
        input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))
    have ht₂ : IncentiveTarget.read s₂ (dataPtr target) =
        IncentiveTarget.read s (dataPtr target) :=
      (IncentiveTarget.read_congr validTarget fun x hx =>
        input_mem_kept hF₂ sp₁ x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))).trans ht₁
    have hcntFld : s₂.readU64 (v.2.1.dataPtr + IncentiveConfig.targetCountOff) =
        (IncentiveConfig.read s (dataPtr v.2.1)).targetCount :=
      congrArg IncentiveConfig.targetCount hc₂
    rw [hcntFld] at hs₇ hsub
    have hsubNat : ((IncentiveConfig.read s (dataPtr v.2.1)).targetCount - 1).toNat =
        (IncentiveConfig.read s (dataPtr v.2.1)).targetCount.toNat - 1 :=
      MathAuto.toNat_sub_eq hsub
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) =
        { IncentiveConfig.read s (dataPtr v.2.1) with
          targetCount := (IncentiveConfig.read s (dataPtr v.2.1)).targetCount - 1
          weightReserve := vetoWeightReserve (IncentiveConfig.read s (dataPtr v.2.1))
            (IncentiveTarget.read s (dataPtr target)) } := by
      have kept : IncentiveConfig.read s₇ (dataPtr v.2.1) =
          { IncentiveConfig.read s (dataPtr v.2.1) with
            targetCount := (IncentiveConfig.read s (dataPtr v.2.1)).targetCount - 1 } := by
        svm_struct_update
      rw [show s₂.readU64 (dataPtr v.2.1 + IncentiveConfig.weightReserveOff) = _ from
          congrArg IncentiveConfig.weightReserve hc₂,
        show s₂.readU64 (dataPtr target + IncentiveTarget.activeWeightOff) = _ from
          congrArg IncentiveTarget.activeWeight ht₂,
        show s₂.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff) = _ from
          congrArg IncentiveTarget.pendingWeight ht₂,
        show s₂.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
          congrArg IncentiveTarget.pendingActivateEpoch ht₂] at hs₈
      subst hs₈
      rw [(IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1, kept]
    have ht' : IncentiveTarget.read s' (dataPtr target) =
        { IncentiveTarget.read s (dataPtr target) with
          magic := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } := by
      svm_struct_update
    have hactEpoch : (currentEpoch s v.2.1).toNat <
        (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch.toNat := by
      have hlt := UInt64.lt_iff_toNat_lt.mp hreq_16
      have hfld : s₂.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) =
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch :=
        congrArg IncentiveTarget.pendingActivateEpoch ht₂
      simpa [IncentiveConfig.read, hfld] using hlt
    have hpid : (IncentiveTarget.read s (dataPtr target)).pendingPropId =
        (GovProposal.read s (dataPtr origProp)).proposalId := by
      have hfld : s₂.readU64 (dataPtr target + IncentiveTarget.pendingPropIdOff) =
          (IncentiveTarget.read s (dataPtr target)).pendingPropId :=
        congrArg IncentiveTarget.pendingPropId ht₂
      simpa [GovProposal.read, hfld] using hreq_17
    have hzeroW : (IncentiveTarget.read s (dataPtr target)).activeWeight = 0 := by
      have hfld : s₂.readU64 (dataPtr target + IncentiveTarget.activeWeightOff) =
          (IncentiveTarget.read s (dataPtr target)).activeWeight :=
        congrArg IncentiveTarget.activeWeight ht₂
      exact hfld.symm.trans hreq_18
    have hframe' : WritesOnly s s' [(dataPtr v.2.1, IncentiveConfig.size),
        (dataPtr target, IncentiveTarget.size)] := fun x high outside => hframe.mem x fun bad => by
      rcases bad with low | (((((w | w) | w) | w) | w) | w)
      · omega
      iterate 4 exact outside_field outside (.tail _ (.head _)) validTarget (by decide) w
      all_goals exact outside_field outside (.head _) validCfg (by decide) w
    have hcnt : (IncentiveConfig.read s (dataPtr v.2.1)).targetCount.toNat ≤
        (IncentiveConfig.read s (dataPtr v.2.1)).maxTargets.toNat →
        (IncentiveConfig.read s' (dataPtr v.2.1)).targetCount.toNat ≤
        (IncentiveConfig.read s' (dataPtr v.2.1)).maxTargets.toNat := by
      intro hle
      rw [hc']
      dsimp only
      rw [hsubNat]
      omega
    have hact : (IncentiveConfig.read s (dataPtr v.2.1)).activeMintBps.toNat ≤ 10_000 →
        (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintBps.toNat ≤ 10_000 →
        (IncentiveConfig.read s' (dataPtr v.2.1)).activeMintBps.toNat ≤ 10_000 ∧
        (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintBps.toNat ≤ 10_000 ∧
        ∀ e : UInt64, (effValue (IncentiveConfig.read s' (dataPtr v.2.1)).activeMintBps
          (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintBps
          (IncentiveConfig.read s' (dataPtr v.2.1)).pendingMintActivateEpoch e).toNat ≤ 10_000 := by
      intro ha hp
      rw [hc']
      exact ⟨ha, hp, fun _ => effValue_le (bound := 10_000) ha hp⟩
    refine ⟨hframe', ?_, hcnt, hact, fun kind => absurd (hc_2.symm.trans kind) (by decide),
      fun _ => ⟨hactEpoch, hpid, hzeroW, Nat.lt_of_lt_of_le (by decide) hsub, hc', ht',
        fun e => by
          rw [ht']
          unfold effValue
          simp
          exact hzeroW⟩,
      fun kind => absurd (hc_2.symm.trans kind) (by decide)⟩
    rw [hc']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · try simp only [hF₁.slotEq] at *
    have hk1 : (GovProposal.read s (dataPtr origProp)).actionKind = 1 := by
      rcases hc_1 with h0 | h1
      · exact absurd h0 hc_2
      · exact h1
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
      hreq_5, hreq_7, hreq_8, hreq_9,
      UInt64.lt_iff_toNat_lt.mp hreq_10.1, UInt64.le_iff_toNat_le.mp hreq_10.2,
      .inr (.inr hk1), fun kind => absurd (kind.symm.trans hk1) (by decide),
      fun _ aboveTgt aboveProp =>
        (input_pubkey_kept hF₁ hHi aboveTgt).symm.trans
          (hreq_15.trans (input_pubkey_kept hF₁ hHi aboveProp)),
      fun validCfg validTarget apart => ?_⟩
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) =
        { IncentiveConfig.read s (dataPtr v.2.1) with
          weightReserve := vetoWeightReserve (IncentiveConfig.read s (dataPtr v.2.1))
            (IncentiveTarget.read s (dataPtr target)) } := by
      have entryCfg : IncentiveConfig.read s₁ (dataPtr v.2.1) =
          IncentiveConfig.read s (dataPtr v.2.1) := by svm_struct_update
      have entryTarget : IncentiveTarget.read s₁ (dataPtr target) =
          IncentiveTarget.read s (dataPtr target) := by svm_struct_update
      have kept : IncentiveConfig.read s₄ (dataPtr v.2.1) =
          IncentiveConfig.read s (dataPtr v.2.1) := by svm_struct_update
      rw [show s₁.readU64 (dataPtr v.2.1 + IncentiveConfig.weightReserveOff) = _ from
          congrArg IncentiveConfig.weightReserve entryCfg,
        show s₁.readU64 (dataPtr target + IncentiveTarget.activeWeightOff) = _ from
          congrArg IncentiveTarget.activeWeight entryTarget,
        show s₁.readU64 (dataPtr target + IncentiveTarget.pendingWeightOff) = _ from
          congrArg IncentiveTarget.pendingWeight entryTarget,
        show s₁.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
          congrArg IncentiveTarget.pendingActivateEpoch entryTarget] at hs₅
      subst hs₅
      rw [(IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1, kept]
    have ht' : IncentiveTarget.read s' (dataPtr target) =
        { IncentiveTarget.read s (dataPtr target) with
          pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } := by
      svm_struct_update
    have ht₁ : IncentiveTarget.read s₁ (dataPtr target) =
        IncentiveTarget.read s (dataPtr target) :=
      IncentiveTarget.read_congr validTarget fun x hx =>
        input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))
    have hactEpoch : (currentEpoch s v.2.1).toNat <
        (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch.toNat := by
      have hlt := UInt64.lt_iff_toNat_lt.mp hreq_16
      have hfld : s₁.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) =
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch :=
        congrArg IncentiveTarget.pendingActivateEpoch ht₁
      simpa [IncentiveConfig.read, hfld] using hlt
    have hpid : (IncentiveTarget.read s (dataPtr target)).pendingPropId =
        (GovProposal.read s (dataPtr origProp)).proposalId := by
      have hfld : s₁.readU64 (dataPtr target + IncentiveTarget.pendingPropIdOff) =
          (IncentiveTarget.read s (dataPtr target)).pendingPropId :=
        congrArg IncentiveTarget.pendingPropId ht₁
      simpa [GovProposal.read, hfld] using hreq_17
    have hframe' : WritesOnly s s' [(dataPtr v.2.1, IncentiveConfig.size),
        (dataPtr target, IncentiveTarget.size)] := fun x high outside => hframe.mem x fun bad => by
      rcases bad with low | (((w | w) | w) | w)
      · omega
      iterate 3 exact outside_field outside (.tail _ (.head _)) validTarget (by decide) w
      exact outside_field outside (.head _) validCfg (by decide) w
    refine ⟨hframe', ?_,
      fun hle => by
        rw [hc']
        exact hle,
      fun ha hp => ⟨by
          rw [hc']
          exact ha,
        by
          rw [hc']
          exact hp,
        fun _ => by
          rw [hc']
          exact effValue_le (bound := 10_000) ha hp⟩,
      fun kind => absurd (hk1.symm.trans kind) (by decide),
      fun kind => absurd (hk1.symm.trans kind) (by decide),
      fun _ => ⟨hactEpoch, hpid, hc', ht', fun e => by
        rw [ht']
        unfold effValue
        simp⟩⟩
    rw [hc']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Smooth warm-up: epoch 0 starts at `init` (when `init ≤ terminal`) and each epoch rises by at most `ramp`,
    both in `Nat` and in the compiled `baseEpochMint`. -/
theorem incentives_warmup_epoch0_and_step_bound (init ramp terminal : Nat) (hInit : init ≤ terminal) :
    baseEpochMintNat init ramp terminal 0 = init ∧
    (∀ e, baseEpochMintNat init ramp terminal (e + 1) ≤ baseEpochMintNat init ramp terminal e + ramp) ∧
    ∀ i r t e : UInt64, i.toNat ≤ t.toNat →
      (baseEpochMint i r t 0).toNat = i.toNat ∧
      (baseEpochMint i r t (e + 1)).toNat ≤ (baseEpochMint i r t e).toNat + r.toNat := by
  refine ⟨?_, fun e => ?_, fun i r t e hLe => ?_⟩
  · unfold baseEpochMintNat
    omega
  · unfold baseEpochMintNat
    have hMul : (e + 1) * ramp = e * ramp + ramp := Nat.succ_mul e ramp
    omega
  · rw [baseEpochMint_toNat i r t 0 hLe, baseEpochMint_toNat i r t (e + 1) hLe,
      baseEpochMint_toNat i r t e hLe]
    unfold baseEpochMintNat
    have hZero : (0 : UInt64).toNat = 0 := rfl
    have hStep : (e + 1).toNat ≤ e.toNat + 1 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_le _ _
    have hMul : (e + 1).toNat * r.toNat ≤ e.toNat * r.toNat + r.toNat := by
      have := Nat.mul_le_mul_right r.toNat hStep
      rwa [Nat.succ_mul] at this
    rw [hZero]
    omega

/-- `ApplyGovProposal` for `AddTarget` (`actionKind = 0`) accepts any new `receiptProgram` pubkey from the
    finalized proposal, installs it on the fresh canonical target with `activeWeight = 0` and timelocked
    `pendingWeight` (`1 ≤ delay`), and writes ONLY `(cfg, applied, target)` — leaving every disjoint account
    (existing targets, pools, checkpoints, Core markets, vaults, insurance pools, or buffers) untouched. -/
theorem incentives_addTarget_migrates_without_mutating_existing (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    CpiHandlerFree (handleApplyGovProposal input) ∧ ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      ((GovProposal.read s (dataPtr prop)).actionKind = 0 →
        AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
          (dataPtr prop + GovProposal.targetKeyOff) 32 ∧
        (ApplyGeometry cfg applied target →
          SpanValid (dataPtr prop) GovProposal.size →
          spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr prop) GovProposal.size →
          spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr prop) GovProposal.size →
          spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr prop) GovProposal.size →
          (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
            (GovProposal.read s (dataPtr prop)).receiptProgram ∧
          weightOf (IncentiveTarget.read s' (dataPtr target)) =
            ⟨0, (GovProposal.read s (dataPtr prop)).newValue,
              currentEpoch s cfg + (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs⟩ ∧
          1 ≤ (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat ∧
          WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size),
            (dataPtr applied, AppliedProposal.size), (dataPtr target, IncentiveTarget.size)] ∧
          ∀ (other : Ptr) (sz : UInt64), SpanValid other sz →
            spansDisjoint other sz (dataPtr cfg) IncentiveConfig.size →
            spansDisjoint other sz (dataPtr applied) AppliedProposal.size →
            spansDisjoint other sz (dataPtr target) IncentiveTarget.size →
            ∀ a, inSpan other sz a → s'.mem a = s.mem a)) := by
  obtain ⟨hCpi, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, hApp⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  rcases hApp with ⟨-, -, -, -, -, hDelay, -, -, -, -, -, hTargetPda, hGeo⟩
  refine ⟨hCpi, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, fun hKind => ?_⟩
  refine ⟨hTargetPda hKind, fun geo validProp djCfg djApplied djTarget => ?_⟩
  obtain ⟨-, -, -, hWeight, -, hWrites⟩ := hGeo geo
  refine ⟨apply_added_receiptProgram hLo hHi h hp h1 h2 h3 geo hKind validProp djCfg djApplied djTarget,
    hWeight hKind, hDelay, hWrites, fun other sz validOther djC djA djT a ha => ?_⟩
  apply hWrites.kept validOther
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact djC
    · exact djA
    · exact djT
  · exact ha

/-- User story: why a 51% governance attack only hurts itself. Governance holds no custody, mint, or freeze
    authority and is strictly limited to future tail emissions (`gov_at_best_future_tail_emissions_only`,
    `gov_no_mint_authority_or_treasury`, `incentives_only_cpi_is_capped_mint`), every voter's stake stays
    locked in full-reserve non-custodial escrow until `votingEndSlot` (`gov_participation_risk_free`,
    `gov_escrow_solvency_trace`), and any pending proposal can be vetoed before activation by a strict
    `50% + 1 + ε` counter-vote (`gov_veto_requires_strict_veto_majority_and_window`,
    `incentives_vetoPendingActivation_spec`, `effValue_veto_pending`). -/
story_theorem gov_51pct_bounded_to_future_emissions_and_locked_stake :=
  gov_at_best_future_tail_emissions_only ∧ gov_no_mint_authority_or_treasury ∧
  incentives_only_cpi_is_capped_mint ∧ gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_veto_requires_strict_veto_majority_and_window ∧ incentives_vetoPendingActivation_spec ∧
  effValue_veto_pending

/-- A target owns its cap and its receipt denominator. Other targets' receipts are excluded. -/
def isolatedTargetScore (target : Nat) (receipts : List (Nat × Nat)) : Nat :=
  ((receipts.filter (fun r => r.1 == target)).map Prod.snd).sum

def targetEpochCapNat (budget weight : Nat) : Nat := budget * weight / 10_000

/-- Appending arbitrarily inflated shares of another target changes neither this target's denominator
    nor its cap nor any payout. This quantifies over the other target's complete receipt history. -/
theorem incentives_cross_target_cap_isolated (a b budget weight score : Nat)
    (receipts inflated : List (Nat × Nat)) (different : b ≠ a)
    (foreign : ∀ r ∈ inflated, r.1 = b) :
    let cap := targetEpochCapNat budget weight
    isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts ∧
    (cap, score * cap / isolatedTargetScore a (receipts ++ inflated)) =
      (cap, score * cap / isolatedTargetScore a receipts) := by
  have empty : inflated.filter (fun r => r.1 == a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    simp only [foreign r member, beq_iff_eq, different, not_false_eq_true]
  have same : isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts := by
    simp only [isolatedTargetScore, List.filter_append, empty, List.append_nil]
  exact ⟨same, by rw [same]⟩

private theorem targetCaps_mul_le (budget : Nat) (weights : List Nat) :
    (weights.map (targetEpochCapNat budget)).sum * 10_000 ≤ budget * weights.sum := by
  induction weights with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self (budget * w) 10_000) ih

/-- Flooring each target's slice conserves the global budget, which itself stays below the base curve. -/
theorem incentives_global_epoch_cap_conserved (init ramp terminal bps epoch : Nat) (weights : List Nat)
    (weightBound : weights.sum ≤ 10_000) (rateBound : bps ≤ 10_000) :
    let base := baseEpochMintNat init ramp terminal epoch
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ base := by
  dsimp only
  have total := targetCaps_mul_le (effectiveEpochMintNat init ramp terminal bps epoch) weights
  have bound := Nat.mul_le_mul_left (effectiveEpochMintNat init ramp terminal bps epoch) weightBound
  have capped : (weights.map
      (targetEpochCapNat (effectiveEpochMintNat init ramp terminal bps epoch))).sum ≤
      effectiveEpochMintNat init ramp terminal bps epoch := by omega
  exact ⟨capped, Nat.div_le_of_le_mul
    (Nat.mul_comm 10_000 _ ▸ Nat.mul_le_mul_left _ rateBound)⟩

/-- Every epoch's selectable weight fits its stored reservation, including epochs before activation. -/
theorem incentives_effective_weight_le_reservation (active pending activate epoch : UInt64) :
    (effValue active pending activate epoch).toNat ≤ (targetWeightBound active pending activate).toNat := by
  unfold effValue targetWeightBound
  split
  · rename_i selected
    split
    · exact Nat.le_refl _
    · rename_i bounded
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at selected bounded
      have no : ¬ active.toNat < pending.toNat := fun lt =>
        bounded ⟨selected.1, UInt64.lt_iff_toNat_lt.mpr lt⟩
      omega
  · split
    · rename_i reserved
      simp only [Bool.and_eq_true, decide_eq_true_eq] at reserved
      have lt : active < pending := reserved.2
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)
    · exact Nat.le_refl _

/-- Summing effective weights cannot exceed the sum of reservations. -/
theorem incentives_effective_weights_le_reserve (targets : List IncentiveTarget) (epoch : UInt64) :
    (targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).sum ≤
      (targets.map (fun t => (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum := by
  induction targets with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (incentives_effective_weight_le_reservation ..) ih

/-- Replacing one reservation preserves exact accounting and the checked global bound. -/
theorem incentives_weight_reserve_replaced (rest : List Nat) (reserve oldBound newBound : Nat)
    (accounted : reserve = oldBound + rest.sum) (checked : reserve - oldBound + newBound ≤ 10_000) :
    newBound + rest.sum = reserve - oldBound + newBound ∧ newBound + rest.sum ≤ 10_000 := by
  omega

/-- The reservation invariant implies the global cap for the actual target schedules at every epoch. -/
theorem incentives_reserved_global_epoch_cap (targets : List IncentiveTarget) (epoch : UInt64)
    (init ramp terminal bps : Nat) (reserve : Nat)
    (accounted : (targets.map
      (fun t => (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum = reserve)
    (reserved : reserve ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    ((targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).map
      (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  apply incentives_global_epoch_cap_conserved
  · have bound := incentives_effective_weights_le_reserve targets epoch
    omega
  · exact rate

/-- Registry schedules are the target records whose reservation fields the handlers update. -/
abbrev TargetSchedule := IncentiveTarget

def scheduleBound (t : TargetSchedule) : Nat :=
  (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat

def sumBounds (targets : List TargetSchedule) : Nat := (targets.map scheduleBound).sum

/-- Exact reservation accounting, together with the checked global basis-point bound. -/
def TargetRegistryInv (cfgReserve : Nat) (targets : List TargetSchedule) : Prop :=
  cfgReserve = sumBounds targets ∧ cfgReserve ≤ BPS_DEN.toNat

private theorem active_le_scheduleBound (t : TargetSchedule) : t.activeWeight.toNat ≤ scheduleBound t := by
  unfold scheduleBound targetWeightBound
  split
  · rename_i chosen
    have bigger := (Bool.and_eq_true_iff.mp chosen).2
    exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true bigger))
  · exact Nat.le_refl _

/-- Checked transitions mirror genesis insertion, AddTarget, SetWeight, and both target veto actions.
    Permutation lets any registered target be selected without assuming a particular registry order. -/
inductive RegistryStep : Nat → List TargetSchedule → Nat → List TargetSchedule → Prop
  | genesis (r : Nat) (ts : List TargetSchedule) (t : TargetSchedule) :
      t.pendingWeight = 0 → t.pendingActivateEpoch = 0 →
      r + t.activeWeight.toNat ≤ BPS_DEN.toNat →
      RegistryStep r ts (r + t.activeWeight.toNat) (t :: ts)
  | addTarget (r : Nat) (ts : List TargetSchedule) (t : TargetSchedule) :
      t.activeWeight = 0 → t.pendingActivateEpoch ≠ 0 →
      r + scheduleBound t ≤ BPS_DEN.toNat → RegistryStep r ts (r + scheduleBound t) (t :: ts)
  | setWeight (r : Nat) (ts : List TargetSchedule) (old next : TargetSchedule) :
      scheduleBound old ≤ r → r - scheduleBound old + scheduleBound next ≤ BPS_DEN.toNat →
      RegistryStep r (old :: ts) (r - scheduleBound old + scheduleBound next) (next :: ts)
  | vetoAdd (r : Nat) (ts : List TargetSchedule) (old : TargetSchedule) :
      old.activeWeight = 0 → scheduleBound old ≤ r →
      RegistryStep r (old :: ts) (r - scheduleBound old) ts
  | vetoWeight (r : Nat) (ts : List TargetSchedule) (old : TargetSchedule) :
      scheduleBound old ≤ r →
      RegistryStep r (old :: ts) (r - scheduleBound old + old.activeWeight.toNat)
        ({ old with pendingWeight := 0, pendingActivateEpoch := 0 } :: ts)
  | reorder (r : Nat) (ts us : List TargetSchedule) : ts.Perm us → RegistryStep r ts r us

theorem incentives_registry_empty : TargetRegistryInv 0 [] := by
  exact ⟨rfl, by decide⟩

/-- Every checked registry operation preserves exact accounting and the global bound. -/
theorem incentives_registry_step_preserved {r r' : Nat} {ts us : List TargetSchedule}
    (inv : TargetRegistryInv r ts) (step : RegistryStep r ts r' us) : TargetRegistryInv r' us := by
  obtain ⟨accounted, bounded⟩ := inv
  unfold TargetRegistryInv
  cases step with
  | genesis ts t _ idle checked =>
    have bound : scheduleBound t = t.activeWeight.toNat := by
      simp [scheduleBound, targetWeightBound, idle]
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    exact ⟨by omega, checked⟩
  | addTarget ts t _ _ checked =>
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    exact ⟨by omega, checked⟩
  | setWeight ts old next _ checked =>
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    exact ⟨by omega, checked⟩
  | vetoAdd ts old _ _ =>
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    exact ⟨by omega, by omega⟩
  | vetoWeight ts old _ =>
    have active := active_le_scheduleBound old
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    have cleared : scheduleBound { old with pendingWeight := 0, pendingActivateEpoch := 0 } =
        old.activeWeight.toNat := rfl
    rw [cleared]
    exact ⟨by omega, by omega⟩
  | reorder ts us perm =>
    have same : sumBounds ts = sumBounds us := by
      clear accounted bounded
      induction perm with
      | nil => rfl
      | cons t _ ih =>
        simp only [sumBounds, List.map_cons, List.sum_cons] at ih ⊢
        omega
      | swap => simp [sumBounds, Nat.add_left_comm]
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact ⟨accounted.trans same, bounded⟩

inductive RegistryTrace : Nat → List TargetSchedule → Nat → List TargetSchedule → Prop
  | start (r : Nat) (ts : List TargetSchedule) : RegistryTrace r ts r ts
  | step {r r' r'' : Nat} {ts us vs : List TargetSchedule} :
      RegistryTrace r ts r' us → RegistryStep r' us r'' vs → RegistryTrace r ts r'' vs

theorem incentives_registry_trace_preserved {r r' : Nat} {ts us : List TargetSchedule}
    (inv : TargetRegistryInv r ts) (trace : RegistryTrace r ts r' us) : TargetRegistryInv r' us := by
  induction trace with
  | start => exact inv
  | step _ move ih => exact incentives_registry_step_preserved (ih inv) move

/-- From empty genesis, arbitrarily many insertions, reweights and vetoes conserve every epoch's budget. -/
theorem incentives_registry_trace_global_cap {reserve : Nat} {targets : List TargetSchedule}
    (trace : RegistryTrace 0 [] reserve targets) (epoch : UInt64) (init ramp terminal bps : Nat)
    (rate : bps ≤ 10_000) :
    let weights := targets.map
      (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    weights.sum ≤ BPS_DEN.toNat ∧ (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧
      budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  have inv := incentives_registry_trace_preserved incentives_registry_empty trace
  have effective := incentives_effective_weights_le_reserve targets epoch
  have bound : (targets.map
      (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).sum ≤ 10_000 := by
    change reserve = (targets.map (fun t =>
      (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum ∧
      reserve ≤ 10_000 at inv
    exact Nat.le_trans effective (inv.1 ▸ inv.2)
  exact ⟨bound, incentives_global_epoch_cap_conserved init ramp terminal bps epoch.toNat _ bound rate⟩

/-- The birth postcondition starts the registry trace with no reserved weight. -/
theorem incentives_born_registry (s : SvmState) (cfg : AccountView) (born : Born s cfg) :
    TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat [] := by
  rw [born.2.2.2.2.2.2.2.2]
  exact incentives_registry_empty

/-- The genesis loop's immediately active targets form the initial segment of a registry trace. -/
theorem incentives_genesis_registry (targets : List TargetSchedule)
    (idle : ∀ t ∈ targets, t.pendingWeight = 0 ∧ t.pendingActivateEpoch = 0)
    (bounded : sumBounds targets ≤ BPS_DEN.toNat) : RegistryTrace 0 [] (sumBounds targets) targets := by
  induction targets with
  | nil => exact .start 0 []
  | cons t ts ih =>
    obtain ⟨pending, activate⟩ := idle t (by simp)
    have bound : scheduleBound t = t.activeWeight.toNat := by
      simp [scheduleBound, targetWeightBound, activate]
    have total : sumBounds (t :: ts) = t.activeWeight.toNat + sumBounds ts := by
      simp only [sumBounds, List.map_cons, List.sum_cons, bound]
    have tailBound : sumBounds ts ≤ BPS_DEN.toNat := by omega
    have trace := ih (fun u member => idle u (by simp [member])) tailBound
    have move := RegistryStep.genesis (sumBounds ts) ts t pending activate (by omega)
    have result := RegistryTrace.step trace move
    rw [total, Nat.add_comm]
    exact result

/-- Cancellation returns the active reservation, with ordinary natural arithmetic and no wrapping. -/
theorem incentives_veto_reserve_nat (c : IncentiveConfig) (t : TargetSchedule)
    (oldFits : scheduleBound t ≤ c.weightReserve.toNat) (bounded : c.weightReserve.toNat ≤ BPS_DEN.toNat) :
    (vetoWeightReserve c t).toNat = c.weightReserve.toNat - scheduleBound t + t.activeWeight.toNat ∧
    (vetoWeightReserve c t).toNat ≤ BPS_DEN.toNat := by
  have active := active_le_scheduleBound t
  have sub : targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch ≤ c.weightReserve :=
    UInt64.le_iff_toNat_le.mpr oldFits
  have subNat := MathAuto.toNat_sub_eq sub
  have fits : (c.weightReserve -
      targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat + t.activeWeight.toNat <
      2 ^ 64 := by
    rw [subNat]
    change c.weightReserve.toNat - scheduleBound t + t.activeWeight.toNat < 2 ^ 64
    change c.weightReserve.toNat ≤ 10_000 at bounded
    omega
  have eq : (vetoWeightReserve c t).toNat =
      c.weightReserve.toNat - scheduleBound t + t.activeWeight.toNat := by
    unfold vetoWeightReserve
    rw [MathAuto.toNat_add_eq fits, subNat]
    rfl
  refine ⟨eq, ?_⟩
  rw [eq]
  omega

/-- Both target veto actions preserve registry accounting using the compiled handler's `VetoPending` postcondition. -/
theorem incentives_veto_registry_preserved (s s' : SvmState) (cfg prop target : AccountView) (progId : Ptr)
    (post : VetoPending s s' cfg prop target progId)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size)
    (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s (dataPtr target) :: rest)) :
    let kind := (GovProposal.read s (dataPtr prop)).actionKind
    (kind = 0 → TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat rest) ∧
    (kind = 1 → TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, geometry⟩ := post
  obtain ⟨_, _, _, _, _, add, weight⟩ := geometry validCfg validTarget apart
  have accounted := inv.1
  change _ = scheduleBound (IncentiveTarget.read s (dataPtr target)) + sumBounds rest at accounted
  have oldFits : scheduleBound (IncentiveTarget.read s (dataPtr target)) ≤
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat := by omega
  have released := incentives_veto_reserve_nat _ _ oldFits inv.2
  constructor
  · intro kind
    obtain ⟨_, _, zero, _, config, _⟩ := add kind
    rw [config]
    change TargetRegistryInv (vetoWeightReserve _ _).toNat rest
    rw [released.1, zero]
    exact incentives_registry_step_preserved inv (.vetoAdd _ _ _ zero oldFits)
  · intro kind
    obtain ⟨_, _, config, targetEq, _⟩ := weight kind
    rw [config, targetEq]
    refine ⟨?_, released.2⟩
    change (vetoWeightReserve _ _).toNat =
      scheduleBound { (IncentiveTarget.read s (dataPtr target)) with
        pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } + sumBounds rest
    rw [released.1]
    change _ = (IncentiveTarget.read s (dataPtr target)).activeWeight.toNat + sumBounds rest
    omega

/-- Target-indexed claims retain separate cumulative ledgers, only registered keys can claim, and
    `cumMinted` is the running total of all payouts. -/
inductive TargetClaimTrace (keys : List Nat) (cap : Nat → Nat) : (Nat → Nat) → Nat → Prop
  | nil : TargetClaimTrace keys cap (fun _ => 0) 0
  | claim {minted : Nat → Nat} {cumMinted : Nat} (t payout : Nat) :
      TargetClaimTrace keys cap minted cumMinted → t ∈ keys → minted t + payout ≤ cap t →
      TargetClaimTrace keys cap (fun u => if u = t then minted t + payout else minted u) (cumMinted + payout)

private theorem sum_update_of_mem {keys : List Nat} (nodup : keys.Nodup) {t : Nat} (mem : t ∈ keys)
    (minted : Nat → Nat) (payout : Nat) :
    (keys.map (fun u => if u = t then minted t + payout else minted u)).sum =
      (keys.map minted).sum + payout := by
  induction keys with
  | nil => exact absurd mem List.not_mem_nil
  | cons k ks ih =>
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = t
    · subst hk
      have same : (ks.map (fun u => if u = k then minted k + payout else minted u)) = ks.map minted :=
        List.map_congr_left (fun u hu => by
          have ne : u ≠ k := fun eq => notin (eq ▸ hu : k ∈ ks)
          simp [ne])
      simp only [↓reduceIte]
      rw [same]
      omega
    · have inTail : t ∈ ks := (List.mem_cons.mp mem).resolve_left (fun eq => hk eq.symm)
      simp only [hk, ↓reduceIte]
      rw [ih rest inTail]
      omega

theorem incentives_target_claim_trace_bounded {keys : List Nat} {cap minted : Nat → Nat} {cumMinted : Nat}
    (trace : TargetClaimTrace keys cap minted cumMinted) : ∀ target, minted target ≤ cap target := by
  induction trace with
  | nil => exact fun _ => Nat.zero_le _
  | claim t payout _ _ checked ih =>
    intro target
    dsimp only
    split
    · rename_i same
      exact same ▸ checked
    · exact ih target

private theorem sum_map_le (keys : List Nat) {f g : Nat → Nat} (le : ∀ t ∈ keys, f t ≤ g t) :
    (keys.map f).sum ≤ (keys.map g).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le k List.mem_cons_self) (ih fun t mem => le t (List.mem_cons_of_mem _ mem))

/-- The running payout total of a claim trace over distinct registered keys is exactly the per-key sum. -/
theorem incentives_target_claim_trace_exact {keys : List Nat} (nodup : keys.Nodup) {cap minted : Nat → Nat}
    {cumMinted : Nat} (trace : TargetClaimTrace keys cap minted cumMinted) :
    cumMinted = (keys.map minted).sum := by
  induction trace with
  | nil =>
    clear nodup
    induction keys with
    | nil => rfl
    | cons k ks ih => simpa using ih
  | claim t payout _ mem _ ih =>
    rw [sum_update_of_mem nodup mem, ih]

/-- Any number and order of claims across registered target pools pays out exactly the per-key sum, which stays
    below their summed caps and the epoch budget. -/
theorem incentives_target_indexed_global_issuance (keys : List Nat) (nodup : keys.Nodup)
    (weight minted : Nat → Nat) (cumMinted : Nat)
    (init ramp terminal bps epoch : Nat)
    (trace : TargetClaimTrace keys (fun t => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch) (weight t)) minted cumMinted)
    (weights : (keys.map weight).sum ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    cumMinted = (keys.map minted).sum ∧
    cumMinted ≤ (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ∧
    (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ≤ budget ∧
    budget ≤ baseEpochMintNat init ramp terminal epoch := by
  have exact := incentives_target_claim_trace_exact nodup trace
  have bounded := incentives_target_claim_trace_bounded trace
  have sumBound : (keys.map minted).sum ≤ (keys.map (fun t => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch) (weight t))).sum :=
    sum_map_le keys fun t _ => bounded t
  have conserved := incentives_global_epoch_cap_conserved init ramp terminal bps epoch
    (keys.map weight) weights rate
  dsimp only at conserved
  rw [List.map_map] at conserved
  exact ⟨exact, exact ▸ sumBound, conserved⟩

/-- Registry conservation from genesis supplies the weight bound for arbitrary target-indexed claim histories. -/
theorem incentives_genesis_to_target_indexed_issuance (keys : List Nat) (schedule : Nat → TargetSchedule)
    (reserve : Nat) (registry : RegistryTrace 0 [] reserve (keys.map schedule))
    (nodup : keys.Nodup) (init ramp terminal bps : Nat) (epoch : UInt64) (minted : Nat → Nat) (cumMinted : Nat)
    (rate : bps ≤ 10_000)
    (claims : TargetClaimTrace keys (fun key => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch.toNat)
      (effValue (schedule key).activeWeight (schedule key).pendingWeight
        (schedule key).pendingActivateEpoch epoch).toNat) minted cumMinted) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    let caps := keys.map (fun key => targetEpochCapNat budget
      (effValue (schedule key).activeWeight (schedule key).pendingWeight
        (schedule key).pendingActivateEpoch epoch).toNat)
    cumMinted = (keys.map minted).sum ∧ cumMinted ≤ caps.sum ∧ caps.sum ≤ budget ∧
      budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  have conserved := incentives_registry_trace_global_cap registry epoch init ramp terminal bps rate
  dsimp only at conserved
  have weights := conserved.1
  rw [List.map_map] at weights
  exact incentives_target_indexed_global_issuance keys nodup _ minted cumMinted init ramp terminal bps
    epoch.toNat claims weights rate

/-- Pool creation and receipt submission use the same target identity in their stored records. -/
theorem incentives_pool_submission_target_bound
    (birth created submitted claimed : SvmState) (cfg target pool chk receipt : AccountView) (ix progId : Ptr)
    (forfeit : UInt8) (opened : PoolOpened birth created cfg target pool ix progId)
    (sent : Submitted submitted claimed cfg target pool chk receipt progId forfeit)
    (validChk : SpanValid (dataPtr chk) ReceiptCheckpoint.size)
    (validPool : SpanValid (dataPtr pool) EpochPool.size)
    (apart : spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size)
    (above : AboveStack (keyPtr target) 32)
    (fromChk : spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32)
    (fromPool : spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32) :
    (EpochPool.read created (dataPtr pool)).target = readPubkey birth (keyPtr target) ∧
    (EpochPool.read submitted (dataPtr pool)).target = readPubkey submitted (keyPtr target) ∧
    (ReceiptCheckpoint.read claimed (dataPtr chk)).target = readPubkey submitted (keyPtr target) := by
  have poolBound := (opened.2.2.2.2 validPool).2.2.2 above fromPool
  have checkpointBound := (sent.2.2.2.2.2.2.2.2 validChk validPool apart).2.2.2.2.2.2 above fromChk fromPool
  exact ⟨poolBound, sent.2.2.1, checkpointBound⟩

/-- The compiled receipt handler leaves every other target pool's complete record unchanged.
    Its frozen cap, denominator and every pro-rata payout are unchanged. `Submitted` binds the pool and
    checkpoint to the submitted target, while `PoolOpened` binds creation to that target's PDA seeds.
    Distinct seed tuples having distinct PDA addresses is the standard runtime collision-resistance assumption.
    The memory separation premises below are supplied by Solana's account serialization. -/
theorem incentives_cross_target_handler_isolated (input : Ptr) (s s' : SvmState) (other : Ptr)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1)) ∧
      (SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
        spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
        SpanValid other EpochPool.size →
        spansDisjoint other EpochPool.size (dataPtr chk) ReceiptCheckpoint.size →
        spansDisjoint other EpochPool.size (dataPtr pool) EpochPool.size →
        EpochPool.read s' other = EpochPool.read s other ∧
        ∀ score : Nat,
          score * (EpochPool.read s' other).epochMintCap.toNat / (EpochPool.read s' other).totalScore.toNat =
            score * (EpochPool.read s other).epochMintCap.toNat / (EpochPool.read s other).totalScore.toNat) := by
  obtain ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info, ?_⟩
  intro validChk validPool disjoint validOther fromChk fromPool
  obtain ⟨_, _, _, _, _, _, _, _, update⟩ := info
  have only := (update validChk validPool disjoint).1
  have same := WritesOnly.pool_kept only validOther (by
    intro w member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact fromChk
    · exact fromPool)
  exact ⟨same, fun _ => by rw [same]⟩

/-- The compiled reweight operation subtracts the old reservation and adds the new maximum exactly,
    with checked subtraction/addition and a global 10,000 bps guard. -/
theorem incentives_setWeight_reserve_accounted (cfg target : AccountView) (progId pData : Ptr)
    (newValue cur activation proposal : UInt64) (graceOver : Bool) (s s' : SvmState)
    (_validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (_validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (_apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (h : applySetWeight cfg target progId pData newValue cur activation proposal graceOver s = .ok () s') :
    let c := IncentiveConfig.read s (dataPtr cfg)
    let t := IncentiveTarget.read s (dataPtr target)
    let oldBound := targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch
    let active := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
    let newBound := if newValue > active then newValue else active
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat =
      c.weightReserve.toNat - oldBound.toNat + newBound.toNat ∧
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat ≤ 10_000 := by
  unfold applySetWeight checkRec promotable at h
  simp only [bind_assoc] at h
  svm_symexec h
  have value : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve =
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve -
        targetWeightBound (IncentiveTarget.read s (dataPtr target)).activeWeight
          (IncentiveTarget.read s (dataPtr target)).pendingWeight
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch +
        (if newValue > effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
            (IncentiveTarget.read s (dataPtr target)).pendingWeight
            (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch cur then newValue
        else effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
          (IncentiveTarget.read s (dataPtr target)).pendingWeight
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch cur) := by
    svm_struct_update
  rw [value]
  constructor
  · have sum := MathAuto.toNat_add_eq hadd
    rw [MathAuto.toNat_sub_eq hsub] at sum
    exact sum
  · exact UInt64.le_iff_toNat_le.mp (by assumption)

/-- The compiled AddTarget writes exactly the reservation needed by its new timelocked target. -/
theorem incentives_addTarget_registry_preserved (cfg target : AccountView) (progId pData : Ptr)
    (count maxTargets weight activate proposal : UInt64) (kind : UInt8) (s s' : SvmState)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (activation : activate ≠ 0) (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat rest)
    (h : applyAddTarget cfg target progId pData count maxTargets weight activate proposal kind s = .ok () s') :
    TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest) := by
  unfold applyAddTarget checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h
  have reserve : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve =
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve + weight := by svm_struct_update
  have active : (IncentiveTarget.read s' (dataPtr target)).activeWeight = 0 := by svm_struct_update
  have pending : (IncentiveTarget.read s' (dataPtr target)).pendingWeight = weight := by svm_struct_update
  have epoch : (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch = activate := by svm_struct_update
  have bound : scheduleBound (IncentiveTarget.read s' (dataPtr target)) = weight.toNat := by
    unfold scheduleBound targetWeightBound
    rw [active, pending, epoch]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    split
    · rfl
    · rename_i zero
      have nonpos : weight.toNat ≤ 0 := Nat.le_of_not_lt fun pos =>
        zero ⟨activation, UInt64.lt_iff_toNat_lt.mpr pos⟩
      have eq : weight.toNat = 0 := by omega
      exact eq.symm
  have sum := MathAuto.toNat_add_eq hadd
  have checked := UInt64.le_iff_toNat_le.mp hreq_6
  rw [sum] at checked
  have reserveNat : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat =
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat + weight.toNat :=
    (congrArg UInt64.toNat reserve).trans sum
  rw [reserveNat]
  rw [← bound] at checked ⊢
  apply incentives_registry_step_preserved inv (.addTarget _ _ _ active ?_ checked)
  rw [epoch]
  exact activation

/-- The compiled SetWeight replaces the old target reservation with its new selectable maximum. -/
theorem incentives_setWeight_registry_preserved (cfg target : AccountView) (progId pData : Ptr)
    (weight cur activate proposal : UInt64) (grace : Bool) (s s' : SvmState)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (activation : activate ≠ 0) (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s (dataPtr target) :: rest))
    (h : applySetWeight cfg target progId pData weight cur activate proposal grace s = .ok () s') :
    TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest) := by
  have reserve := incentives_setWeight_reserve_accounted cfg target progId pData weight cur activate proposal grace
    s s' validCfg validTarget apart h
  unfold applySetWeight checkRec promotable at h
  simp only [bind_assoc] at h
  svm_symexec h
  have active : (IncentiveTarget.read s' (dataPtr target)).activeWeight =
      effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
        (IncentiveTarget.read s (dataPtr target)).pendingWeight
        (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch cur := by svm_struct_update
  have pending : (IncentiveTarget.read s' (dataPtr target)).pendingWeight = weight := by svm_struct_update
  have epoch : (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch = activate := by svm_struct_update
  have bound : scheduleBound (IncentiveTarget.read s' (dataPtr target)) =
      (if weight > effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
          (IncentiveTarget.read s (dataPtr target)).pendingWeight
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch cur then weight
        else effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
          (IncentiveTarget.read s (dataPtr target)).pendingWeight
          (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch cur).toNat := by
    unfold scheduleBound targetWeightBound
    rw [active, pending, epoch]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    split
    · rename_i chosen
      rw [ite_eq_left chosen.2]
    · rename_i denied
      rw [ite_eq_right (fun larger => denied ⟨activation, larger⟩)]
  have accounted := inv.1
  change _ = scheduleBound (IncentiveTarget.read s (dataPtr target)) + sumBounds rest at accounted
  have oldFits : scheduleBound (IncentiveTarget.read s (dataPtr target)) ≤
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat := by omega
  have update := reserve.1
  change _ = _ - scheduleBound (IncentiveTarget.read s (dataPtr target)) + _ at update
  rw [← bound] at update
  rw [update]
  exact incentives_registry_step_preserved inv (.setWeight _ _ _ _ oldFits (update ▸ reserve.2))

end Percolator.Verify.TypedIncentivesSpecs
