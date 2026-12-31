import Percolator.Incentives.Proofs.Ran
import Percolator.Incentives.Proofs.TargetsKept
import Percolator.Incentives.Proofs.Checkpoints

/-!
# Percolator.Incentives.Proofs.Twice

No slot of a receipt is counted twice, and no checkpoint claims an epoch twice.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

theorem claimOpen_lt (c : IncentiveConfig) {a b : Nat}
    (opens : claimOpen c a < claimOpen c b) : a < b := by
  refine Nat.lt_of_not_le fun le => Nat.not_le_of_lt opens ?_
  unfold claimOpen epochStart
  have := Nat.mul_le_mul_right c.epochLenSlots.toNat (Nat.add_le_add_right le 1)
  omega

theorem claimOpen_same {a b : IncentiveConfig} (kept : Kept a b) (e : Nat) : claimOpen b e = claimOpen a e := by
  unfold claimOpen epochStart
  rw [kept]

theorem epochStart_same {a b : IncentiveConfig} (kept : Kept a b) (e : Nat) : epochStart b e = epochStart a e := by
  unfold epochStart
  rw [kept]

theorem epochStart_mono (c : IncentiveConfig) {a b : Nat} (le : a ≤ b) : epochStart c a ≤ epochStart c b := by
  unfold epochStart
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem path_slot {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) a es b) : a.slot.toNat ≤ b.slot.toNat := by
  induction path with
  | nil => exact Nat.le_refl _
  | entry step _ ih =>
    refine Nat.le_trans (Nat.le_of_eq ?_) ih
    cases step with
    | ours => rfl
    | other _ _ clock => rw [clock]
  | reap _ ih => exact ih
  | time slot _ _ ih => exact Nat.le_trans slot ih

/-- An invariant that every instruction and every step which leaves checkpoints alone keeps, holds at the end. -/
theorem carried {dep : Deployment} {P : Chain → Prop} {k : Pubkey}
    (step : ∀ c c', Reached entry dep c → ChkStep dep.progId k c c' → c.slot.toNat ≤ c'.slot.toNat →
      (∀ cfg, IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
        IsRecord (c'.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG ∧
          Kept (configAt c cfg) (configAt c' cfg)) → P c → P c')
    {a b : Chain} {es : List TxEntry} (path : HistoryPath (EntryStep dep) a es b) (reached : Reached entry dep a)
    (start : P a) : P b := by
  have fixed : ∀ {x y : Chain} {fs : List TxEntry}, Reached entry dep x → HistoryPath (EntryStep dep) x fs y →
      ∀ cfg, IsRecord (x.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
        IsRecord (y.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG ∧ Kept (configAt x cfg) (configAt y cfg) :=
    fun reached path cfg record => scheduleFixed dep _ _ _ cfg reached path record
  have notSystem := reached.2.1
  have same := reached.1
  induction path with
  | nil => exact start
  | @entry a b _ e _ one _ ih =>
    have path : HistoryPath (EntryStep dep) a [e] b := .entry one (.nil _)
    have next : Reached entry dep b := reached_after reached path
    refine ih next (step a b reached ?_ (path_slot path) (fixed reached path) start)
    cases e with
    | ours ms sg ix calls => exact (ours_step dep same notSystem a b one).chk notSystem k
    | other p => exact .still ((other_still dep notSystem a b p one k).1.rec claimed_chk)
  | @reap a _ _ _ ih =>
    have path : HistoryPath (EntryStep dep) a [] (reapZeroLamportAccounts a) := .reap (.nil _)
    have next : Reached entry dep (reapZeroLamportAccounts a) := reached_after reached path
    exact ih next (step a _ reached (.still ((reap_still dep notSystem a k).rec claimed_chk)) (path_slot path)
      (fixed reached path) start)
  | @time a b _ _ slot accts _ ih =>
    have path : HistoryPath (EntryStep dep) a [] b := .time slot accts (.nil _)
    have next : Reached entry dep b := reached_after reached path
    refine ih next (step a b reached (.still ((still_same ?_).rec claimed_chk)) slot (fixed reached path) start)
    simp only [Chain.acctOrEmpty, accts]

/-! ### Slots -/

/-- What a submission that counted the slots before `to` in the epoch `e` leaves: the checkpoint remembers `to`, or
the claims of `e` are open, so that only later epochs can still be scored. -/
def Counted' (pid cfg receipt k : Pubkey) (e to : Nat) (c : Chain) : Prop :=
  IsRecord (c.acctOrEmpty cfg) pid IncentiveConfig.size CONFIG ∧
  (claimOpen (configAt c cfg) e ≤ c.slot.toNat ∨
    (Chk pid c k ∧ (c.acctOrEmpty k).lamports ≠ 0 ∧ (chkAt c k).cfg = cfg ∧ (chkAt c k).receiptKey = receipt ∧
      e ≤ (chkAt c k).lastEpoch.toNat ∧ to ≤ (chkAt c k).lastCountedSlot.toNat))

theorem counted_step {dep : Deployment} {cfg receipt k : Pubkey} {e to : Nat} (c c' : Chain)
    (step : ChkStep dep.progId k c c') (slot : c.slot.toNat ≤ c'.slot.toNat)
    (fixed : ∀ g, IsRecord (c.acctOrEmpty g) dep.progId IncentiveConfig.size CONFIG →
      IsRecord (c'.acctOrEmpty g) dep.progId IncentiveConfig.size CONFIG ∧ Kept (configAt c g) (configAt c' g))
    (before : Counted' dep.progId cfg receipt k e to c) : Counted' dep.progId cfg receipt k e to c' := by
  obtain ⟨active, open_⟩ := before
  obtain ⟨active', kept⟩ := fixed cfg active
  refine ⟨active', ?_⟩
  rw [claimOpen_same kept]
  rcases open_ with opened | ⟨is, live, mine, names, epoch, counted⟩
  · exact .inl (Nat.le_trans opened slot)
  have chkData : ∀ x : Chain, (x.acctOrEmpty k).data = (c.acctOrEmpty k).data → chkAt x k = chkAt c k :=
    fun x data => by unfold chkAt; rw [data]
  cases step with
  | still same =>
    obtain ⟨is', data, live'⟩ := same.keep is live
    exact .inr ⟨is', live', chkData _ data ▸ mine, chkData _ data ▸ names, chkData _ data ▸ epoch,
      chkData _ data ▸ counted⟩
  | submit d ok program key =>
    subst key
    obtain ⟨-, -, -, -, -, -, -, ready, -⟩ := submit_onlyIf d ok
    obtain ⟨-, -, -, marker, cfgEq, -, receiptEq, -, lastEpoch, -, -, lastSlot, data, -⟩ := submit_scores d ok
    obtain ⟨record, wasCfg, -, wasReceipt, later, -⟩ := ready
    have written := rec_written ok record data marker
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [now_data ok data]
      rfl
    have was : chkAt d.c d.chk.key = d.chk.before := rfl
    rw [was] at mine names epoch counted
    refine .inr ⟨program ▸ written.1, written.2, ?_, ?_, ?_, ?_⟩
    · rw [now, cfgEq, ← wasCfg]
      exact mine
    · rw [now, receiptEq, ← wasReceipt]
      exact names
    · rw [now, lastEpoch]
      exact Nat.le_trans epoch (UInt64.le_iff_toNat_le.mp later)
    · rw [now, lastSlot]
      have seen : to ≤ d.seen := counted
      split
      · rename_i added
        have more : d.«from» < d.«to» := by
          refine Nat.lt_of_not_le fun le => Nat.not_lt_of_le (Nat.le_of_eq ?_) added
          have none : d.cut - d.«from» = 0 ∧ d.«to» - d.cut = 0 := by
            unfold Submit.cut
            omega
          unfold Submit.added Submit.points
          rw [none.1, none.2, Nat.mul_zero, Nat.mul_zero, Nat.zero_div]
        have : d.seen ≤ d.«from» := Nat.le_max_right _ _
        omega
      · exact seen
  | claim d ok program key =>
    subst key
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d ok
    obtain ⟨after, data, -⟩ := claim_effect d ok
    have written := rec_written ok record data (claim_chkMark d ok)
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [now_data ok data]
      rfl
    have was : chkAt d.c d.chk.key = d.chk.before := rfl
    rw [was] at mine names epoch counted
    refine .inr ⟨program ▸ written.1, written.2, ?_⟩
    rw [now, after]
    exact ⟨mine, names, epoch, counted⟩
  | close d ok program key =>
    subst key
    obtain ⟨-, -, -, -, -, -, -, -, k', owner, -, expired, -⟩ := closeCheckpoint_onlyIf d ok
    refine .inl ?_
    have was : chkAt d.c d.chk.key = d.chk.before := rfl
    rw [was] at mine epoch
    have schedule : configAt d.c cfg = d.cfg.before := by
      rw [← mine, k']
      rfl
    rw [schedule]
    refine Nat.le_trans ?_ (Nat.le_trans expired slot)
    unfold claimOpen epochStart
    have := Nat.mul_le_mul_right d.cfg.before.epochLenSlots.toNat (Nat.add_le_add_right epoch 1)
    omega
  | opened d ok program key =>
    subst key
    obtain ⟨-, -, -, -, -, -, -, -, -, unused⟩ := openCheckpoint_onlyIf d ok
    refine absurd is fun r => ?_
    have size : (d.c.acctOrEmpty d.chk.key).data.size = 0 := unused.2
    exact absurd (size.symm.trans r.2.1) (by decide)

private def NoSlotTwiceOk : Prop := ∀ (dep : Deployment) (d₁ d₂ : Submit), Later dep d₁ d₂ → d₁.ok → d₂.ok →
  d₁.cfg.key = d₂.cfg.key → d₁.receipt.key = d₂.receipt.key → 0 < d₁.added → d₁.to ≤ d₂.from

private theorem noSlotTwice_ok : NoSlotTwiceOk := by
  intro dep d₁ d₂ ⟨reached, one, two, between, path⟩ ok₁ ok₂ sameCfg sameReceipt added
  obtain ⟨program₁, step₁⟩ := one
  obtain ⟨program₂, -⟩ := two
  have allowed₁ := submit_onlyIf d₁ ok₁
  have allowed₂ := submit_onlyIf d₂ ok₂
  obtain ⟨-, -, -, -, -, -, matching₁, ready₁, -, -, -, early₁, -⟩ := allowed₁
  obtain ⟨-, -, -, -, -, -, matching₂, ready₂, -, -, -, early₂, -⟩ := allowed₂
  have active₁ : IsRecord (d₁.c.acctOrEmpty d₁.cfg.key) dep.progId IncentiveConfig.size CONFIG :=
    program₁ ▸ matching₁.1.1
  have one₁ : HistoryPath (EntryStep dep) d₁.c [.ours d₁.metas d₁.sg d₁.ix d₁.calls] d₁.committed :=
    .entry step₁ (.nil _)
  have next : Reached entry dep d₁.committed := reached_after reached one₁
  have reached₂ : Reached entry dep d₂.c := reached_after next path
  -- what `d₁` leaves
  obtain ⟨-, -, -, marker, cfgEq, -, receiptEq, -, lastEpoch, -, -, lastSlot, data, -⟩ := submit_scores d₁ ok₁
  obtain ⟨record₁, -⟩ := ready₁
  have written := rec_written ok₁ record₁ data marker
  have now : chkAt d₁.committed d₁.chk.key = d₁.chk.after := by
    unfold chkAt
    rw [now_data ok₁ data]
    rfl
  have fixed₁ := scheduleFixed dep d₁.c d₁.committed _ d₁.cfg.key reached one₁ active₁
  have start : Counted' dep.progId d₁.cfg.key d₁.receipt.key d₁.chk.key d₁.pool.before.epoch.toNat d₁.«to»
      d₁.committed := by
    refine ⟨fixed₁.1, .inr ⟨program₁ ▸ written.1, written.2, ?_, ?_, ?_, ?_⟩⟩
    · rw [now, cfgEq]
    · rw [now, receiptEq]
    · rw [now, lastEpoch]
      exact Nat.le_refl _
    · rw [now, lastSlot, ite_eq_left added]
      exact Nat.le_refl _
  have end_ := carried (fun c c' _ => counted_step c c') path next start
  obtain ⟨-, opened⟩ := end_
  -- what `d₂` finds
  have schedule : Kept (configAt d₁.c d₁.cfg.key) (configAt d₂.c d₁.cfg.key) :=
    (scheduleFixed dep d₁.c d₂.c _ d₁.cfg.key reached (.entry step₁ path) active₁).2
  have cfg₁ : configAt d₁.c d₁.cfg.key = d₁.cfg.before := rfl
  have cfg₂ : configAt d₂.c d₁.cfg.key = d₂.cfg.before := by
    rw [sameCfg]
    rfl
  rw [cfg₁, cfg₂] at schedule
  have toLe : d₁.«to» ≤ epochStart d₁.cfg.before (d₁.pool.before.epoch.toNat + 1) := Nat.min_le_right _ _
  rcases opened with opened | ⟨is, -, -, -, -, counted⟩
  · rw [cfg₂] at opened
    have later : d₁.pool.before.epoch.toNat < d₂.pool.before.epoch.toNat := by
      exact claimOpen_lt d₂.cfg.before (Nat.lt_of_le_of_lt opened early₂)
    have start₂ : epochStart d₂.cfg.before d₂.pool.before.epoch.toNat ≤ d₂.«from» :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    refine Nat.le_trans toLe (Nat.le_trans ?_ start₂)
    rw [← epochStart_same schedule]
    exact epochStart_mono _ later
  · obtain ⟨record₂, wasCfg₂, -, wasReceipt₂, -⟩ := ready₂
    have canonical (c : Chain) (r : Reached entry dep c) (k : Pubkey)
        (is : IsRecord (c.acctOrEmpty k) dep.progId ReceiptCheckpoint.size CHECKPOINT) :
        AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes (chkAt c k).cfg ++
          pubkeyToBytes (chkAt c k).receiptKey) dep.progId k := (recordsAtTheirAddress dep c r k).2.1 is
    have first := canonical d₁.committed next d₁.chk.key ⟨written.2, program₁ ▸ written.1⟩
    have second := canonical d₂.c reached₂ d₂.chk.key (program₂ ▸ record₂)
    have was₂ : chkAt d₂.c d₂.chk.key = d₂.chk.before := rfl
    rw [now, cfgEq, receiptEq] at first
    rw [was₂, wasCfg₂, wasReceipt₂, ← sameCfg, ← sameReceipt] at second
    have key : d₂.chk.key = d₁.chk.key := AtCanonical.unique second first
    rw [← key] at counted
    exact Nat.le_trans counted (Nat.le_max_right _ _)

/-! ### Claims -/

/-- What a claim of the epoch `e` leaves: claims of `e` are open, and a checkpoint of `cfg` at `k` is claimed, has no
score or is of another epoch. -/
def Spent (pid cfg k : Pubkey) (e : UInt64) (c : Chain) : Prop :=
  IsRecord (c.acctOrEmpty cfg) pid IncentiveConfig.size CONFIG ∧
  claimOpen (configAt c cfg) e.toNat ≤ c.slot.toNat ∧
  (Chk pid c k → (chkAt c k).cfg = cfg →
    (chkAt c k).lastEpoch ≠ e ∨ (chkAt c k).hasClaimed = 1 ∨ (chkAt c k).epochScore = 0)

theorem spent_step {dep : Deployment} {cfg k : Pubkey} {e : UInt64} (c c' : Chain)
    (step : ChkStep dep.progId k c c') (slot : c.slot.toNat ≤ c'.slot.toNat)
    (fixed : ∀ g, IsRecord (c.acctOrEmpty g) dep.progId IncentiveConfig.size CONFIG →
      IsRecord (c'.acctOrEmpty g) dep.progId IncentiveConfig.size CONFIG ∧ Kept (configAt c g) (configAt c' g))
    (before : Spent dep.progId cfg k e c) : Spent dep.progId cfg k e c' := by
  obtain ⟨active, opened, spent⟩ := before
  obtain ⟨active', kept⟩ := fixed cfg active
  refine ⟨active', ?_, ?_⟩
  · rw [claimOpen_same kept]
    exact Nat.le_trans opened slot
  cases step with
  | still same =>
    intro is mine
    obtain ⟨was, data⟩ := same.back is
    have equal : chkAt c' k = chkAt c k := by unfold chkAt; rw [data]
    rw [equal] at mine ⊢
    exact spent was mine
  | submit d ok program key =>
    subst key
    obtain ⟨-, -, -, -, -, -, matching, ready, -, -, -, early, -⟩ := submit_onlyIf d ok
    obtain ⟨-, -, -, -, cfgEq, -, -, -, lastEpoch, -, -, -, data, -⟩ := submit_scores d ok
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [now_data ok data]
      rfl
    intro _ mine
    rw [now, cfgEq] at mine
    rw [now, lastEpoch]
    refine .inl fun equal => ?_
    have schedule : configAt d.c cfg = d.cfg.before := by
      rw [← mine]
      rfl
    rw [schedule] at opened
    rw [equal] at early
    omega
  | claim d ok program key =>
    subst key
    obtain ⟨after, data, -⟩ := claim_effect d ok
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [now_data ok data]
      rfl
    intro _ _
    rw [now, after]
    exact .inr (.inl rfl)
  | close d ok program key =>
    subst key
    obtain ⟨closed, -⟩ := closeCheckpoint_effect d ok
    intro is
    have size : (d.committed.acctOrEmpty d.chk.key).data.size = 0 := closed.2.1
    exact absurd (size.symm.trans is.2.1) (by decide)
  | opened d ok program key =>
    subst key
    obtain ⟨new, survives, -, -, -, -, -, -, -, score, -⟩ := openCheckpoint_effect d ok
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [show d.committed.acctOrEmpty d.chk.key = d.chk.new from (d.after_survivor ok survives).symm]
      rfl
    intro _ _
    rw [now]
    exact .inr (.inr score)

private def NoClaimTwiceOk : Prop := ∀ (dep : Deployment) (d₁ d₂ : Claim), Later dep d₁ d₂ → d₁.ok → d₂.ok →
  d₁.cfg.key = d₂.cfg.key → d₁.chk.key = d₂.chk.key → d₁.chk.before.lastEpoch = d₂.chk.before.lastEpoch → False

private theorem noClaimTwice_ok : NoClaimTwiceOk := by
  intro dep d₁ d₂ ⟨reached, one, two, between, path⟩ ok₁ ok₂ sameCfg sameChk sameEpoch
  obtain ⟨program₁, step₁⟩ := one
  obtain ⟨program₂, -⟩ := two
  have allowed₁ := claim_onlyIf d₁ ok₁
  have allowed₂ := claim_onlyIf d₂ ok₂
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, cfgRecord, -, record₁, -, chkCfg₁, -, -, last₁, -, -, opened⟩,
      -, -, -, -, -⟩ := allowed₁
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, record₂, -, chkCfg₂, -, -, -, fresh, score, -⟩,
      -, -, -, -, -⟩ := allowed₂
  have active₁ : IsRecord (d₁.c.acctOrEmpty d₁.cfg.key) dep.progId IncentiveConfig.size CONFIG :=
    program₁ ▸ cfgRecord
  have one₁ : HistoryPath (EntryStep dep) d₁.c [.ours d₁.metas d₁.sg d₁.ix d₁.calls] d₁.committed :=
    .entry step₁ (.nil _)
  have next : Reached entry dep d₁.committed := reached_after reached one₁
  have fixed₁ := scheduleFixed dep d₁.c d₁.committed _ d₁.cfg.key reached one₁ active₁
  have start : Spent dep.progId d₁.cfg.key d₁.chk.key d₁.pool.before.epoch d₁.committed := by
    have was : configAt d₁.c d₁.cfg.key = d₁.cfg.before := rfl
    refine ⟨fixed₁.1, ?_, ?_⟩
    · rw [claimOpen_same fixed₁.2, was]
      exact Nat.le_trans opened (path_slot one₁)
    intro _ _
    obtain ⟨after, data, -⟩ := claim_effect d₁ ok₁
    have now : chkAt d₁.committed d₁.chk.key = d₁.chk.after := by
      unfold chkAt
      rw [now_data ok₁ data]
      rfl
    rw [now, after]
    exact .inr (.inl rfl)
  obtain ⟨-, -, spent⟩ := carried (fun c c' _ => spent_step c c') path next start
  have was₂ : chkAt d₂.c d₂.chk.key = d₂.chk.before := rfl
  have is : Chk dep.progId d₂.c d₁.chk.key := by
    rw [sameChk]
    exact program₂ ▸ record₂.2
  have found := spent is (by rw [sameChk, was₂, chkCfg₂, sameCfg])
  rw [sameChk, was₂] at found
  rcases found with other | claimed | none
  · exact other (by rw [← sameEpoch, last₁])
  · exact absurd (fresh.symm.trans claimed) (by decide)
  · rw [none] at score
    exact absurd score (by decide)

theorem noSlotTwice : NoSlotTwice := by
  intro dep d₁ d₂ later sameCfg sameReceipt added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, later', ok₁, ok₂⟩ := later_ran later
  exact (noSlotTwice_ok dep _ _ later' ok₁ ok₂ sameCfg sameReceipt added :)

#print axioms noSlotTwice
theorem noClaimTwice : NoClaimTwice := by
  intro dep d₁ d₂ later sameCfg sameChk sameEpoch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, later', ok₁, ok₂⟩ := later_ran later
  exact noClaimTwice_ok dep _ _ later' ok₁ ok₂ sameCfg sameChk sameEpoch

#print axioms noClaimTwice

end Percolator.Incentives
