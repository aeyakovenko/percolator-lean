import Percolator.Incentives.Audit.History

/-!
Four old promises of `Audit/Incentives.lean` (before 24d7cf01) about pools, from the history sentences. Each new
sentence is a hypothesis. They are about states reached from a fresh deployment; the old ones were about any state
with their invariant.

The last clause of the old `PoolScoreLedger`, that a claim that is due stays within the cap, is `ClaimNeverShort`.

`UnclaimedScoresFit` and `PoolNotEarly` are new sentences: the pages did not say either before.

The voted rate after the epoch has ended. The old `GlobalIssuanceCap` said it for pools whose caps are within the
rate (`within_voted_rate`). `after_the_epoch` joins `RunningEpochAtItsRate` with `PoolsKept`: the pools that existed at
a moment of the epoch stay within the rate of that moment for ever. NOT said by any page: that no further pool of that
epoch appears after the last such moment in a way the rate does not cover. A later vote overwrites the rate, so no
sentence about one state can say it.
-/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator.Incentives
namespace OldIncentives

/-- Old `PoolScoreState` and `PoolScoreLedger`: all unclaimed scores of a pool fit together, and nothing is minted
before claims open. -/
theorem pool_score_state (fit : UnclaimedScoresFit) (early : PoolNotEarly) (dep : Deployment) (c : Chain)
    (pool : Pubkey) (chks : List Pubkey) (reached : Reached entry dep c) (is : PoolIn c dep.progId pool)
    (nodup : chks.Nodup)
    (listed : ∀ k ∈ chks, IsRecord (c.acctOrEmpty k) dep.progId ReceiptCheckpoint.size CHECKPOINT ∧
      (checkpointAt c k).cfg = (poolAt c pool).cfg ∧ (checkpointAt c k).target = (poolAt c pool).target ∧
      (checkpointAt c k).lastEpoch = (poolAt c pool).epoch ∧ (checkpointAt c k).hasClaimed = 0) :
    let p := poolAt c pool
    let scores := (chks.map fun k => (checkpointAt c k).epochScore.toNat).sum
    (c.slot.toNat < claimOpen (configAt c p.cfg) p.epoch.toNat → p.totalMinted.toNat = 0) ∧
    scores ≤ p.totalScore.toNat ∧
    p.totalMinted.toNat * p.totalScore.toNat + scores * p.epochMintCap.toNat ≤
      p.totalScore.toNat * p.epochMintCap.toNat := by
  intro p scores
  exact ⟨(early dep c pool reached is).2.2, fit dep c pool chks reached is nodup listed⟩

/-- Old `EpochCapState`: there is no pool of an epoch that has not started. -/
theorem no_pool_before_its_epoch (early : PoolNotEarly) (dep : Deployment) (c : Chain) (cfg : Pubkey)
    (epoch : UInt64) (reached : Reached entry dep c)
    (unstarted : c.slot.toNat < (configAt c cfg).genesisSlot.toNat ∨
      epochAt (configAt c cfg) c.slot < epoch.toNat) :
    ¬∃ pool, PoolIn c dep.progId pool ∧ (poolAt c pool).cfg = cfg ∧ (poolAt c pool).epoch = epoch := by
  rintro ⟨pool, is, mine, rfl⟩
  have facts := early dep c pool reached is
  dsimp only at facts
  rw [mine] at facts
  omega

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
    split
    all_goals split
    · exact Nat.le_refl _
    · rename_i h n
      have : ¬t.activeWeight.toNat < t.pendingWeight.toNat := fun lt => n ⟨h.1, UInt64.lt_iff_toNat_lt.mpr lt⟩
      omega
    · rename_i h
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h.2)
    · exact Nat.le_refl _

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

/-- Old `GlobalIssuanceCap`: the pools of one epoch over distinct targets are within the schedule, and if each pool's
cap is its target's share of the voted rate, they are together within that rate, for any epoch. -/
theorem within_voted_rate (whole : WeightsWithinWhole) (schedule : EpochWithinSchedule) (dep : Deployment)
    (c : Chain) (cfg : Pubkey) (epoch : UInt64) (pools : List Pubkey) (rate : Nat) (le : rate ≤ FULL)
    (reached : Reached entry dep c) (rec : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG)
    (nodup : (pools.map fun k => (poolAt c k).target).Nodup)
    (here : ∀ k ∈ pools, PoolIn c dep.progId k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch)
    (targets : ∀ k ∈ pools,
      IsRecord (c.acctOrEmpty (poolAt c k).target) dep.progId IncentiveTarget.size TARGET ∧
      (IncentiveTarget.readBytes (c.acctOrEmpty (poolAt c k).target).data).cfg = cfg) :
    let most := scheduled (configAt c cfg) epoch.toNat
    let budget := most * rate / FULL
    let weight (k : Pubkey) :=
      let t := IncentiveTarget.readBytes (c.acctOrEmpty (poolAt c k).target).data
      (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch.toNat).toNat
    (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ most ∧
    (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ most ∧
    most ≤ (configAt c cfg).terminalEpochMint.toNat ∧ budget ≤ most ∧
    ((∀ k ∈ pools, (poolAt c k).epochMintCap.toNat ≤ budget * weight k / FULL ∧
        (poolAt c k).totalMinted.toNat ≤ (poolAt c k).epochMintCap.toNat) →
      (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ budget ∧
      (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ budget) := by
  intro most budget weight
  have apart : pools.Nodup := List.Pairwise.of_map _ (fun a b differ same => differ (same ▸ rfl)) nodup
  obtain ⟨caps, minted⟩ := schedule dep c cfg epoch pools reached apart here
  refine ⟨caps, minted, Nat.min_le_left .., Nat.div_le_of_le_mul (Nat.mul_comm most FULL ▸ Nat.mul_le_mul_left _ le), fun within => ?_⟩
  have weights := weights_within whole dep c cfg (pools.map fun k => (poolAt c k).target) reached nodup rec
    (fun t member => by
      obtain ⟨k, listed, rfl⟩ := List.mem_map.mp member
      exact targets k listed) epoch.toNat
  rw [List.map_map] at weights
  have slices := slices_within budget (pools.map weight) weights
  rw [List.map_map] at slices
  have sum_le : ∀ (L : List Pubkey) (f g : Pubkey → Nat), (∀ k ∈ L, f k ≤ g k) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g h
    induction L with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self) (ih fun k m => h k (List.mem_cons_of_mem _ m))
  have capped := Nat.le_trans (sum_le pools _ _ fun k listed => (within k listed).1) slices
  exact ⟨capped, Nat.le_trans (sum_le pools _ _ fun k listed => (within k listed).2) capped⟩

/-- The pools that existed at a moment of their epoch stay within the rate in force at that moment, in every later
state. -/
theorem after_the_epoch (running : RunningEpochAtItsRate) (kept : PoolsKept) (dep : Deployment) (b c : Chain)
    (history : List TxEntry) (cfg : Pubkey) (epoch : UInt64) (pools : List Pubkey) (reached : Reached entry dep b)
    (path : HistoryPath (EntryStep dep) b history c) (nodup : pools.Nodup)
    (here : ∀ k ∈ pools, PoolIn b dep.progId k ∧ (poolAt b k).cfg = cfg ∧ (poolAt b k).epoch = epoch)
    (now : epoch.toNat = epochAt (configAt b cfg) b.slot) :
    let a := configAt b cfg
    let most := scheduled a epoch.toNat *
      (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat / FULL
    (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ most := by
  intro a most
  have same : (pools.map fun k => (poolAt c k).epochMintCap.toNat) =
      pools.map fun k => (poolAt b k).epochMintCap.toNat :=
    List.map_congr_left fun k listed => by
      rw [(kept dep b c history k reached path (here k listed).1).2.2.2.2.1]
  rw [same]
  exact (running dep b cfg epoch pools reached nodup here now).1

#print axioms after_the_epoch
#print axioms pool_score_state
#print axioms no_pool_before_its_epoch
#print axioms within_voted_rate

end OldIncentives
