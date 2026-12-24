import Percolator.Reward.Proofs.ClaimArrives
import Percolator.Reward.Proofs.StartEpochRealCore

/-!
`FeeFundedStartEpochViaCore` (old `Reward/CrossAudit.lean`), part 2: with fees owed to the reward and the real Core,
`StartEpoch` succeeds, claims all that is owed and opens an epoch with a pot that is not empty; the fees arrive.
Part 1 is about Core's `ClaimReward` alone. Weaker than the old sentence: what the call leaves in the market, the dex
and the dex vault is said on Core's page `ClaimReward`, not for `StartEpoch`.
-/
set_option autoImplicit false

namespace Derive.FeeFundedStart

open LeanSVM LeanSVM.Verify Percolator Percolator.Reward Percolator.Reward.Audit.StartEpoch

theorem old_feeFundedStart (d : Call) (may : d.Allowed) (grants : d.Grants) (live : d.live)
    (owed : d.market.before.rewardAccrued ≠ 0) (would : d.CoreWouldTake) (answers : d.CoreAnswers) :
    d.ok ∧ d.claim = d.market.before.rewardAccrued ∧ 0 < d.config.after.activeQuote.toNat ∧
    d.config.after.activeQuote.toNat + d.config.after.rollover.toNat =
      d.config.before.rollover.toNat + d.market.before.rewardAccrued.toNat ∧
    d.epoch.after.pot = d.config.after.activeQuote ∧
    (CoreIsDeployed d →
      d.quoteVault.committed.splAmount.toNat =
        d.quoteVault.old.splAmount.toNat + d.market.before.rewardAccrued.toNat) := by
  have claimed : d.claim = d.market.before.rewardAccrued := by
    unfold Call.claim
    exact ite_eq_left live
  have some_ : d.claim ≠ 0 := claimed ▸ owed
  have ok := Percolator.Reward.Proofs.StartEpoch.succeedsWithTheRealCore d may grants fun _ => ⟨would, answers⟩
  have pot := Percolator.Reward.Proofs.StartEpoch.potIsConserved d ok
  have opened := (Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch d ok).1
  have positive : 0 < d.pot := may.pot.2.2.2.1
  refine ⟨ok, claimed, pot.1 ▸ positive, ?_, ?_, fun deployed => ?_⟩
  · have sum := pot.2
    unfold Call.total at sum
    rw [claimed] at sum
    omega
  · rw [opened, ← pot.1]
    exact UInt64.ofNat_toNat
  · rw [← claimed]
    exact (Percolator.Reward.Proofs.StartEpoch.claimArrives d ok some_ deployed).2

end Derive.FeeFundedStart
