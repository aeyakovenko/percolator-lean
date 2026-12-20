import Percolator.Reward.Proofs.RewardStart
import Percolator.Reward.Proofs.RewardSettle
import Percolator.Reward.Proofs.RewardClaim
import Percolator.Reward.Proofs.RewardClaimNV

/-!
# Percolator.Reward.Proofs.Reward

Thin aggregator exporting `reward_complete : Percolator.Reward.Audit.RewardPromises` and running
the kernel-pure hygiene audit over the entire `Percolator.Reward.Proofs.` namespace.
-/
namespace Percolator.Reward.Proofs

theorem reward_complete : Percolator.Reward.Audit.RewardPromises :=
  ⟨startEpochConservesPotAndClearsTerminal_proved,
   startEpochRejectsActiveEpoch_proved,
   settleEpochClearingAndConservation_proved,
   settleEpochRejectsEarlyOrSettled_proved,
   claimQuotePayoutAndReceiptClose_proved,
   claimQuoteRejectsUnauthorizedOrUnsettled_proved,
   startEpochConservesPotAndClearsTerminalNV_proved,
   startEpochRejectsActiveEpochNV_proved,
   settleEpochClearingAndConservationNV_proved,
   settleEpochRejectsEarlyOrSettledNV_proved,
   claimQuotePayoutAndReceiptCloseNV_proved,
   claimQuoteRejectsUnauthorizedOrUnsettledNV_proved⟩

end Percolator.Reward.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs."
