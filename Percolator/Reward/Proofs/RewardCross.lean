import Percolator.Reward.Proofs.RewardCrossStart
import Percolator.Reward.Proofs.RewardCrossNV

/-!
# Percolator.Reward.Proofs.RewardCross

Master discharge for `Percolator.Reward.CrossAudit.RewardCrossPromises`:
1. `feeFundedStartEpochViaCore_proved` (`RewardCrossStart`)
2. `feeFundedStartEpochViaCoreNV_proved` (`RewardCrossNV`)

Zero Core imports in `Percolator/Reward/Audit/`: all Core <-> Reward cross-program proofs live
under `Percolator/Reward/CrossAudit.lean` and `Percolator/Reward/Proofs/RewardCross*.lean`.
-/
namespace Percolator.Reward.Proofs

open Percolator.Reward.CrossAudit

/-- Master Core <-> Reward fee-funded `StartEpoch` promise + non-vacuity discharge. -/
theorem rewardCross_complete : RewardCrossPromises :=
  ⟨feeFundedStartEpochViaCore_proved, feeFundedStartEpochViaCoreNV_proved⟩

end Percolator.Reward.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs."
