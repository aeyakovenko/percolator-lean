import Percolator.Audit.ChecksInside
import Percolator.Reward.Proofs.ClaimQuoteRun
import Percolator.Reward.Proofs.CollectRun
import Percolator.Reward.Proofs.InitRewardSeen
import Percolator.Reward.Proofs.SettleEpochRun
import Percolator.Reward.Proofs.StartEpochRun
import Percolator.Reward.Proofs.SubmitBidRun

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Proofs

/-- The program is this table. -/
theorem reward_rows : dispatch = CheckedDispatch.dispatchRows [(0, handleInitReward), (1, startEpochEntry),
    (2, handleSubmitBid), (3, settleEpochEntry), (4, claimQuoteEntry), (5, collectEntry)] PErr.invalidInstruction := rfl

namespace ChecksInside.Reward

theorem initRewardRow : ChecksInside handleInitReward := by
  have same : handleInitReward = CheckedDispatch.exactly Setup.count
      (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts) Err.invalidArgument :=
    congrArg (fun run => CheckedDispatch.exactly Setup.count run Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ InitReward.setup_bounded)

theorem startEpochRow : ChecksInside startEpochEntry := by
  have same : startEpochEntry = CheckedDispatch.exactly Start.count
      (Handler.entryPda startAuthority startEpoch
        PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ fun signer => StartEpoch.start_bounded signer)

theorem submitBidRow : ChecksInside handleSubmitBid := by
  have same : handleSubmitBid = CheckedDispatch.exactly Bid.count
      (Handler.entry (fun _ => submitBid) getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
    congrArg (fun run => CheckedDispatch.exactly Bid.count run Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [same]
  exact .exactly _ _ (.handler _ _ fun _ => SubmitBid.bid_bounded)

theorem settleEpochRow : ChecksInside settleEpochEntry := by
  have same : settleEpochEntry = CheckedDispatch.exactly Settle.count
      (Handler.entryPda (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff) settleEpoch
        PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ fun _ => SettleEpoch.settle_bounded)

theorem claimQuoteRow : ChecksInside claimQuoteEntry := by
  have same : claimQuoteEntry = CheckedDispatch.exactly Claim.count
      (Handler.entry claimAndClose getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
    congrArg (fun run => CheckedDispatch.exactly Claim.count run Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [same]
  exact .exactly _ _ (.handler _ _ ClaimQuote.claim_bounded)

theorem collectRow : ChecksInside collectEntry := by
  have same : collectEntry = CheckedDispatch.exactly Collect.count Collect.collectRun Err.invalidArgument :=
    congrArg (fun run => CheckedDispatch.exactly Collect.count run Err.invalidArgument) (funext Collect.handle_eq)
  rw [same]
  exact .exactly _ _ (.signed _ _ _ _ fun _ slot => Collect.bounded slot)

end ChecksInside.Reward

theorem rewardChecksInside : RewardChecksInside := by
  unfold RewardChecksInside
  rw [reward_rows]
  refine .table _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChecksInside.Reward.initRewardRow
  · exact ChecksInside.Reward.startEpochRow
  · exact ChecksInside.Reward.submitBidRow
  · exact ChecksInside.Reward.settleEpochRow
  · exact ChecksInside.Reward.claimQuoteRow
  · exact ChecksInside.Reward.collectRow

end Percolator
