import Percolator.Proofs.ChecksInsideForms
import Percolator.Reward.Proofs.ClaimQuoteRun
import Percolator.Reward.Proofs.InitRewardSeen
import Percolator.Reward.Proofs.SettleEpochRun
import Percolator.Reward.Proofs.StartEpochRun
import Percolator.Reward.Proofs.SubmitBidRun

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Proofs

/-- The program is this table. -/
theorem reward_rows : dispatch = CheckedDispatch.dispatchRows [(0, handleInitReward), (1, startEpochEntry),
    (2, handleSubmitBid), (3, settleEpochEntry), (4, claimQuoteEntry)] PErr.invalidInstruction := rfl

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
      (Handler.signedEntry (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff) startEpoch claimCall
        (fun a _ _ => a.claim != 0) PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signedCall _ _ _ _ _ _ _ StartEpoch.start_bounded)

theorem submitBidRow : ChecksInside handleSubmitBid := by
  have same : handleSubmitBid = CheckedDispatch.exactly Bid.count
      (Handler.entry (fun _ => submitBid) getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
    congrArg (fun run => CheckedDispatch.exactly Bid.count run Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [same]
  exact .exactly _ _ (.handler _ _ fun _ => SubmitBid.bid_bounded)

theorem settleEpochRow : ChecksInside settleEpochEntry := by
  have same : settleEpochEntry = CheckedDispatch.exactly Settle.count
      (Handler.signedEntry (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff) settleEpoch burnCall
        (fun a _ _ => a.total != 0) PErr.aliasedAccounts) Err.invalidArgument := rfl
  rw [same]
  exact .exactly _ _ (.signedCall _ _ _ _ _ _ _ SettleEpoch.settle_bounded)

theorem claimQuoteRow : ChecksInside claimQuoteEntry := by
  have same : claimQuoteEntry = CheckedDispatch.exactly Claim.count
      (Handler.entry claimAndClose getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
    congrArg (fun run => CheckedDispatch.exactly Claim.count run Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [same]
  exact .exactly _ _ (.handler _ _ ClaimQuote.claim_bounded)

end ChecksInside.Reward

theorem rewardChecksInside : RewardChecksInside := by
  unfold RewardChecksInside
  rw [reward_rows]
  refine .table _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ChecksInside.Reward.initRewardRow
  · exact ChecksInside.Reward.startEpochRow
  · exact ChecksInside.Reward.submitBidRow
  · exact ChecksInside.Reward.settleEpochRow
  · exact ChecksInside.Reward.claimQuoteRow

end Percolator
