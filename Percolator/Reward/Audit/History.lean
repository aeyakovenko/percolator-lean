import Percolator.Reward.Audit.StartEpoch
import LeanSVM.Verify.PromiseHistory

/-!
# Percolator.Reward.Audit.History

What holds of a reward after any history of the deployed program: any number of transactions, of this and of other
programs, and the passing of time, starting on a chain on which the program owns nothing.

No Core is trusted here. One premise is about which program this one is: not SPL Token.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers
open Percolator.Reward.Audit

local notation "entry" => Percolator.Reward.Handlers.dispatch

def rewardAt (c : Chain) (k : Pubkey) : Rec.Reward := Rec.Reward.readBytes (c.acctOrEmpty k).data

def IsReward (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Reward.size Rec.Reward.marker

/-- 1. A reward stays, and of its record only the current epoch, the rate and the running sums ever change. -/
def RewardFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey),
  Reached entry dep c → dep.progId ≠ splTokenProgId → HistoryPath (EntryStep dep) c history c' →
  IsReward c dep.progId cfg →
  IsReward c' dep.progId cfg ∧
  rewardAt c' cfg = { rewardAt c cfg with
    activeEpochAcc := (rewardAt c' cfg).activeEpochAcc, rate := (rewardAt c' cfg).rate,
    activeEpochId := (rewardAt c' cfg).activeEpochId, activeQuote := (rewardAt c' cfg).activeQuote,
    rollover := (rewardAt c' cfg).rollover, pendingClaims := (rewardAt c' cfg).pendingClaims,
    totalQuoteSpent := (rewardAt c' cfg).totalQuoteSpent, totalTargetBurned := (rewardAt c' cfg).totalTargetBurned }

end Percolator.Reward.Audit.History
