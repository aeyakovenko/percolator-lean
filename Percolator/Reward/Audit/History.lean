import Percolator.Reward.Audit.StartEpoch
import LeanSVM.Verify.PromiseHistory

/-!
# Percolator.Reward.Audit.History

What holds of a reward after any history of the deployed program: any number of transactions, of this and of other
programs, and the passing of time, starting on a chain on which the program owns nothing.

No Core is trusted beyond Solana's own rules. One premise is about which program this one is: not SPL Token. One is
about the runtime: an account that becomes this program's is zeroed. Solana changes an owner only of a zeroed account.
The model says so for the instructions of other programs, but not for what a program called by this one does.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers
open Percolator.Reward.Audit

local notation "entry" => Percolator.Reward.Handlers.dispatch

def rewardAt (c : Chain) (k : Pubkey) : Rec.Reward := Rec.Reward.readBytes (c.acctOrEmpty k).data

def IsReward (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Reward.size Rec.Reward.marker

/-- An account that was not the program's and now is holds only zeros. -/
def AssignsZeroed (pid : Pubkey) (c c' : Chain) : Prop := ∀ k, (c.acctOrEmpty k).owner ≠ pid →
  (c'.acctOrEmpty k).owner = pid → ∀ i, byteArrayRead (c'.acctOrEmpty k).data i = 0

/-- One instruction, of this program or another, that obeys that rule. -/
def Step (dep : Deployment) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStep dep c e c' ∧ AssignsZeroed dep.progId c c'

/-- `c` is a chain that the deployed program can be in, from a chain on which it owned nothing. -/
def Began (dep : Deployment) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧ HistoryPath (Step dep) c₀ history c

/-- 1. A reward stays, and of its record only the current epoch, the rate and the running sums ever change. -/
def RewardFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey),
  Began dep c → HistoryPath (Step dep) c history c' → IsReward c dep.progId cfg →
  IsReward c' dep.progId cfg ∧
  rewardAt c' cfg = { rewardAt c cfg with
    activeEpochAcc := (rewardAt c' cfg).activeEpochAcc, rate := (rewardAt c' cfg).rate,
    activeEpochId := (rewardAt c' cfg).activeEpochId, activeQuote := (rewardAt c' cfg).activeQuote,
    rollover := (rewardAt c' cfg).rollover, pendingClaims := (rewardAt c' cfg).pendingClaims,
    totalQuoteSpent := (rewardAt c' cfg).totalQuoteSpent, totalTargetBurned := (rewardAt c' cfg).totalTargetBurned }

/-- 2. The Core never gets the escrow: in no position of a claiming `StartEpoch` is one of the accounts the reward's
    escrow. So the reward authority's signature, which goes with the call, cannot move the bids. -/
def EscrowNeverHanded : Prop := ∀ (dep : Deployment) (d : StartEpoch.Call), Began dep d.c → d.pid = dep.progId →
  IsReward d.c dep.progId d.config.key → d.ok →
  ∀ call ∈ d.calls, ∀ writable signer : Bool,
    ¬ call.hasAccount (rewardAt d.c d.config.key).targetEscrow writable signer

def Promises : Prop := RewardFixed ∧ EscrowNeverHanded

end Percolator.Reward.Audit.History
