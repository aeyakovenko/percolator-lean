import LeanSVM.Verify.DispatchRows
import Percolator.Reward.Impl.InitReward
import Percolator.Reward.Impl.SubmitBid
import Percolator.Reward.Impl.SettleEpoch
import Percolator.Reward.Impl.StartEpoch
import Percolator.Reward.Impl.ClaimQuote
import Percolator.Reward.Impl.Collect

/-!
# The Reward program, as compiled

Op 0 `InitReward`, Op 1 `StartEpoch`, Op 2 `SubmitBid`, Op 3 `SettleEpoch`, Op 4 `ClaimQuote`,
Op 5 `Collect`. Each entry checks the
number of accounts and runs the handler of that name in `Reward/Impl`; `dispatch` picks the entry by the first byte
(`reward_rows` and `initRewardRow` to `claimQuoteRow` in `Proofs/ChecksInsideReward.lean`).
-/
set_option autoImplicit false

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator

def handleInitReward (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Setup.count (fun input => do
    unroll_entry (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts
      (input := input))) (input := input)

def handleStartEpoch (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryPda startAuthority
    startEpoch PErr.aliasedAccounts (input := input))

/-- Op 1 takes exactly its six accounts. -/
def startEpochEntry : Ptr → SolanaM Unit := CheckedDispatch.exactly Start.count handleStartEpoch

def handleSubmitBid (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Bid.count (fun input => do
    dsl_entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts input) (input := input)

def handleSettleEpoch (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryPda (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff)
    settleEpoch PErr.aliasedAccounts (input := input))

/-- Op 3 takes exactly its six accounts. -/
def settleEpochEntry : Ptr → SolanaM Unit := CheckedDispatch.exactly Settle.count handleSettleEpoch

def handleClaimQuote (input : Ptr) : SolanaM Unit := do
  dsl_entry claimAndClose LeanSVM.getClockSlot PErr.aliasedAccounts input

/-- Op 4 takes exactly its nine accounts. -/
def claimQuoteEntry : Ptr → SolanaM Unit := CheckedDispatch.exactly Claim.count handleClaimQuote

def handleCollect (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.signedEntry collectAuthority (fun now => (collect now).toVerifiedHandlerN) collectCall (fun a _ _ => a.accrued != 0)
    PErr.aliasedAccounts (input := input))

/-- Op 5 takes exactly its nine accounts. -/
def collectEntry : Ptr → SolanaM Unit := CheckedDispatch.exactly Collect.count handleCollect

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitReward input
  else if op == 1 then startEpochEntry input
  else if op == 2 then handleSubmitBid input
  else if op == 3 then settleEpochEntry input
  else if op == 4 then claimQuoteEntry input
  else if op == 5 then collectEntry input
  else SolanaM.fail PErr.invalidInstruction

end Percolator.Reward.Handlers
