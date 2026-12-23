import Percolator.Reward.Impl.InitRewardDsl
import Percolator.Reward.Impl.SubmitBidDsl
import Percolator.Reward.Impl.SettleEpochDsl
import Percolator.Reward.Impl.StartEpochDsl
import Percolator.Reward.Impl.ClaimQuoteDsl

/-!
# The Reward program on declared handlers

Built beside `Percolator.RewardModule`, opcode by opcode, and replaces it in one step. Ported: Op 0
`InitReward`, Op 1 `StartEpoch`, Op 2 `SubmitBid`, Op 3 `SettleEpoch`, Op 4 `ClaimQuote`.
-/
namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input Percolator

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitReward input
  else if op == 1 then handleStartEpoch input
  else if op == 2 then handleSubmitBid input
  else if op == 3 then handleSettleEpoch input
  else if op == 4 then handleClaimQuote input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.Reward.Handlers
