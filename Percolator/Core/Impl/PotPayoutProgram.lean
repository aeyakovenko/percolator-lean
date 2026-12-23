import LeanSVM.Verify.DispatchRows
import Percolator.Core.Impl.PotPayout
import Percolator.Core.Impl.ClaimReward

/-! Ops 9, 25 and 21 alone behind a dispatch table, until Core's table has them. -/
namespace Percolator.Core.Impl.PotPayoutProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator

def rows : OpcodeRows := [(IxOp.withdrawInsurance, PotPayout.insuranceEntry),
  (IxOp.withdrawBuffer, PotPayout.bufferEntry), (IxOp.claimReward, ClaimReward.claimEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (entry input) s

end Percolator.Core.Impl.PotPayoutProgram
