import LeanSVM.Verify.DispatchRows
import Percolator.Core.Impl.PotPayout

/-! Ops 9 and 25 alone behind a dispatch table, until Core's table has them. -/
namespace Percolator.Core.Impl.PotPayoutProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator

def rows : OpcodeRows := [(IxOp.withdrawInsurance, PotPayout.handleWithdrawInsurance),
  (IxOp.withdrawBuffer, PotPayout.handleWithdrawBuffer)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (entry input) s

end Percolator.Core.Impl.PotPayoutProgram
