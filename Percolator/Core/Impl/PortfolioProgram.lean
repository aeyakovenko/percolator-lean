import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Verify.DispatchRows
import Percolator.Core.Impl.PortfolioWalk

/-! Refresh and mode 0 alone behind a dispatch table, until Core's table has them. -/
namespace Percolator.Core.Impl.PortfolioProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator

svm_passed_walk refresh := Percolator.Core.Impl.PortfolioWalk.refresh
svm_passed_walk closeBroken := Percolator.Core.Impl.PortfolioWalk.closeBroken

def rows : OpcodeRows := [(IxOp.refreshLeg, refresh.entry), (IxOp.liquidate, closeBroken.entry)]

def Program.entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end Percolator.Core.Impl.PortfolioProgram
