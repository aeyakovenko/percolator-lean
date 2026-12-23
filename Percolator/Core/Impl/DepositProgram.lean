import LeanSVM.Verify.DispatchRows
import Percolator.Core.Impl.Deposit

/-! The three deposit instructions, as a program of their own until the Core table switches to them. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.DepositProgram
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator

def rows : OpcodeRows := [(IxOp.depositCollateral, Deposit.collateralEntry),
  (IxOp.depositInsurance, Deposit.insuranceEntry), (IxOp.depositBuffer, Deposit.bufferEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (entry input) s

end Percolator.Core.Impl.DepositProgram
