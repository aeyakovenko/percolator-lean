import Percolator.Insurance.Impl.InitPoolDsl
import Percolator.Insurance.Impl.DepositDsl
import Percolator.Insurance.Impl.WithdrawDsl
import Percolator.Insurance.Impl.CloseDsl
import Percolator.Insurance.Impl.RequestDsl
import Percolator.Insurance.Impl.CancelDsl
import Percolator.Insurance.Impl.ForfeitDsl

/-!
# Percolator.InsuranceModule

The deployed program for pools that own a market's insurance or its loss buffer (`insurance_module.so`). Nobody has a
key to a pool: the market names the pool's address as the one that may take the money out. Depositors hold shares.

Every operation is a declared handler under `Percolator/Insurance/Impl/`; what each one promises is under
`Percolator/Insurance/Audit/`.
-/
set_option autoImplicit false

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input LeanSVM.Verify

/-- One declared handler for each opcode. `InitPool` and `Withdraw` have two, one for each kind of pool. -/
def rows : CheckedDispatch.OpcodeRows :=
  [(0, initInsuranceEntry), (1, depositEntry), (2, withdrawInsuranceEntry), (3, closeReceiptEntry),
   (4, requestEntry), (5, cancelEntry), (6, forfeitEntry), (7, initBufferEntry), (8, withdrawBufferEntry)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

/-- The program is the table. -/
theorem dispatch_rows : dispatch = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.InsuranceModule
