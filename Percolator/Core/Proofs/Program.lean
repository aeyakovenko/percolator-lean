import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Program

/-! # The program runs the handler of the row -/
set_option autoImplicit false

namespace Percolator.Core
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler

theorem program_eq : program = dispatchRows rows Err.invalidInstructionData := rfl

/-- A call with first data byte `op` runs the entry of the row of `op`. For one operation:
`routes (by simp [rows] : (IxOp.resolveMarket, Impl.Resolve.resolveEntry) ∈ rows)`. -/
theorem routes {op : UInt8} {run : Ptr → SolanaM Unit} (member : (op, run) ∈ rows) : Attempt.Routes program op run :=
  Attempt.Routes.of_rows program_eq member (by decide)

end Percolator.Core
