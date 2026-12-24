import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.Program

/-! # The program runs the handler of the row -/
set_option autoImplicit false

namespace Percolator.Core
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler

theorem program_eq : program = dispatchRows rows Err.invalidInstructionData := rfl

/-- A call with first data byte `op` runs the entry of the row of `op`. For one operation:
`routes (by simp [rows] : (IxOp.resolveMarket, Impl.Resolve.resolveEntry) ∈ rows)`. -/
theorem routes {op : UInt8} {run : Ptr → SolanaM Unit} (member : (op, run) ∈ rows) : Attempt.Routes program op run :=
  Attempt.Routes.of_rows program_eq member (by decide)

/-- Op 11 runs its handler. -/
theorem routes_trade : Attempt.Routes program IxOp.trade Impl.Trade.entry := routes (by simp [rows])

/-- Op 15 runs its handler. -/
theorem routes_takeover : Attempt.Routes program IxOp.takeover Impl.TakeoverProgram.entry := routes (by simp [rows])

/-- Op 23 runs its handler. -/
theorem routes_tradeWithMatcher : Attempt.Routes program IxOp.tradeWithMatcher Impl.TradeWithMatcher.entry :=
  routes (by simp [rows])

/-- For what is shown of calls of the whole program, whatever the row. -/
theorem itself {op : UInt8} : Attempt.Routes program op program := fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem onlyListed : Percolator.Core.Audit.Program.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  rw [program_eq] at ran
  obtain ⟨long, _, member, _⟩ := ran.row bounds (by decide)
  exact ⟨long, show byteArrayRead ix 0 ∈ rows.map Prod.fst from List.mem_map_of_mem (f := Prod.fst) member⟩

end Percolator.Core
