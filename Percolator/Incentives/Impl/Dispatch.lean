import Percolator.Incentives.Impl.Init
import Percolator.Incentives.Impl.ApplyRate
import Percolator.Incentives.Impl.ApplyWeight
import Percolator.Incentives.Impl.OpenPool
import Percolator.Incentives.Impl.Claim
import Percolator.Incentives.Impl.Close
import Percolator.Incentives.Impl.Veto
import Percolator.Incentives.Impl.AddFirst
import Percolator.Incentives.Impl.OpenCheckpoint
import Percolator.Incentives.Impl.Submit
import Percolator.Incentives.Impl.AddTarget

/-!
# Percolator.Incentives.Impl.Dispatch

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The rows of the ops that are declared handlers. The module's `dispatch` takes these rows over in one step, once every
op is ported.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

def rows : CheckedDispatch.OpcodeRows :=
  [(0, initEntry), (1, openPoolEntry), (2, submitEntry), (3, claimEntry), (4, applyRateEntry), (5, addFirstEntry),
    (6, closeCheckpointEntry), (7, closeAppliedEntry), (8, vetoRateEntry),
    (9, addTargetEntry), (10, vetoWeightEntry), (11, vetoAddEntry), (12, applyWeightEntry),
    (13, openCheckpointEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

/-- The entry point is the table. -/
theorem entry_rows : entry = CheckedDispatch.dispatchRows rows Err.invalidInstructionData := rfl

end Percolator.Incentives
