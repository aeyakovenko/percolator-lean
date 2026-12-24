import Percolator.Core.Dispatch
import LeanSVM.Verify.CalleeLinkDepth

/-! The real Core as the called program, with the token program below it. -/

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth
open Percolator

/-- Two-level linked CPI handler registering real compiled `Percolator.Core.dispatch` at `corePid`
    over classic SPL Token v1 / System fallback (`defaultCpiHandler`). -/
def coreLinkedCpiRuntime (callerPid corePid : Pubkey) : VerifyCpiHandler :=
  let reg : ProgramRegistry := fun k => if k == corePid then some Percolator.Core.dispatch else none
  let fb : VerifyCpiFullHandler := fun m inv => (defaultCpiHandler m inv, none)
  fun m inv => (depthCpiFullHandler reg 2 fb [callerPid] [pubkeyToBytes corePid] m inv).1

end Percolator.Audit
