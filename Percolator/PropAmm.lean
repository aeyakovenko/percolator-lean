import LeanSVM.Verify.DispatchRows
import Percolator.PropAmm.Impl.Handlers

/-!
# The PropAMM, as compiled

The entry checks the number of accounts and runs the handler of the opcode; the handlers are in `Impl/Handlers.lean`.
`entry` is the plain dispatch over the rows (`table` in `Matchers/Proofs/PropAmmUpdate.lean`), and the promises in
`Matchers/Audit/PropAmm.lean` are about it.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.Verify.Handler (ClockNow getClockNow)

def initEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts input

def updateEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => updateHandler) getClockSlot PErr.aliasedAccounts input

def quoteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now : ClockNow => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts input

def noteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now : ClockNow => noteHandler ⟨now.slot, now.unixTime⟩) getClockNow PErr.aliasedAccounts input

def rows : CheckedDispatch.OpcodeRows :=
  [(0, CheckedDispatch.exactly 2 initEntry), (1, CheckedDispatch.exactly 2 updateEntry),
    (2, CheckedDispatch.exactly 3 quoteEntry), (3, CheckedDispatch.exactly 2 noteEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end Percolator.PropAmm
