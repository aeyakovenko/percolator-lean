import LeanSVM.Verify.CheckedDispatch
import Percolator.Oracle.Impl.AdapterInitDsl
import Percolator.Oracle.Impl.AdapterRecordDsl

/-!
# Percolator.Oracle.Impl.AdapterNext

The next adapter program: the declared handlers behind one dispatch. Not deployed.

Instructions: `[0, hasQuote, ..]` Init, `[1]` Crank, `[2, format + 4 * side]` Record.
-/

set_option autoImplicit false

namespace Percolator.Oracle.Next

open LeanSVM LeanSVM.Input
open LeanSVM.Verify
open Percolator Percolator.OracleAdapter

def init (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), initAdapterPlain), (1, initAdapterQuote)] Err.invalidInstructionData kind input)

def record (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase),
     (3, recordSwitchboardBase), (4, recordCustomQuote), (5, recordPythQuote),
     (6, recordChainlinkQuote), (7, recordSwitchboardQuote)] OErr.badFeedFormat kind input)

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), init), (1, crankAdapter), (2, record)] PErr.invalidInstruction op input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.Oracle.Next
