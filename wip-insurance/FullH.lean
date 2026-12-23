import LeanSVM.Compiler.CertifyDriver
import DepositImplS
import WithdrawDsl
/-! All nine opcodes on the one `Handler` form, in one table: does the whole program certify? -/
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify
def allRows : CheckedDispatch.OpcodeRows :=
  [(0, initInsuranceEntry), (1, depositEntryH), (2, withdrawInsuranceEntry), (3, closeReceiptEntry),
   (4, requestEntryH), (5, cancelEntryH), (6, forfeitEntryH), (7, initBufferEntry), (8, withdrawBufferEntry)]
def dispatchAll (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows allRows PErr.invalidInstruction input)
end Percolator.InsuranceModule
#eval show Lean.Elab.Command.CommandElabM Unit from do
  for n in [``Percolator.InsuranceModule.dispatchAll] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) n with
    | .ok res => IO.println s!"[CERT OK] {n} insns={res.insnCount} {res.lowerValid} {res.heapBytes}"
    | .error err => throwError "{n} does not certify: {err}"
