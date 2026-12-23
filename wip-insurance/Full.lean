import LeanSVM.Compiler.CertifyDriver
import Percolator.InsuranceModule
import Percolator.Insurance.Impl.WithdrawDsl
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Input
def dispatchNew (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then initInsuranceEntry input
  else if op == 1 then handleDeposit input
  else if op == 2 then withdrawInsuranceEntry input
  else if op == 3 then closeReceiptEntry input
  else if op == 4 then requestEntry input
  else if op == 5 then cancelEntry input
  else if op == 6 then forfeitEntry input
  else if op == 7 then initBufferEntry input
  else if op == 8 then withdrawBufferEntry input
  else SolanaM.fail PErr.invalidInstruction
end Percolator.InsuranceModule
#eval show Lean.Elab.Command.CommandElabM Unit from do
  for n in [``Percolator.InsuranceModule.dispatchNew] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) n with
    | .ok res => IO.println s!"[CERT OK] {n} insns={res.insnCount} {res.lowerValid} {res.heapBytes}"
    | .error err => throwError "{n} does not certify: {err}"
