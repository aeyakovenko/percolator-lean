import LeanSVM.Compiler.CertifyDriver
import ExitImplS
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Input
def dispatchExits (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 1 then handleDeposit input
  else if op == 3 then closeReceiptEntry input
  else if op == 4 then requestEntryH input
  else if op == 5 then cancelEntryH input
  else if op == 6 then forfeitEntryH input
  else SolanaM.fail PErr.invalidInstruction
end Percolator.InsuranceModule
#eval show Lean.Elab.Command.CommandElabM Unit from do
  for n in [``Percolator.InsuranceModule.dispatch, ``Percolator.InsuranceModule.dispatchH, ``Percolator.InsuranceModule.dispatchExits] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) n with
    | .ok res => IO.println s!"[CERT OK] {n} insns={res.insnCount} {res.lowerValid} {res.heapBytes}"
    | .error err => throwError "{n} does not certify: {err}"
