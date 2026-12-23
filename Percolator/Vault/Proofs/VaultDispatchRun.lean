import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry
import Percolator.Vault.Impl.VaultDispatch

/-!
# Percolator.Vault.Proofs.VaultDispatchRun

The program's entry, unrolled for the compiler, is `V3.entry`, and it passes strict certification.
-/
set_option autoImplicit false

namespace Percolator.PercolatorVault.V3

open LeanSVM

/-- What is compiled. -/
def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (LeanSVM.Verify.CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

theorem program_eq : program = entry := rfl

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``program with
  | .ok r =>
    if !r.lowerValid || r.heapBytes != 0 then throwError "program: valid={r.lowerValid} heap={r.heapBytes}"
    Lean.logInfo m!"[STRICT-CERT OK] program: insns={r.insnCount} stack={r.stackBytes}B"
  | .error e => throwError "program does not certify: {e}"

end Percolator.PercolatorVault.V3
