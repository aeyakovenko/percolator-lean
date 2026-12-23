import Percolator.Vault.Impl.VaultDeposit
import LeanSVM.Compiler.CertifyDriver

/-!
# Percolator.Vault.Proofs.VaultDepositRun

The deposit entry passes the strict certifying compiler.
-/
set_option autoImplicit false

namespace Percolator.PercolatorVault.Deposit

open LeanSVM

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``depositEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] depositEntry: insns={res.insnCount} stack={res.stackBytes}B"
  | .error err => throwError "depositEntry does not certify: {err}"

end Percolator.PercolatorVault.Deposit
