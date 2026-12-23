import Percolator.Vault.Impl.VaultWithdraw
import LeanSVM.Compiler.CertifyDriver

/-!
# Percolator.Vault.Proofs.VaultWithdrawRun

The entry for some shares passes the strict certifying compiler. Withdraw-all is in its own file, so the two run
side by side.
-/
set_option autoImplicit false

namespace Percolator.PercolatorVault.Withdraw

open LeanSVM

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for n in [``withdrawEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) n with
    | .ok res =>
      if !res.lowerValid || res.heapBytes != 0 then throwError "{n}: {res.lowerValid} {res.heapBytes}"
      IO.println s!"[STRICT-CERT OK] {n}: insns={res.insnCount} stack={res.stackBytes}B"
    | .error err => throwError "{n} does not certify: {err}"

end Percolator.PercolatorVault.Withdraw
