import Percolator.Vault.Audit.Vault
import Percolator.Vault.Audit.VaultCpi

/-!
# Percolator.Vault.Audit.VaultAll

Combined user-facing audit surface for `PercolatorVault`:
- Half 1 (`VaultPromises`): Ops 5, 6, 7, 8 (`RequestWithdrawVault`, `CancelWithdrawVault`,
  `RequestVaultAmmExit`, `CancelVaultAmmExit`) + 8 paired NV witnesses.
- Half 2a (`VaultCpi2aPromises`): Ops 2, 3, 9 (`DepositVault`, `WithdrawVault`,
  `SettleMaturedWithdrawVault`) + 6 paired NV witnesses + complete `#248` closure
  (`DelayedExitOpenLegWithRefreshNV`, `MaturedQueuedExitFlatNV`,
   `WithdrawVaultFullBurnPayPosNV`, `WithdrawVaultFullBurnPayZeroNV`,
   `WithdrawVaultPartialPayZeroNV`).

ZERO imports from `Verify/`, `Proofs/`, `CPI`, or `QueryByte`.
-/
namespace Percolator.Vault.Audit

/-- Combined Half 1 + Half 2a `PercolatorVault` audit promise bundle. -/
def VaultAllPromises : Prop :=
  VaultPromises ∧ VaultCpi2aPromises

end Percolator.Vault.Audit
