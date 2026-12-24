import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.ApartRows

/-!
The old `Ledger` statements, from the history pages. NOT compiled yet: the imports depend on the trade proofs, which do
not build on core-386-wwalk-table 7bc6af9b.

PflMarginHeaderLedger: weaker: `sums_reached`; lost: said of chains reached from a chain without records of the
  program, not of every chain with the old invariant
WithdrawCollateralIMReachable: `sums_reached` gives the premise of `OldFromNew.marks` (w143/Op7Open)
CoreBucketVaultLedger: weaker: `vault_reached`, `vault_falls`; lost: no five sums in the DEX record; the list of the
  instructions that pay out is replaced by "tokens leave only to who signs"; only while no outsider signs for the vault
-/
set_option autoImplicit false

namespace OldHistoryRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

section Histories
open Percolator.Core.Audit.Headline

theorem sums_reached (dep : Deployment) (c : Chain) (dex p : Pubkey) (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) (mine : PortfolioOf c dep.progId dex p) : SumsExact (c.acctOrEmpty p).data :=
  ((Proofs.Never.staysSane dep c dex reached is).1.2.1 p mine).1

theorem vault_reached (dep : Deployment) (c : Chain) (dex : Pubkey) (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) (own : OnlyItSigns dep (dexAt c dex).vaultPda) :
    VaultUsable c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda :=
  (Proofs.Never.staysSane dep c dex reached is).2 own

theorem vault_falls : Audit.Never.VaultFallsOnlyForSigners := Proofs.Never.vaultFallsOnlyForSigners

end Histories

end OldHistoryRows

#print axioms OldHistoryRows.sums_reached
#print axioms OldHistoryRows.vault_reached
#print axioms OldHistoryRows.vault_falls
