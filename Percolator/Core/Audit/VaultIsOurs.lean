import LeanSVM.Verify.ProgramSigns
import Percolator.Core.Audit.InitDex

/-! # What is assumed about a DEX's vault -/
set_option autoImplicit false

namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify Percolator.Core.Audit.Positions

/-- ASSUMED: nobody but Core signs for the address that Core derives for the vault of `dex`, from the vault seeds (a tag
and the DEX's address) and the bump that the DEX records, and it is not the incinerator's address. Solana derives such
an address with SHA-256 and keeps it off the curve. So it has no private key, and another program could get the same
address only through a hash collision.
PROVED: in every history the vault that a DEX records is this address
(`Proofs.Never.recordedVaultIsDerived`). -/
def VaultIsOurs (dep : Deployment) (c : Chain) (dex : Pubkey) : Prop :=
  DerivedIsTheProgramsOwn dep (InitDex.vaultSeeds dex) (dexAt c dex).vaultBump

end Percolator.Core.Audit
