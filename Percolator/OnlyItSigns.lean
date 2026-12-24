import LeanSVM.Verify.PromiseHistory

/-! # What "only the program signs" means

One definition for the pages that assume it about a vault. -/
set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify

/-- Only the program signs for this address: it has no private key, only this program derives it, and no outside
    program passes it on as a signer. On the real chain this holds for every vault. -/
def OnlyItSigns (dep : Deployment) (address : Pubkey) : Prop :=
  dep.isOffCurve address ∧ dep.isProgPda address ∧ ¬ dep.pdaSigns address

end Percolator
