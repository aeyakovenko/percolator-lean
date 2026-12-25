import LeanSVM.Verify.PromiseHistory

/-! # What "only the program signs" means

One definition for the pages that assume it about a vault. -/
set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify

/-- Only the program signs for this address: it has no private key, only this program derives it, and no outside
    program passes it on as a signer. It is also not one of the two fixed addresses whose token accounts anybody can
    burn: a derived address is a SHA-256 value and is neither. On the real chain all this holds for every vault. -/
def OnlyItSigns (dep : Deployment) (address : Pubkey) : Prop :=
  dep.isOffCurve address ∧ dep.isProgPda address ∧ ¬ dep.pdaSigns address ∧
  address ≠ systemProgId ∧ address ≠ incineratorId

end Percolator
