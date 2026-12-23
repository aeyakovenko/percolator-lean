import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.Plain
import Percolator.Core.Program
import Percolator.Reward.Audit.StartEpoch

/-!
# The claim of `StartEpoch` arrives

`StartEpoch` asks the reward's Core program for what the market has accrued. Here: what the quote vault holds
afterwards, if that program is Percolator Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.StartEpoch
open LeanSVM LeanSVM.Verify

/-- The program that the reward recorded as its Core runs Percolator Core, and what it writes comes back to the
    caller. This is about what is deployed, so it is assumed. -/
def CoreIsDeployed (d : Call) : Prop := Deployed d.core.key Percolator.Core.program d.cpi d.linked

/-- 7. If it is, a `StartEpoch` that claims puts exactly the claim into the quote vault, and changes nothing else in
    that token account. -/
def ClaimArrives : Prop := ∀ d : Call, d.ok → d.claim ≠ 0 → CoreIsDeployed d →
  Percolator.Core.Audit.OnlyBalance d.quoteVault.old d.quoteVault.committed ∧
  d.quoteVault.committed.splAmount.toNat = d.quoteVault.old.splAmount.toNat + d.claim.toNat

end Percolator.Reward.Audit.StartEpoch
