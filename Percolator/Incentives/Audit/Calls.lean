import Percolator.Incentives.Audit.AddFirst
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.CloseApplied
import Percolator.Incentives.Audit.CloseCheckpoint
import Percolator.Incentives.Audit.Init
import Percolator.Incentives.Audit.OpenCheckpoint
import Percolator.Incentives.Audit.OpenPool
import Percolator.Incentives.Audit.Submit
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Audit.Calls

Which other programs an instruction calls.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Of the fourteen instructions only the claim calls the token program: it makes one call, a mint of the payout
(`Claim.Effect`), which stays within the pool's cap (`Claim.Allowed`). Of the others, six create a record and call only
the System program, and seven call nobody. -/
def OnlyClaimCallsToken : Prop :=
  (∀ d : OpenPool, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : ApplyRate, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : AddFirst, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : AddTarget, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : ApplyWeight, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : OpenCheckpoint, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : Init, d.ok → d.calls = []) ∧ (∀ d : Submit, d.ok → d.calls = []) ∧
  (∀ d : CloseCheckpoint, d.ok → d.calls = []) ∧ (∀ d : CloseApplied, d.ok → d.calls = []) ∧
  (∀ d : VetoRate, d.ok → d.calls = []) ∧ (∀ d : VetoWeight, d.ok → d.calls = []) ∧
  (∀ d : VetoAdd, d.ok → d.calls = [])

end Percolator.Incentives
