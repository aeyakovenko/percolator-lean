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

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Which other programs an instruction calls.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Of the fourteen instructions only the claim calls the token program: one call, a mint of the payout that stays
within the pool's cap. The six that create a record call only the System program. The other seven call nobody. -/
def OnlyClaimCallsToken : Prop :=
  (∀ d : Claim, d.ok → ∃ mint, d.calls = [mint] ∧
    mint.Is splTokenProgId [(d.mint.key, true, false), (d.dest.key, true, false), (d.auth.key, false, true)]
      (7 :: u64ToLeBytes (UInt64.ofNat d.payout)) ∧
    d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat) ∧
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
