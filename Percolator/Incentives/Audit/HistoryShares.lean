import LeanSVM.Verify.PromiseHistory
import Percolator.Incentives.Impl.Dispatch
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.Submit

/-!
# Percolator.Incentives.Audit.HistoryShares

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Nothing is added to a pool once it pays, so every claim from it is measured by the same numbers.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Nothing is submitted to a pool after a claim from it. -/
def NoSubmitAfterClaim : Prop := ∀ (dep : Deployment) (d₁ : Claim) (d₂ : Submit), Later dep d₁ d₂ → d₁.ok → d₂.ok →
  d₁.pool.key = d₂.pool.key → False

/-- All claims from one pool divide the same cap by the same total. -/
def SameShares : Prop := ∀ (dep : Deployment) (d₁ d₂ : Claim), Later dep d₁ d₂ → d₁.ok → d₂.ok →
  d₁.pool.key = d₂.pool.key →
  d₂.pool.before.totalScore = d₁.pool.before.totalScore ∧
  d₂.pool.before.epochMintCap = d₁.pool.before.epochMintCap

end Percolator.Incentives
