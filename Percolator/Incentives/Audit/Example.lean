import Percolator.Incentives.Audit.History

/-!
# Percolator.Incentives.Audit.Example

The promises are not about nothing: there is a history in which a claim pays.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- In some history of the program a submission scores, and later a claim from the same pool, for the same
checkpoint, is allowed, succeeds and pays more than 0, with a mint and a destination that the token program accepts. -/
def SomeClaim : Prop := ∃ (dep : Deployment) (s : Submit) (d : Claim), Later dep s d ∧ s.ok ∧ 0 < s.added ∧
  s.pool.key = d.pool.key ∧ s.chk.key = d.chk.key ∧ Reached entry dep d.c ∧ d.pid = dep.progId ∧ d.Allowed ∧ d.ok ∧
  d.TokensReady ∧ d.mint.old.lamports ≠ 0 ∧ d.dest.old.lamports ≠ 0 ∧ 0 < d.payout

end Percolator.Incentives
