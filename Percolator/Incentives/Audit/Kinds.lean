import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Audit.Kinds

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Every kind of proposal that can be passed (new target, weight, rate) has exactly one op that applies it and exactly
one that vetoes it, so a passed proposal is never stuck, and a veto of the wrong kind is refused. That there is no
other kind is asked of Governance.
-/
set_option autoImplicit false

namespace Percolator.Incentives

def OneOpPerKind : Prop :=
  (∀ d : ApplyRate, d.ok → d.prop.before.actionKind = SET_RATE) ∧
  (∀ d : ApplyWeight, d.ok → d.prop.before.actionKind = SET_WEIGHT) ∧
  (∀ d : AddTarget, d.ok → d.prop.before.actionKind = ADD_TARGET) ∧
  (∀ d : VetoRate, d.ok → d.prop.before.actionKind = SET_RATE) ∧
  (∀ d : VetoWeight, d.ok → d.prop.before.actionKind = SET_WEIGHT) ∧
  (∀ d : VetoAdd, d.ok → d.prop.before.actionKind = ADD_TARGET)

end Percolator.Incentives
