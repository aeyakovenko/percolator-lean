import Percolator.Incentives.Audit.Kinds
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect

/-!
# Percolator.Incentives.Proofs.Kinds

Not yet part of the deployed program: the Incentives module still runs the old handlers.

One op applies and one vetoes each kind of proposal, from what each of the six ops allows.
-/
set_option autoImplicit false

namespace Percolator.Incentives

theorem oneOpPerKind : OneOpPerKind := by
  refine ⟨fun d h => ?_, fun d h => ?_, fun d h => ?_, fun d h => ?_, fun d h => ?_, fun d h => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩ := applyRate_onlyIf d h
    exact kind
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩ := applyWeight_onlyIf d h
    exact kind
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, kind, _⟩ := addTarget_onlyIf d h
    exact kind
  · obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, kind, _⟩, _⟩ := vetoRate_onlyIf d h
    exact kind
  · obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, kind, _⟩, _⟩ := vetoWeight_onlyIf d h
    exact kind
  · obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, kind, _⟩, _⟩ := vetoAdd_onlyIf d h
    exact kind

#print axioms oneOpPerKind

end Percolator.Incentives
