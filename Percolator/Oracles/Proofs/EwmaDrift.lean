import Percolator.Oracles.Proofs.EwmaDriftBounds
import Percolator.Oracles.Proofs.EwmaDriftCore
import Percolator.Oracles.Proofs.EwmaDriftSteps

/-!
# Percolator.Oracles.Proofs.EwmaDrift

The page `Oracles/Audit/EwmaDrift.lean`: while the feed is down, the mark moves by the premium of exactly the slots in
which it stood, each once.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDrift
open LeanSVM LeanSVM.Verify Percolator.Oracles.Audit.EwmaDrift

theorem theDriftIsThePremium : TheDriftIsThePremium := by
  intro ewma core dex mkt o c c' es total isEwma apart reached market oracle history
  exact EwmaDriftInduction.drift (EwmaDriftBounds.bounds core dex mkt)
    (EwmaDriftSteps.stays isEwma apart (EwmaDriftCore.coreKept core dex mkt)) history reached market oracle

theorem promises : Promises := theDriftIsThePremium

#print axioms promises

end Percolator.Oracles.Proofs.EwmaDrift

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaDrift."
