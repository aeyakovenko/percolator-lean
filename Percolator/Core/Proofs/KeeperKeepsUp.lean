import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.NeverStep

/-! # Once every portfolio is up to date, no active market owes a gain (4g of the headline page)

Every loss is booked then, so the pool alone holds every gain that is owed (the balance of 4b), and a portfolio that
is up to date keeps no gain that its market can pay. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KeeperKeepsUp
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- **4g of the headline page.** -/
theorem allUpToDateOwesNoGain : AllUpToDateOwesNoGain := by
  intro dep dex c reached ways fresh p isP l mine active
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex
  have market : MarketOf c dep.progId dex l.market := ((sane.2.1 p isP).2.2.2 l mine).1
  have bal := (Proofs.Lent.owes_reached Proofs.Lent.lentOpSteps (ways _ market)).2 market active
  have held := bal.covers fun q isQ => Proofs.Lent.due_settled fun x inside here => by
    obtain ⟨position, side⟩ := List.mem_filter.mp inside
    exact here ▸ ((fresh q isQ).1 x position (of_decide_eq_true side)).1
  refine ((fresh p isP).2.1 l mine).1.resolve_right fun cannot => cannot ⟨active, ?_⟩
  unfold funds
  omega

end Percolator.Core.Proofs.KeeperKeepsUp

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.KeeperKeepsUp."
