import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.HistoryOps

/-!
On every chain that Core has reached, an accepted refresh is one that `OldOtherRows.refresh_old` speaks of: nobody has
to trust `Sane`. Compiled on core-386-wwalk-table 32d3a3e7.
-/
set_option autoImplicit false

namespace OldReachedRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs
open Percolator.Core.Audit.PortfolioText

/-- `refresh_old` on every chain that Core has reached: no `Sane` to trust. -/
theorem refresh_reached (dep : Deployment) (r : PortfolioText.Call IxOp.refreshLeg)
    (reached : Reached Percolator.Core.program dep r.c) (pid : r.pid = dep.progId) (ok : r.ok) : r.Happened := by
  obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.refresh.wellFormed r
    (Proofs.PortfolioRan.refresh_ran ok)
  have dex : DexOf r.c r.pid r.dex.key := f.dex
  refine ⟨ok, ?_⟩
  rw [pid] at dex ⊢
  exact (Proofs.Never.staysSane dep r.c r.dex.key reached dex).1

end OldReachedRows

#print axioms OldReachedRows.refresh_reached
