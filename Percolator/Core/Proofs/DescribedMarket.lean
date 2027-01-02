import Percolator.Core.Proofs.DescribedRan
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.OwnerOps

/-!
# The accounts of the calls on the DEX, a market, its price and its end
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Described

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Program

theorem initDex (d : Attempt program IxOp.initDex 0) (ok : d.ok) :
    Percolator.Core.Impl.InitDexAcc.count ≤ d.metas.length :=
  Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm

theorem createMarket (d : Attempt program IxOp.createMarket 0) (ok : d.ok) :
    Percolator.Core.Impl.CreateMarket.Create.count ≤ d.metas.length :=
  Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm

theorem price (d : Attempt program IxOp.updateOracle 0) (ok : d.ok) :
    Percolator.Core.Impl.NewPrice.Oracle.count ≤ d.metas.length :=
  of_exactly Cranks.routes_price d ok

theorem windDown (d : Attempt program IxOp.startWindDown 0) (ok : d.ok) :
    Percolator.Core.Impl.StartWindDown.Down.count ≤ d.metas.length :=
  of_exactly Cranks.routes_windDown d ok

theorem resolve (d : Attempt program IxOp.resolveMarket 0) (ok : d.ok) :
    Percolator.Core.Impl.Resolve.Resolve.count ≤ d.metas.length :=
  of_exactly Resolve.routes_resolve d ok

theorem claim (d : Attempt program IxOp.claimResolved 0) (ok : d.ok) :
    Percolator.Core.Impl.Claim.Claim.count ≤ d.metas.length :=
  of_exactly Resolve.routes_claim d ok

theorem closeMarket (d : Attempt program IxOp.closeMarket 0) (ok : d.ok) :
    Percolator.Core.Impl.CloseMarket.CloseMarket.count ≤ d.metas.length :=
  of_exactly OwnerOps.routes_market d ok

end Percolator.Core.Proofs.Described

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Described."
