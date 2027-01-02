import Percolator.Core.Proofs.DescribedRan
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.WithdrawMoney
import Percolator.Core.Proofs.PotPayout

/-!
# The accounts of the calls that pay in and out
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Described

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Program

theorem deposit (kind : PayIn.Goal) (d : Attempt program kind.op 0) (ok : d.ok) :
    Percolator.Core.Impl.Deposit.Deposit.count ≤ d.metas.length :=
  Nat.le_of_eq (PayIn.exactCount kind d ok).symm

theorem withdraw (d : Attempt program IxOp.withdrawCollateral 0) (ok : d.ok) :
    Percolator.Core.Impl.Withdraw.Withdraw.count ≤ d.metas.length :=
  Proofs.Withdraw.atLeast d ok

theorem potPayout (pot : PotPayout.Pot) (d : Attempt program pot.op 0) (ok : d.ok) : 7 ≤ d.metas.length :=
  Nat.le_of_eq (PotPayout.exactCount pot d ok).symm

end Percolator.Core.Proofs.Described

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Described."
