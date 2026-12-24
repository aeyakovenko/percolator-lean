import Percolator.Core.Proofs.TakeoverExampleCreditChain
import Percolator.Core.Proofs.KernelPut

/-! The one calculation of this example, evaluated by the kernel. -/

set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Credit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut
open Percolator.Core.Audit.TradeOp11.Example (key dex market leg portfolio)


theorem checked : (written chain asked passed).any (fun o => decide (heldBy chain o)) = true := by
  unfold written
  delta OfferCall.OfferCall.after OfferCall.OfferCall.stepOne OfferCall.OfferCall.place
    OfferCall.OfferCall.topBoth OfferCall.OfferCall.topOne
  simp only [put_fast]
  decide +kernel

end Percolator.Core.Proofs.TakeoverExample.Credit
