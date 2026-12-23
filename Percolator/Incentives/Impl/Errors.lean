import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerCloses
import Percolator.Incentives.Records

/-!
# Percolator.Incentives.Impl.Errors

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The errors of the declared handlers.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite

/-- The errors of the handlers. -/
def badMagic : UInt64 := Err.invalidAccountData
def notOwner : UInt64 := Err.illegalOwner
def refused : UInt64 := Err.invalidArgument
def tooEarly : UInt64 := Err.invalidArgument
def unclaimed : UInt64 := Err.invalidArgument

end Percolator.Incentives
