import LeanSVM.Program
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerClosesForm
import Percolator.Incentives.Records

/-!
# Percolator.Incentives.Impl.Errors

The errors of the declared handlers.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM

/-- The errors of the handlers. -/
def badMagic : UInt64 := Err.invalidAccountData
def notOwner : UInt64 := Err.illegalOwner
def refused : UInt64 := Err.invalidArgument
def tooEarly : UInt64 := Err.invalidArgument
def unclaimed : UInt64 := Err.invalidArgument

end Percolator.Incentives
