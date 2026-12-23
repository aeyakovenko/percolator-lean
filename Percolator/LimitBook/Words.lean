import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslPostStage
import Percolator.ZeroAt

/-!
# Error codes and the two shared words of the Limit order book (`percolator-lean#277`)
-/
set_option autoImplicit false

namespace Percolator.LimitBook

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslSubWordAndSize

namespace LErr
  def wrongCaller  : UInt64 := 302
  def badSysvar    : UInt64 := 303
  def badSlot      : UInt64 := 304
  def badOrderType : UInt64 := 305
  def badMarket    : UInt64 := 306
end LErr

/-- The account must sign. -/
@[inline] def signerSpec {ι : Type} : AccountSpec ι := { signer := true }

end Percolator.LimitBook
