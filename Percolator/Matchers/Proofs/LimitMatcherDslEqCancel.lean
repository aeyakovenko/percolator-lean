import Percolator.Matchers.Proofs.LimitMatcherDslRef
import Percolator.Matchers.Proofs.LimitMatcherDslBytes
import Percolator.Matchers.Proofs.LimitMatcherDslClear

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Percolator.LimitMatcher.DslEq

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.LimitMatcher
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.HandlerContract

theorem clearAllOrdersLoop_fun (d : Ptr) :
    clearAllOrdersLoop d 0 = zeroWords (d + BookOff.ordersBase) 0 (UInt64.ofNat 80) :=
  funext (clearAllOrdersLoop_eq d)

theorem handleCancelAll_eq : handleCancelAll = Ref.handleCancelAll := by
  funext input
  unfold handleCancelAll Ref.handleCancelAll
  simp only [clearAllOrdersLoop_fun, LeanSVM.Verify.DslEvent.verifiedBody,
    LeanSVM.Verify.VerifiedHandler.AccountSpec.check, Query.argByteAt, Query.argAt, Query.byte, Query.word,
    Query.tag, Query.size, Query.lamports,
    Query.requireLamports, Query.same, Query.writable, Query.signer, Query.check, Query.branch, Key.ptr,
    LeanSVM.Verify.DslEvent.slot2, Dsl.signerSpec, Dsl.bookSpec, Dsl.bookChecks]
  refine bind_congr_fun _ _ _ fun r => ?_
  obtain ⟨ctx, owner, ix, progId⟩ := r
  generalize zeroWords (ctx.dataPtr + BookOff.ordersBase) 0 (UInt64.ofNat 80) = z
  simp only [sm_bind_assoc, sm_pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true, query_pure_run,
    gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte]
  repeat' (refine bind_congr_fun _ _ _ fun _ => ?_)
  exact bind_pure_unit z

end Percolator.LimitMatcher.DslEq
