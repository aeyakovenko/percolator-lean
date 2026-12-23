import LeanSVM.Verify.DslArithU128

/-!
# Percolator.Oracle.Impl.Scale

Scaling a feed value to E6, as functions of their own, so that a program with several readers has
the arithmetic once. Same results as `DslArithU128.scaleE6` and `scaleU128ToE6`.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

@[noinline] def scaleE6Call (v : UInt64) (expo : UInt32) (ceil : Bool) : SolanaM UInt64 :=
  DslArithU128.scaleE6Exec v expo ceil

@[noinline] def scaleU128Call (hi lo : UInt64) (expo : UInt32) (ceil : Bool) : SolanaM UInt64 :=
  DslArithU128.scaleU128ToE6Exec hi lo expo ceil

@[inline] def scaleE6Shared (v : UInt64) (expo : UInt32) (ceil : Bool) : Scalar UInt64 :=
  (DslArithU128.scaleE6 v expo ceil).specialize (scaleE6Call v expo ceil) rfl

@[inline] def scaleU128Shared (hi lo : UInt64) (expo : UInt32) (ceil : Bool) : Scalar UInt64 :=
  (DslArithU128.scaleU128ToE6 hi lo expo ceil).specialize (scaleU128Call hi lo expo ceil) rfl

theorem scaleE6Shared_eval (v : UInt64) (expo : UInt32) (ceil : Bool) :
    (scaleE6Shared v expo ceil).eval = (DslArithU128.scaleE6 v expo ceil).eval := rfl

theorem scaleU128Shared_eval (hi lo : UInt64) (expo : UInt32) (ceil : Bool) :
    (scaleU128Shared hi lo expo ceil).eval = (DslArithU128.scaleU128ToE6 hi lo expo ceil).eval := rfl

end Percolator.Oracle
