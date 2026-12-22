import Percolator.Incentives.Impl.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Incentives.Impl.DslKit

Checked schedule arithmetic of `Percolator.IncentivesModule` as `lean-svm` DSL `Scalar` values, so that the
declared stages can state their post-clock checks with the module's exact error codes.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Query
open Percolator.IncentivesModule

/-- `checkedMul64` as a DSL scalar. -/
@[inline] def scalarMul (a b : UInt64) : Scalar UInt64 :=
  ⟨checkedMul64 a b,
    if a == 0 then .ok 0 else if a * b / a == b then .ok (a * b) else .error Err.arithmeticOverflow, by
    intro s
    unfold checkedMul64
    by_cases zero : (a == 0) = true
    · simp only [zero, ↓reduceIte]
      rfl
    · by_cases fits : (a * b / a == b) = true
      · simp only [zero, fits, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [zero, fits, Bool.false_eq_true, ↓reduceIte]
        rfl⟩

/-- `claimOpenSlot` as a DSL scalar. -/
@[inline] def claimOpenScalar (genesis epochLen epoch : UInt64) : Scalar (UInt64 × UInt64 × UInt64) := do
  let epochStart ← Scalar.add genesis (← scalarMul epoch epochLen)
  let epochEnd ← Scalar.add epochStart epochLen
  return (epochStart, epochEnd, ← Scalar.add epochEnd (submitGraceSlots epochLen))

/-- `applyDeadlineSlot` as a DSL scalar. -/
@[inline] def applyDeadlineScalar (votingEndSlot delay epochLen : UInt64) : Scalar UInt64 := do
  let horizon ← scalarMul (← Scalar.add delay 2) epochLen
  Scalar.add votingEndSlot horizon

end Percolator.Incentives.Impl
