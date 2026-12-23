import Percolator.Incentives.Impl.Layout
import Percolator.Governance.Impl.Layout
import LeanSVM.Svm.Decl
import LeanSVM.Svm.DeclStage

/-!
# Percolator.Incentives.Impl.DslKit

Shared declarative DSL building blocks of `Percolator.IncentivesModule`: account key reads,
record-header `Query` guards matching `checkRec` / `checkSized`, and checked schedule arithmetic as
`Scalar` values.
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Query
open Percolator.IncentivesModule
open Percolator.GovernanceModule

/-- Read the address of account `i`. -/
@[inline] def accountKey {ι : Type} {l : Nat} (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0,
   fun x => .ok (x.key i),
   fun _ => True,
   fun h _ => by
     have hk := h.key (.account i) trivial
     exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

/-- Program-owned record guard (after `requireNonDup`): owner, exact size, magic. -/
@[inline] def recQ {ι : Type} {l : Nat} (i : ι) (size : UInt64) (magic : UInt32) : Query ι l Unit := do
  Query.check (← Query.same (.owner i) .program) Err.illegalOwner
  Query.check ((← Query.lamports i) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size i) == size) Err.invalidAccountData
  Query.check ((← Query.tag i 0) == magic) GErr.badMagic

/-- Writable program-owned account guard (after `requireNonDup`): writable, owner, exact size. -/
@[inline] def sizedQ {ι : Type} {l : Nat} (i : ι) (size : UInt64) : Query ι l Unit := do
  Query.check (← Query.writable i) Err.invalidAccountData
  Query.check (← Query.same (.owner i) .program) Err.illegalOwner
  Query.check ((← Query.lamports i) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size i) == size) Err.invalidAccountData

/-- Flattened DSL `checkRec`: non-dup check followed by `recQ`. -/
@[inline] def checkRecDsl (acc : AccountView) (progId : Ptr) (size : UInt64) (magic : UInt32) :
    SolanaM Unit := do
  AccountView.requireNonDup acc GErr.aliased
  unroll_handler [recQ]
    ((recQ (ι := Fin 1) (l := 0) 0 size magic).run
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 acc) ⟨0, 0⟩ progId))

/-- Flattened DSL `checkSized`: non-dup check followed by `sizedQ`. -/
@[inline] def checkSizedDsl (acc : AccountView) (progId : Ptr) (size : UInt64) :
    SolanaM Unit := do
  AccountView.requireNonDup acc GErr.aliased
  unroll_handler [sizedQ]
    ((sizedQ (ι := Fin 1) (l := 0) 0 size).run
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslBranch.vec1 acc) ⟨0, 0⟩ progId))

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

/-- `checkedSub64` as a DSL scalar with an explicit underflow error code. -/
@[inline] def scalarSub (a b err : UInt64) : Scalar UInt64 :=
  ⟨checkedSub64 a b err,
    if a ≥ b then .ok (a - b) else .error err, by
    intro s
    unfold checkedSub64
    by_cases h : a ≥ b
    · simp only [h, decide_true, ↓reduceIte]
      rfl
    · simp only [h, decide_false, ↓reduceIte]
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
