import Percolator.Core.Proofs.StoryWalk

/-!
# One history of Core: comparing what a call writes with the next stage

The kernel runs the calculation of each call once, on the accounts of its stage.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### Comparing written data -/

def sameBytes : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: l, b :: m => match Nat.beq a.toNat b.toNat with
    | true => sameBytes l m
    | false => false
  | _, _ => false

theorem of_sameBytes : ∀ {l m : List UInt8}, sameBytes l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    unfold sameBytes at h
    split at h
    · next is => rw [UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true is), of_sameBytes h]
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def sameData : List Move → List (Pubkey × ByteArray) → Bool
  | [], [] => true
  | m :: l, b :: r => decide (m.key = b.1) && sameBytes b.2.data.toList m.new.data.data.toList && sameData l r
  | _, _ => false

theorem of_sameData : ∀ {l : List Move} {r : List (Pubkey × ByteArray)}, sameData l r = true →
    r = l.map fun m => (m.key, m.new.data)
  | [], [], _ => rfl
  | m :: l, b :: r, h => by
    simp only [sameData, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, ← of_sameData h.2, h.1.1]
    exact congrArg (· :: r) (Prod.ext rfl (ByteArray.ext (Array.ext' (of_sameBytes h.1.2))))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- What was computed is what the next stage holds. -/
theorem computed_is {o : Option (List (Pubkey × ByteArray))} {moves : List Move}
    (h : o.any (sameData moves) = true) : o = some (moves.map fun m => (m.key, m.new.data)) := by
  cases o with
  | none => cases h
  | some r => exact congrArg some (of_sameData h)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
