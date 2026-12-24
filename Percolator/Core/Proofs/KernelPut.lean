import LeanSVM.Verify.OfferCall

/-!
# Writing bytes in a way the kernel can run

`OfferCall.put` builds the data with `Array.ofFn`, which costs the kernel the square of the length for each word. With
the lists below a word costs one pass. For concrete examples only.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KernelPut
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
  LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.DslLifecycle

/-- `new` written over the start of `old`; nothing is added at the end. -/
def over : List UInt8 → List UInt8 → List UInt8
  | [], _ => []
  | old, [] => old
  | _ :: old, b :: new => b :: over old new

def overAt : List UInt8 → Nat → List UInt8 → List UInt8
  | old, 0, new => over old new
  | [], _ + 1, _ => []
  | x :: old, n + 1, new => x :: overAt old n new

theorem over_get (old new : List UInt8) (i : Nat) :
    (over old new)[i]? = old[i]?.map fun b => new[i]?.getD b := by
  induction old generalizing new i with
  | nil => simp [over]
  | cons x old ih =>
    cases new with
    | nil => simp [over]
    | cons b new =>
      cases i with
      | zero => simp [over]
      | succ i => simpa [over] using ih new i

theorem overAt_get (old new : List UInt8) (n i : Nat) :
    (overAt old n new)[i]? = old[i]?.map fun b => if n ≤ i then new[i - n]?.getD b else b := by
  induction n generalizing old i with
  | zero => simp [overAt, over_get]
  | succ n ih =>
    cases old with
    | nil => simp [overAt]
    | cons x old =>
      cases i with
      | zero => simp [overAt]
      | succ i => simpa [overAt] using ih old i

def patchFast (data : ByteArray) (offset : Nat) (bytes : List UInt8) : ByteArray :=
  ⟨⟨overAt data.data.toList offset bytes⟩⟩

theorem patch_fast (data : ByteArray) (offset : Nat) (bytes : List UInt8) :
    patch data offset bytes = patchFast data offset bytes := by
  unfold patch patchFast
  congr 1
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  rw [overAt_get]
  simp only [Array.toList_ofFn, List.getElem?_ofFn, Array.getElem?_toList]
  by_cases h : i < data.size
  · simp [h, ByteArray.getElem_eq_getElem_data]
  · simp [h]

def applyFast (data : ByteArray) : List (UInt64 × UInt64) → ByteArray
  | [] => data
  | (off, val) :: rest => applyFast (patchFast data off.toNat (u64ToLeBytes val)) rest

theorem apply_fast (data : ByteArray) (ws : List (UInt64 × UInt64)) : applyWordsBytes data ws = applyFast data ws := by
  induction ws generalizing data with
  | nil => rfl
  | cons p ws ih => rw [applyWordsBytes, applyFast, patch_fast, ih]

def putFast (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : ByteArray :=
  applyFast d (ws.words.map fun p => (p.1 + UInt64.ofNat at_, p.2))

theorem put_fast (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : put d at_ ws = putFast d at_ ws :=
  apply_fast _ _

end Percolator.Core.Proofs.KernelPut
