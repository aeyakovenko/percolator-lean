import Percolator.Core.Proofs.KernelPut

/-!
# Reading bytes in a way the kernel can run

`byteArrayRead` walks the whole list of the data for its size and again to the byte, eight times for a word. `word`
walks once to its place. For concrete examples only: `simp only` with the lemmas below, then `decide +kernel`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KernelRead
open LeanSVM LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.OfferCall.OfferCall

def byte (d : ByteArray) (i : Nat) : UInt8 :=
  match d.data.toList.drop i with
  | b :: _ => b
  | [] => 0

def join (a b c d : UInt8) : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

def half (d : ByteArray) (o : Nat) : UInt32 :=
  match d.data.toList.drop o with
  | a :: b :: c :: d :: _ => join a b c d
  | _ => byteArrayReadU32 d o

def word (d : ByteArray) (o : Nat) : UInt64 :=
  match d.data.toList.drop o with
  | a :: b :: c :: d :: e :: f :: g :: h :: _ => (join a b c d).toUInt64 ||| ((join e f g h).toUInt64 <<< 32)
  | _ => byteArrayReadU64 d o

/-- The 32 bytes of a key, with one walk to the first. -/
def pubkey (d : ByteArray) (o : Nat) : Pubkey :=
  let at_ : ByteArray := ⟨⟨d.data.toList.drop o⟩⟩
  ⟨word at_ 0, word at_ 8, word at_ 16, word at_ 24⟩

theorem byte_at (d : ByteArray) (i : Nat) : byteArrayRead d i = (d.data.toList[i]?).getD 0 := by
  unfold byteArrayRead
  split
  · next h =>
    rw [List.getElem?_eq_getElem (by simpa using h)]
    rfl
  · next h =>
    rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem byte_drop {d : ByteArray} {o : Nat} {l : List UInt8} (is : d.data.toList.drop o = l) (k : Nat) :
    byteArrayRead d (o + k) = (l[k]?).getD 0 := by
  rw [byte_at, ← is, List.getElem?_drop]

theorem read_byte (d : ByteArray) (i : Nat) : byteArrayRead d i = byte d i := by
  unfold byte
  split
  · next is => exact byte_drop is 0
  · next is => exact byte_drop is 0

theorem read_half (d : ByteArray) (o : Nat) : byteArrayReadU32 d o = half d o := by
  unfold half
  split
  · next is =>
    unfold byteArrayReadU32
    rw [show byteArrayRead d o = _ from byte_drop is 0, byte_drop is 1, byte_drop is 2, byte_drop is 3]
    rfl
  · rfl

theorem read_word (d : ByteArray) (o : Nat) : byteArrayReadU64 d o = word d o := by
  unfold word
  split
  · next is =>
    unfold byteArrayReadU64 byteArrayReadU32
    rw [show byteArrayRead d o = _ from byte_drop is 0, byte_drop is 1, byte_drop is 2, byte_drop is 3]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [byte_drop is 4, byte_drop is 5, byte_drop is 6, byte_drop is 7]
    rfl
  · rfl

theorem read_dropped (d : ByteArray) (o k : Nat) :
    byteArrayRead ⟨⟨d.data.toList.drop o⟩⟩ k = byteArrayRead d (o + k) := by
  rw [byte_at, byte_at]
  change ((d.data.toList.drop o)[k]?).getD 0 = _
  rw [List.getElem?_drop]

theorem read_pubkey (d : ByteArray) (o : Nat) : byteArrayReadPubkey d o = pubkey d o := by
  unfold byteArrayReadPubkey pubkey
  simp only [← read_word, byteArrayReadU64, byteArrayReadU32, read_dropped, Nat.zero_add, Nat.add_assoc, Nat.add_zero]

/-- A part of the data. -/
def part (d : ByteArray) (a b : Nat) : ByteArray := ⟨⟨(d.data.toList.drop a).take (b - a)⟩⟩

theorem read_part (d : ByteArray) (a b : Nat) : d.extract a b = part d a b := by
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  rw [ByteArray.data_extract, Array.toList_extract]
  rfl

/-! ### Views -/

variable {l : Nat} {α β : Type}

theorem view_bind (v : View l α) (f : α → View l β) (d : ByteArray) :
    (v >>= f).eval d = (f (v.eval d)).eval d := rfl
theorem view_pure (a : α) (d : ByteArray) : (Pure.pure a : View l α).eval d = a := rfl
theorem view_word (o : UInt64) (h : o.toNat + 8 ≤ l) (d : ByteArray) : (View.u64 o h).eval d = word d o.toNat :=
  read_word ..
theorem view_byte (o : UInt64) (h : o.toNat + 1 ≤ l) (d : ByteArray) : (View.u8 o h).eval d = byte d o.toNat :=
  read_byte ..

/-! ### The calculation of an `OfferCall` -/

/-- Closes `calculation = ?f x`: `?f` becomes the calculation with the reads above and `KernelPut`'s writes. The
arguments have to be variables, so that nothing is computed on the way. In the brackets: the operation's own
definitions and views. -/
syntax "kernel_call " "[" ident,* "]" : tactic

macro_rules
  | `(tactic| kernel_call [$defs,*]) => do
    let own ← defs.getElems.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
    `(tactic| (
      -- not `simp only`: most of them stand without all their arguments
      delta OfferCall.OfferCall.before OfferCall.OfferCall.askOne OfferCall.OfferCall.covered
        OfferCall.OfferCall.admit OfferCall.OfferCall.positionAt OfferCall.OfferCall.after OfferCall.OfferCall.stepOne
        OfferCall.OfferCall.place OfferCall.OfferCall.topBoth OfferCall.OfferCall.topOne OfferCall.OfferCall.sumOf
        OfferCall.OfferCall.find OfferCall.OfferCall.traded OfferCall.OfferCall.legOf OfferCall.OfferCall.inUse
        OfferCall.OfferCall.record OfferCall.OfferCall.idOf
      simp only [KernelPut.put_fast, read_byte, read_word, read_pubkey, read_part, view_bind, view_pure,
        view_word, view_byte, $own,*]
      exact rfl))

end Percolator.Core.Proofs.KernelRead

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.KernelRead."
