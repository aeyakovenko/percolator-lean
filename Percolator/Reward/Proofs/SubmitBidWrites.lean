import LeanSVM.Verify.DslCalleeCompInvTest
import LeanSVM.Verify.HandlerCpiWriteback
import Percolator.Reward.Proofs.SubmitBidRun

/-!
# Percolator.Reward.Proofs.SubmitBidWrites

Op 2 `SubmitBid`: what the epoch and the receipt hold after the words are written.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.SubmitBid

/-- The data after the words are written, one patch after the other. -/
def patched (data : ByteArray) : Contract.Words → ByteArray
  | [] => data
  | (off, v) :: rest => patched (patch data off.toNat (u64ToLeBytes v)) rest

theorem afterWrites_eq (a : ChainAcct) (words : Contract.Words) : afterWrites a words = patched a.data words := by
  induction words generalizing a with
  | nil => rfl
  | cons word rest ih =>
    refine Eq.trans ?_ (ih { a with data := patch a.data word.1.toNat (u64ToLeBytes word.2) })
    unfold afterWrites
    refine congrArg ChainAcct.data (words_apply_at _ _ rest _ _ ?_)
    simp only [Contract.apply, ↓reduceIte]

theorem patched_size (data : ByteArray) (words : Contract.Words) : (patched data words).size = data.size := by
  induction words generalizing data with
  | nil => rfl
  | cons word rest ih => exact (ih _).trans (patch_size _ _ _)

/-- A byte that no word covers. -/
theorem byte_patch_outside (data : ByteArray) (off : Nat) (v : UInt64) {j : Nat} (out : j < off ∨ off + 8 ≤ j) :
    byteArrayRead (patch data off (u64ToLeBytes v)) j = byteArrayRead data j := by
  by_cases inside : j < data.size
  · rw [patch_byte inside]
    by_cases after : off ≤ j
    · have len : (u64ToLeBytes v).length = 8 := rfl
      have none_ : (u64ToLeBytes v)[j - off]? = none := List.getElem?_eq_none (by omega)
      simp only [after, ↓reduceIte, none_, Option.getD_none, byteArrayRead, inside, ↓reduceDIte]
    · simp only [after, ↓reduceIte, byteArrayRead, inside, ↓reduceDIte]
  · simp only [byteArrayRead, patch_size, inside, ↓reduceDIte]

theorem byte_patched_outside (data : ByteArray) (words : Contract.Words) {j : Nat}
    (out : ∀ word ∈ words, j < word.1.toNat ∨ word.1.toNat + 8 ≤ j) :
    byteArrayRead (patched data words) j = byteArrayRead data j := by
  induction words generalizing data with
  | nil => rfl
  | cons word rest ih =>
    exact (ih _ fun w listed => out w (List.mem_cons_of_mem _ listed)).trans
      (byte_patch_outside _ _ _ (out word (List.mem_cons_self ..)))

/-- A word that no later word overlaps reads back as it was before them. -/
theorem word_patched_outside (data : ByteArray) (words : Contract.Words) {off : Nat} (fits : off + 8 ≤ data.size)
    (out : ∀ word ∈ words, off + 8 ≤ word.1.toNat ∨ word.1.toNat + 8 ≤ off) :
    byteArrayReadU64 (patched data words) off = byteArrayReadU64 data off := by
  induction words generalizing data with
  | nil => rfl
  | cons word rest ih =>
    refine (ih _ ?_ fun w listed => out w (List.mem_cons_of_mem _ listed)).trans
      (byteArrayReadU64_patch_disjoint fits (out word (List.mem_cons_self ..)))
    rw [patch_size]
    exact fits

/-- Words that do not overlap each read back. -/
theorem word_patched (data : ByteArray) (words : Contract.Words)
    (apart : words.Pairwise fun v w => v.1.toNat + 8 ≤ w.1.toNat)
    (fits : ∀ word ∈ words, word.1.toNat + 8 ≤ data.size) :
    ∀ word ∈ words, byteArrayReadU64 (patched data words) word.1.toNat = word.2 := by
  induction words generalizing data with
  | nil => exact fun _ listed => (List.not_mem_nil listed).elim
  | cons head rest ih =>
    intro word listed
    obtain ⟨first, others⟩ := List.pairwise_cons.mp apart
    have here := fits head (List.mem_cons_self ..)
    rcases List.mem_cons.mp listed with rfl | later
    · refine (word_patched_outside _ rest ?_ fun w l => Or.inl (first w l)).trans
        (Contract.byteArrayReadU64_patch_u64 here)
      rw [patch_size]
      exact here
    · refine ih _ others (fun w l => ?_) word later
      rw [patch_size]
      exact fits w (List.mem_cons_of_mem _ l)

/-- Two arrays that read the same word at `off` have the same eight bytes there. -/
theorem byte_of_word {new old : ByteArray} {off : Nat} (fits : off + 8 ≤ old.size) (size : new.size = old.size)
    (small : old.size < 2 ^ 64) (same : byteArrayReadU64 new off = byteArrayReadU64 old off)
    (small_off : off + 8 < 2 ^ 64) {k : Nat} (hk : k < 8) :
    byteArrayRead new (off + k) = byteArrayRead old (off + k) := by
  have zero : (0 : UInt64).toNat = 0 := rfl
  have index : ∀ i : Nat, i < 2 ^ 64 → ((0 : UInt64) + UInt64.ofNat i).toNat = i := fun i lt => by
    rw [UInt64.toNat_add, zero, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt, Nat.zero_add, Nat.mod_eq_of_lt lt]
  let view : ByteArray → SvmState := fun data => { mem := fun x => byteArrayRead data x.toNat }
  have word : ∀ data : ByteArray, data.size = old.size →
      (view data).readU64 (0 + UInt64.ofNat off) = byteArrayReadU64 data off := fun data len =>
    DslCalleeCompInvTest.byteArrayReadU64_eq_of_readU64 (by omega) (by omega) fun i lt => by
      change byteArrayRead data ((0 : UInt64) + UInt64.ofNat i).toNat = byteArrayRead data i
      rw [index i (by omega)]
  have bytes := byte_eq_of_memReadU64_eq (m1 := (view new).mem) (m2 := (view old).mem)
    (p := 0 + UInt64.ofNat off) (by
      rw [memReadU64_eq_readU64, memReadU64_eq_readU64, word new size, word old rfl]
      exact same) hk
  have at_ : ((0 : UInt64) + UInt64.ofNat off + UInt64.ofNat k).toNat = off + k := by
    rw [UInt64.toNat_add, index off (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  change byteArrayRead new (_ : UInt64).toNat = byteArrayRead old (_ : UInt64).toNat at bytes
  rwa [at_] at bytes

end Percolator.Reward.Proofs.SubmitBid
