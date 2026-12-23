import LeanSVM.CPI
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.HandlerForm

/-! `zeroWrites`: store zero words in a loop, as part of the writes of a handler. -/

namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.Query LeanSVM.Verify.DslEvent

/-- The words that zeroing `n` 8-byte words from `off` on stores. -/
def zeroWordList : Nat → UInt64 → Contract.Words
  | 0, _ => []
  | n + 1, off => (off, 0) :: zeroWordList n (off + 8)
theorem zeroWords_bind_eq (p : Ptr) (done : SolanaM Unit) :
    ∀ (n : Nat) (off : UInt64), n < UInt64.size →
    (LeanSVM.CPI.zeroWords p off (UInt64.ofNat n) >>= fun _ => done) =
      wordStores p (zeroWordList n off) done
  | 0, _, _ => funext fun s => by
    show SolanaM.bind (LeanSVM.CPI.zeroWords p _ 0) _ s = done s
    rw [LeanSVM.CPI.zeroWords.eq_def]
    rfl
  | n + 1, off, hn => funext fun s => by
    have hNe : (UInt64.ofNat (n + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hNat := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' hn] at hNat
      exact Nat.succ_ne_zero n hNat
    have hGe : (1 : UInt64) ≤ UInt64.ofNat (n + 1) := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hn]
      exact Nat.succ_pos n
    have hSub : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ hGe, UInt64.toNat_ofNat_of_lt' hn,
        UInt64.toNat_ofNat_of_lt' (by omega)]
      rfl)
    have hStep : (LeanSVM.CPI.zeroWords p off (UInt64.ofNat (n + 1)) >>= fun _ => done) s =
        (storeU64 p off 0 >>= fun _ =>
          LeanSVM.CPI.zeroWords p (off + 8) (UInt64.ofNat n) >>= fun _ => done) s := by
      change SolanaM.bind (LeanSVM.CPI.zeroWords p off (UInt64.ofNat (n + 1))) (fun _ => done) s = _
      rw [LeanSVM.CPI.zeroWords.eq_def]
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte, hSub, Bind.bind, SolanaM.bind]
      cases storeU64 p off 0 s with
      | ok _ _ => rfl
      | err _ _ => rfl
    rw [hStep, zeroWords_bind_eq p done n (off + 8) (by omega)]
    rfl
@[inline] def zeroWrites (n : Nat) (hn : n < UInt64.size := by decide) (next : LeanSVM.Writes) (base : UInt64 := 0) :
    LeanSVM.Writes :=
  ⟨zeroWordList n base ++ next.words,
   fun p done => LeanSVM.CPI.zeroWords p base (UInt64.ofNat n) >>= fun _ => next.emit p done,
   fun p done => by rw [next.valid, zeroWords_bind_eq p _ n base hn, DslBranch.wordStores_append]⟩

end Percolator.Core.Impl
