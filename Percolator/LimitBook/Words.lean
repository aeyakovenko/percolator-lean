import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslPostStage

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

/-- The `(offset, 0)` words written by `CPI.zeroWords` over `n` words starting at `base + off`. -/
def zeroList (base : UInt64) : Nat → UInt64 → Contract.Words
  | 0, _ => []
  | n + 1, off => (base + off, 0) :: zeroList base n (off + 8)

theorem zeroWords_bind_eq (p : Ptr) (base : UInt64) (done : SolanaM Unit) :
    ∀ (n : Nat) (off : UInt64), n < UInt64.size →
    (zeroWords (p + base) off (UInt64.ofNat n) >>= fun _ => done) = wordStores p (zeroList base n off) done
  | 0, _, _ => funext fun s => by
    show SolanaM.bind (zeroWords (p + base) _ 0) _ s = done s
    rw [zeroWords.eq_def]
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
    have hStep : (zeroWords (p + base) off (UInt64.ofNat (n + 1)) >>= fun _ => done) s =
        (storeU64 p (base + off) 0 >>= fun _ =>
          zeroWords (p + base) (off + 8) (UInt64.ofNat n) >>= fun _ => done) s := by
      change SolanaM.bind (zeroWords (p + base) off (UInt64.ofNat (n + 1))) (fun _ => done) s = _
      rw [zeroWords.eq_def]
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte, hSub, Bind.bind, SolanaM.bind, storeU64,
        UInt64.add_assoc]
      cases rawStoreU64 (p + (base + off)) 0 s with
      | ok _ _ => rfl
      | err _ _ => rfl
    rw [hStep, zeroWords_bind_eq p base done n (off + 8) (by omega)]
    rfl

/-- Zero `n` words starting at data offset `base` through `@[noinline] CPI.zeroWords`. -/
@[inline] def zeroAt (base : UInt64) (n : Nat) (hn : n < UInt64.size := by decide) (next : LeanSVM.Writes) :
    LeanSVM.Writes :=
  ⟨zeroList base n 0 ++ next.words,
   fun p done => zeroWords (p + base) 0 (UInt64.ofNat n) >>= fun _ => next.emit p done,
   fun p done => by rw [next.valid, zeroWords_bind_eq p base _ n 0 hn, wordStores_append]⟩

end Percolator.LimitBook
