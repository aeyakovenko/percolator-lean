import LeanSVM.Math
import LeanSVM.Verify.Memory
import LeanSVM.Verify.UInt64ArithAuto
import Percolator.Verify.AbstractKernelSpecsCtx

/-!
# The PropAMM's discount for offers on both sides, in machine words (`percolator-lean#278`)

The value of a side is a sum of `quantity * mark`, which needs more than 64 bits.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify

/-- A number of up to 128 bits. -/
structure Notional where
  hi : UInt64
  lo : UInt64

def Notional.nat (n : Notional) : Nat := n.hi.toNat * 2 ^ 64 + n.lo.toNat

@[inline] def Notional.le (a b : Notional) : Bool := a.hi < b.hi || (a.hi == b.hi && a.lo <= b.lo)

@[inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let aLo := a &&& m
  let aHi := a >>> 32
  let bLo := b &&& m
  let bHi := b >>> 32
  let p0 := aLo * bLo
  let p1 := aLo * bHi
  let p2 := aHi * bLo
  let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& m) + (p2 &&& m)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

@[inline] def Notional.addProduct (a : Notional) (qty mark : UInt64) : Notional :=
  let lo := a.lo + qty * mark
  ⟨a.hi + mulHi64 qty mark + (if lo < a.lo then 1 else 0), lo⟩

@[inline] def Notional.scale (a : Notional) (factor : UInt64) : Notional :=
  ⟨a.hi * factor + mulHi64 a.lo factor, a.lo * factor⟩

/-- The largest discount up to `limit` with `sideTotal * discount <= numerator`. -/
def searchDiscount (sideTotal numerator : Notional) (limit discount bit : UInt64) : UInt64 :=
  if h : bit > 0 then
    let candidate := discount + bit
    let next := if candidate <= limit && (sideTotal.scale candidate).le numerator then candidate else discount
    searchDiscount sideTotal numerator limit next (bit / 2)
  else discount
termination_by bit.toNat
decreasing_by
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self (UInt64.lt_iff_toNat_lt.mp h) (by decide)

/-- The half-spread of the side whose value is `mine`, when the other side's value is `other`. -/
@[noinline] def discounted (halfSpread : UInt64) (mine other : Notional) : UInt64 :=
  if (mine.hi ||| mine.lo) == 0 || (other.hi ||| other.lo) == 0 then halfSpread
  else
    let half := halfSpread / 2
    if mine.le other then halfSpread - half
    else halfSpread - searchDiscount mine (other.scale half) half 0 4096

/-! ## What the words mean -/

theorem mulHi64_eq (a b : UInt64) : mulHi64 a b = Percolator.Core.Kernels.mulHi64 a b := rfl

theorem le_iff (a b : Notional) : a.le b = true ↔ a.nat ≤ b.nat := by
  unfold Notional.le Notional.nat
  svm_u64_arith

theorem zero_iff (n : Notional) : (n.hi ||| n.lo) == 0 ↔ n.nat = 0 := by
  unfold Notional.nat
  rw [beq_iff_eq]
  have both : n.hi ||| n.lo = 0 ↔ n.hi = 0 ∧ n.lo = 0 := UInt64.or_eq_zero_iff
  rw [both, ← UInt64.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_zero]
  omega

theorem addProduct_nat (a : Notional) (qty mark : UInt64) (fits : a.nat + qty.toNat * mark.toNat < 2 ^ 128) :
    (a.addProduct qty mark).nat = a.nat + qty.toNat * mark.toNat := by
  have high := Percolator.Core.Kernels.Specs.mulHi64_spec qty mark
  rw [← mulHi64_eq] at high
  have low : (qty * mark).toNat = qty.toNat * mark.toNat % 2 ^ 64 := UInt64.toNat_mul _ _
  have split := Nat.div_add_mod (qty.toNat * mark.toNat) (2 ^ 64)
  have sum : (a.lo + qty * mark).toNat = (a.lo.toNat + (qty * mark).toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have alo := a.lo.toNat_lt
  have blo := (qty * mark).toNat_lt
  unfold Notional.addProduct Notional.nat at *
  dsimp only
  have carry : (if a.lo + qty * mark < a.lo then (1 : UInt64) else 0).toNat =
      (a.lo.toNat + (qty * mark).toNat) / 2 ^ 64 := by
    by_cases over : a.lo + qty * mark < a.lo
    · rw [ite_eq_left over]
      have := UInt64.lt_iff_toNat_lt.mp over
      rw [sum] at this
      show 1 = _
      omega
    · rw [ite_eq_right over]
      have : ¬ (a.lo + qty * mark).toNat < a.lo.toNat := fun h => over (UInt64.lt_iff_toNat_lt.mpr h)
      rw [sum] at this
      show 0 = _
      omega
  rw [UInt64.toNat_add, UInt64.toNat_add, carry, high, sum]
  omega

theorem scale_nat (a : Notional) (factor : UInt64) (fits : a.nat * factor.toNat < 2 ^ 128) :
    (a.scale factor).nat = a.nat * factor.toNat := by
  unfold Notional.scale Notional.nat at *
  rw [Nat.add_mul, Nat.mul_right_comm] at fits ⊢
  simp only [UInt64.toNat_add, UInt64.toNat_mul, mulHi64_eq, Percolator.Core.Kernels.Specs.mulHi64_spec]
  have := Nat.div_add_mod (a.lo.toNat * factor.toNat) (2 ^ 64)
  omega

private theorem search_correct (side numerator : Notional) (limit : UInt64) (q : Nat) (limitBound : limit.toNat ≤ 5000)
    (qBound : q ≤ limit.toNat)
    (accept : ∀ c : UInt64, c.toNat ≤ limit.toNat → ((side.scale c).le numerator = true ↔ c.toNat ≤ q)) :
    ∀ (n : Nat) (d bit : UInt64), bit.toNat = 2 ^ n / 2 → bit.toNat ≤ 4096 → d.toNat ≤ q → q < d.toNat + 2 ^ n →
      (searchDiscount side numerator limit d bit).toNat = q := by
  intro n
  induction n with
  | zero =>
    intro d bit hbit _ lo hi
    have hz : bit = 0 := UInt64.toNat_inj.mp hbit
    simp [hz, searchDiscount, Nat.pow_zero] at hi ⊢
    omega
  | succ n ih =>
    intro d bit hbit bound lo hi
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)] at hbit
    have pos : bit > 0 := UInt64.lt_iff_toNat_lt.mpr (hbit ▸ Nat.two_pow_pos n)
    have sum : (d + bit).toNat = d.toNat + bit.toNat := u64_add_toNat_noWrap (by omega)
    have half : (bit / 2).toNat = 2 ^ n / 2 := by rw [UInt64.toNat_div, hbit, show (2 : UInt64).toNat = 2 by rfl]
    have fits : (decide (d + bit ≤ limit) && (side.scale (d + bit)).le numerator) = true ↔ (d + bit).toNat ≤ q := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      refine ⟨fun ⟨h, ok⟩ => (accept _ h).1 ok, fun ok => ?_⟩
      have h := Nat.le_trans ok qBound
      exact ⟨h, (accept _ h).2 ok⟩
    rw [Nat.pow_succ] at hi
    rw [searchDiscount, dite_eq_left pos]
    dsimp only
    split
    all_goals rename_i choice
    all_goals rw [fits] at choice
    all_goals exact ih _ _ half (by omega) (by omega) (by omega)

/-- `discounted` in whole numbers: the smaller side (or an equal one) gets half the half-spread off, the bigger side
gets the same share times smaller / bigger. -/
theorem discounted_nat (halfSpread : UInt64) (mine other : Notional) (spread : halfSpread.toNat ≤ 10_000)
    (small : mine.nat * 5000 < 2 ^ 128) (smallOther : other.nat * 5000 < 2 ^ 128) :
    (discounted halfSpread mine other).toNat =
      if mine.nat = 0 ∨ other.nat = 0 then halfSpread.toNat
      else halfSpread.toNat -
        (if mine.nat ≤ other.nat then halfSpread.toNat / 2 else halfSpread.toNat / 2 * other.nat / mine.nat) := by
  unfold discounted
  by_cases none : mine.nat = 0 ∨ other.nat = 0
  · rw [ite_eq_left none, ite_eq_left]
    simpa only [Bool.or_eq_true, zero_iff] using none
  rw [ite_eq_right none, ite_eq_right (by simpa only [Bool.or_eq_true, zero_iff] using none)]
  dsimp only
  have hHalf : (halfSpread / 2).toNat = halfSpread.toNat / 2 := UInt64.toNat_div _ _
  have bound : (halfSpread / 2).toNat ≤ 5000 := by omega
  by_cases below : mine.le other = true
  · rw [ite_eq_left below, ite_eq_left ((le_iff _ _).mp below),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hHalf]
  have above : ¬ mine.nat ≤ other.nat := fun h => below ((le_iff _ _).mpr h)
  rw [ite_eq_right below, ite_eq_right above]
  have positive : 0 < mine.nat := by omega
  have numerator : (other.scale (halfSpread / 2)).nat = (halfSpread / 2).toNat * other.nat := by
    rw [scale_nat, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) smallOther
  have q_le : (halfSpread.toNat / 2 * other.nat) / mine.nat ≤ (halfSpread / 2).toNat := by
    rw [hHalf]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm mine.nat]; exact Nat.mul_le_mul_left _ (by omega))
  have found : (searchDiscount mine (other.scale (halfSpread / 2)) (halfSpread / 2) 0 4096).toNat =
      (halfSpread.toNat / 2 * other.nat) / mine.nat := by
    refine search_correct mine _ _ _ bound q_le (fun c le => ?_) 13 0 4096 rfl (by decide) (Nat.zero_le _)
      (Nat.lt_of_le_of_lt (Nat.le_trans q_le bound) (by decide))
    rw [le_iff, scale_nat _ _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans le bound)) small), numerator,
      hHalf, Nat.le_div_iff_mul_le positive, Nat.mul_comm mine.nat]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), found]

end Percolator.PropAmm
