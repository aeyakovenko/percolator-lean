import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslArith

/-!
# Percolator.Reward.Proofs.ScalarFacts

What a successful checked addition or multiply-divide in a read says about the numbers.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Scalar

open LeanSVM LeanSVM.Verify
open scoped LeanSVM.Verify LeanSVM.Verify.Query

theorem ofNat_eq_iff {n : Nat} {v : UInt64} (small : n < 2 ^ 64) : UInt64.ofNat n = v ↔ n = v.toNat := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem add_ok {p q r : UInt64} (h : (Query.Scalar.add p q).eval = .ok r) :
    r.toNat = p.toNat + q.toNat ∧ p.toNat + q.toNat < 2 ^ 64 := by
  change (if p.toNat + q.toNat < 2 ^ 64 then Except.ok (p + q) else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · next fits =>
    cases h
    exact ⟨by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits], fits⟩
  · cases h

theorem mulDiv_ok {p q d r : UInt64} (h : (Query.Scalar.mulDiv p q d).eval = .ok r) :
    r.toNat = p.toNat * q.toNat / d.toNat := by
  change (if d ≠ 0 ∧ p.toNat * q.toNat / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat (p.toNat * q.toNat / d.toNat)) else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · next fits =>
    cases h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits.2]
  · cases h

end Percolator.Reward.Proofs.Scalar
