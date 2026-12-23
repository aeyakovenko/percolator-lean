import Percolator.Matchers.Audit.OracleAmmParams

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.OracleAmmParams

open LeanSVM Percolator Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.Dsl
open Percolator.Matchers.Audit.OracleAmmParams

theorem params : ParamsPromise := by
  intro p h
  have low : ∀ x : UInt64, (x &&& 0xFFFF).toNat = x.toNat % 65536 := by
    intro x
    rw [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have c : (p.packed &&& 0xFFFF).toNat = cross p := low _
  have t : ((p.packed >>> 16) &&& 0xFFFF).toNat = toxic p := by
    rw [low, UInt64.toNat_shiftRight]
    simp [toxic, Nat.shiftRight_eq_div_pow]
  have b : ((p.packed >>> 32) &&& 0xFFFF).toNat = basis p := by
    rw [low, UInt64.toNat_shiftRight]
    simp [basis, Nat.shiftRight_eq_div_pow]
  have q : (p.packed >>> 48).toNat = quad p := by
    rw [UInt64.toNat_shiftRight]
    simp [quad, Nat.shiftRight_eq_div_pow]
  have v : (p.volDecay &&& 0xFFFF).toNat = vol p := low _
  have bps : BPS_DEN.toNat = 10000 := by decide
  simp only [paramsOk, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
    c, t, b, q, v, bps] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩,
    h16⟩ := h
  have r : p.reduce.toNat ≤ p.base.toNat := h2
  have s1 : (p.skew + (p.packed &&& 0xFFFF)).toNat = p.skew.toNat + cross p := by
    rw [UInt64.toNat_add, c, Nat.mod_eq_of_lt]
    have : cross p < 65536 := Nat.mod_lt _ (by decide)
    have := h5
    omega
  have s2 : (p.base + p.reduce).toNat = p.base.toNat + p.reduce.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [s1, s2] at h6
  simp only [show (1 : UInt64).toNat = 1 by decide, show (10000 : UInt64).toNat = 10000 by decide,
    show (50000 : UInt64).toNat = 50000 by decide, show (20000 : UInt64).toNat = 20000 by decide]
    at h1 h10 h11 h12 h13 h14 h15
  exact ⟨⟨h1, h3⟩, r, h4, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10, h11⟩, ⟨h12, h13⟩, ⟨h14, h15⟩,
    UInt64.le_iff_toNat_le.mpr h16⟩

end Percolator.Matchers.Proofs.OracleAmmParams
