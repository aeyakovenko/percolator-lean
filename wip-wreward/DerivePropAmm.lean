-- Old name: deriving theorem (in this file).
-- matcher_notional_weighted_discount_bound: old_matcher_notional_weighted_discount_bound
-- matcher_one_atom_opposite: old_matcher_one_atom_opposite
-- oracleAdapter_maxOracleStaleness_rejects_extremes: oracleAdapter_maxOracleStaleness_rejects_extremes, said of
--   every accepted Init. Not carried: its first conjunct, the adapter's cap equals Core's `MAX_STALENESS` (the
--   adapter's cap is 9000 now, tighter than Core's 1_512_000; already listed as dropped in percolator-lean#420).
import Percolator.Matchers.Audit.PropAmm
import Percolator.Oracles.Proofs.AdapterInit

/-! Old matcher discount sentences (`TypedCompanionFixes`), from the new `Quote.half`. Common tree only. -/
set_option autoImplicit false

open Percolator.PropAmm.Audit

/-- `matcher_notional_weighted_discount_bound`: the discount on the half-spread is at most half of it, is half when both
    sides are worth the same, and is no bigger than the other side's share of half of it. -/
theorem old_matcher_notional_weighted_discount_bound (d : Quote) (a : Percolator.MatcherRow) (mine other : Nat)
    (isMine : mine = d.value (· == a.takerBuys))
    (isOther : other = d.value (fun s => !(s == a.takerBuys))) :
    let h := d.settings.halfSpreadBps.toNat
    let discount := h - d.half a
    discount ≤ h / 2 ∧ (mine = other → 0 < mine → discount = h / 2) ∧ discount * mine ≤ h / 2 * min mine other := by
  intro h discount
  have value : discount = if mine = 0 ∨ other = 0 then 0 else
      if mine ≤ other then h / 2 else h / 2 * other / mine := by
    have within : h / 2 * other / mine ≤ h / 2 ∨ mine ≤ other := by
      by_cases le : mine ≤ other
      · exact .inr le
      refine .inl (Nat.div_le_of_le_mul ?_)
      rw [Nat.mul_comm mine]
      exact Nat.mul_le_mul_left _ (by omega)
    unfold discount Quote.half
    dsimp only
    rw [← isMine, ← isOther]
    have same : d.settings.halfSpreadBps.toNat = h := rfl
    simp only [same]
    by_cases none : mine = 0 ∨ other = 0
    · rw [ite_eq_left none, ite_eq_left none, Nat.sub_self]
    rw [ite_eq_right none, ite_eq_right none]
    by_cases le : mine ≤ other
    · rw [ite_eq_left le]
      omega
    rw [ite_eq_right le]
    rcases within with w | w
    · exact Nat.sub_sub_self (Nat.le_trans w (Nat.div_le_self ..))
    · exact absurd w le
  rw [value]
  split
  next none => exact ⟨Nat.zero_le _, fun eq pos => by omega, by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
  next some_ =>
    split
    next le => exact ⟨Nat.le_refl _, fun _ _ => rfl, by rw [Nat.min_eq_left le]; exact Nat.le_refl _⟩
    next gt =>
      have le : other ≤ mine := by omega
      refine ⟨Nat.div_le_of_le_mul ?_, fun eq _ => absurd (Nat.le_of_eq eq) gt, ?_⟩
      · rw [Nat.mul_comm mine]
        exact Nat.mul_le_mul_left _ le
      rw [Nat.min_eq_right le]
      exact Nat.div_mul_le_self ..

/-- `matcher_one_atom_opposite`: one atom on the other side earns no discount. -/
theorem old_matcher_one_atom_opposite (d : Quote) (a : Percolator.MatcherRow) (mine : d.value (· == a.takerBuys) =
    1000000)
    (other : d.value (fun s => !(s == a.takerBuys)) = 1) (small : d.settings.halfSpreadBps.toNat ≤ 10000) :
    d.half a = d.settings.halfSpreadBps.toNat := by
  unfold Quote.half
  dsimp only
  rw [mine, other, ite_eq_right (by decide), ite_eq_right (by decide)]
  omega

/-- `oracleAdapter_maxOracleStaleness_rejects_extremes`: no accepted Init carries an age limit of 200000 or more,
so none carries the largest number. -/
theorem oracleAdapter_maxOracleStaleness_rejects_extremes (d : Percolator.Oracles.Audit.AdapterInit.Init)
    (ok : d.ok) : ¬ 200_000 ≤ d.args.maxFeedAge ∧ ¬ 0xFFFFFFFFFFFFFFFF ≤ d.args.maxFeedAge := by
  have age := (Percolator.Oracles.Proofs.AdapterInit.onlyIf d ok).args.age.2
  have cap : Percolator.OracleAdapter.MAX_ORACLE_STALENESS = 9000 := rfl
  rw [cap, UInt64.le_iff_toNat_le] at age
  have nine : (9000 : UInt64).toNat = 9000 := rfl
  have high : (200_000 : UInt64).toNat = 200000 := rfl
  have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 := rfl
  rw [nine] at age
  constructor
  all_goals
    rw [UInt64.le_iff_toNat_le]
    omega
