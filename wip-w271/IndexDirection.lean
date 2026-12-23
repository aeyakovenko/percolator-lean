import Percolator.Core.Proofs.Settle

namespace IndexDirection
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Proofs.Settle

/-- Core's settle rule: an index not above the booked one adds no money, one not below it takes none. The index is the
    one of the position's own side, so this holds for longs and shorts alike. -/
theorem indexAboveBookedIsGain {k : UInt64} {p p' : Pool} {x x' : Trader} {unpayable : UInt64}
    (h : (settle k p x).eval = .ok (p', x', unpayable)) :
    (k ≤ x.entryK → worth x' ≤ worth x) ∧ (x.entryK ≤ k → worth x ≤ worth x') := by
  obtain ⟨moves, -, broke⟩ := settle_ok 0 h
  have moved := moves.worth
  refine ⟨fun low => ?_, fun high => ?_⟩
  · by_cases paid : 0 < unpayable.toNat
    · have := broke paid
      unfold worth
      omega
    have : accrued k x ≤ 0 := by
      unfold accrued
      have := UInt64.le_iff_toNat_le.mp low
      exact Int.ediv_nonpos_of_nonpos_of_neg (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (by decide)
    unfold booked at moved
    omega
  · have : 0 ≤ accrued k x := by
      unfold accrued
      have := UInt64.le_iff_toNat_le.mp high
      exact Int.ediv_nonneg (Int.mul_nonneg (by omega) (by omega)) (by decide)
    have := p.owed.toNat_lt
    have := x.unpaid.toNat_lt
    unfold booked at moved
    omega

end IndexDirection
#print axioms IndexDirection.indexAboveBookedIsGain
