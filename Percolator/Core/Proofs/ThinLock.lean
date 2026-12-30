import Percolator.Core.Audit.CreateMarket
import LeanSVM.Verify.Hygiene

/-! # A thin lock is far below the takeover floor

Op 27 closes a position whose lock is thin. `Headline` 1b says that a covered portfolio loses a position only if the
position's own money is below three fifths of its margin. With no money free, the own money is the lock. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Thin
open Percolator Percolator.Core Percolator.Core.Audit

/-- In every sound market: a lock that is empty, or below the smaller of the takeover fee and one price step of the
    position's value, is below three fifths of the margin. -/
theorem thin_is_below_three_fifths (m : Rec.Market) (l : Rec.Leg) (lock : Nat)
    (rule : CoversFiveMoves m.maxMoveBps.toNat m.liqFeeBps.toNat m.mmBps.toNat) (least : 0 < m.minMm.toNat)
    (held : l.rawBasis ≠ 0)
    (thin : lock = 0 ∨ lock < contractsUp l m * m.markPrice.toNat / POS_SCALE.toNat *
      min m.liqFeeBps.toNat m.maxMoveBps.toNat / BPS_DEN.toNat) :
    lock * 5 < marginNeeded l m m.mmBps * 3 := by
  have rate : min m.liqFeeBps.toNat m.maxMoveBps.toNat * 5 ≤ m.mmBps.toNat := by
    have h := rule
    unfold CoversFiveMoves at h
    have := Nat.min_le_right m.liqFeeBps.toNat m.maxMoveBps.toNat
    simp only at h
    omega
  have up : ∀ a d : Nat, 0 < d → a ≤ divUp a d * d := by
    intro a d dpos
    unfold divUp
    split
    · omega
    · have := Nat.lt_div_mul_add (a := a + d - 1) dpos
      omega
  have scale : 0 < POS_SCALE.toNat := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  simp only [marginNeeded, ite_eq_right held]
  generalize contractsUp l m = n at thin ⊢
  generalize (if sideUnits l m ≤ sideContracts l m then 0 else divUp n 2000000) = cushion
  have value : n * m.markPrice.toNat / POS_SCALE.toNat ≤ divUp (n * m.markPrice.toNat) POS_SCALE.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm POS_SCALE.toNat]; exact up _ _ scale)
  rw [bps] at thin ⊢
  generalize n * m.markPrice.toNat / POS_SCALE.toNat = v at thin value
  generalize divUp (n * m.markPrice.toNat) POS_SCALE.toNat = w at value ⊢
  have margin : v * m.mmBps.toNat ≤ divUp (w * m.mmBps.toNat) 10000 * 10000 :=
    Nat.le_trans (Nat.mul_le_mul_right _ value) (up _ _ (by decide))
  have fifth : v * min m.liqFeeBps.toNat m.maxMoveBps.toNat / 10000 * 5 ≤ divUp (w * m.mmBps.toNat) 10000 := by
    have h : v * min m.liqFeeBps.toNat m.maxMoveBps.toNat * 5 ≤ v * m.mmBps.toNat := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ rate
    omega
  omega

/-- With the fee within the maintenance margin, the thin bound is at most a margin that is not 0. -/
theorem least_le_margin (m : Rec.Market) (l : Rec.Leg) (fee : m.liqFeeBps ≤ m.mmBps)
    (margin : 0 < marginNeeded l m m.mmBps) :
    contractsUp l m * m.markPrice.toNat / POS_SCALE.toNat * min m.liqFeeBps.toNat m.maxMoveBps.toNat /
      BPS_DEN.toNat ≤ marginNeeded l m m.mmBps := by
  have rate : min m.liqFeeBps.toNat m.maxMoveBps.toNat ≤ m.mmBps.toNat :=
    Nat.le_trans (Nat.min_le_left _ _) (UInt64.le_iff_toNat_le.mp fee)
  have up : ∀ a d : Nat, 0 < d → a ≤ divUp a d * d := by
    intro a d dpos
    unfold divUp
    split
    · omega
    · have := Nat.lt_div_mul_add (a := a + d - 1) dpos
      omega
  have scale : 0 < POS_SCALE.toNat := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  have held : l.rawBasis ≠ 0 := fun zero => by
    unfold marginNeeded at margin
    rw [ite_eq_left zero] at margin
    exact Nat.lt_irrefl _ margin
  simp only [marginNeeded, ite_eq_right held]
  generalize contractsUp l m = n
  generalize (if sideUnits l m ≤ sideContracts l m then 0 else divUp n 2000000) = cushion
  have value : n * m.markPrice.toNat / POS_SCALE.toNat ≤ divUp (n * m.markPrice.toNat) POS_SCALE.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm POS_SCALE.toNat]; exact up _ _ scale)
  rw [bps]
  generalize n * m.markPrice.toNat / POS_SCALE.toNat = v at value
  generalize divUp (n * m.markPrice.toNat) POS_SCALE.toNat = w at value ⊢
  have margin' : v * m.mmBps.toNat ≤ divUp (w * m.mmBps.toNat) 10000 * 10000 :=
    Nat.le_trans (Nat.mul_le_mul_right _ value) (up _ _ (by decide))
  have h : v * min m.liqFeeBps.toNat m.maxMoveBps.toNat ≤ v * m.mmBps.toNat := Nat.mul_le_mul_left _ rate
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Thin."

end Percolator.Core.Proofs.Thin
