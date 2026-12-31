import Percolator.Core.Proofs.FundingArith

/-! What is owed (`Audit/Funding.lean`, `owedAt`) from one slot to another. -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

namespace Percolator.Core.Proofs.FundingOwedAt

open Percolator.Core.Audit.Funding Percolator.Core.Proofs.FundingArith

private theorem nothing_added {m : Rec.Market} {slot : Nat}
    (none : counted m slot - m.premiumSlot.toNat -
      (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) = 0) :
    owedAt m slot = owed m := by
  rw [owedAt_added]
  unfold added
  dsimp only
  rw [none]
  simp

/-- In the slot of the trade that set the premium, what is owed is what that trade wrote down. -/
theorem stamped {m : Rec.Market} {slot : Nat} (now : m.premiumSlot.toNat = slot) : owedAt m slot = owed m :=
  nothing_added (by unfold counted; omega)

/-- In the slot of a price update, what is owed is what the update left. -/
theorem priced {m : Rec.Market} {slot : Nat} (now : m.lastOracleSlot.toNat = slot) : owedAt m slot = owed m :=
  nothing_added (by unfold counted; omega)

/-- What is owed depends on these words only. -/
theorem same {m m' : Rec.Market} (ewma : m'.premiumEwma = m.premiumEwma) (since : m'.premiumSlot = m.premiumSlot)
    (due : m'.fundingOwed = m.fundingOwed) (last : m'.lastOracleSlot = m.lastOracleSlot)
    (cfg : m'.fundingCfg = m.fundingCfg) (move : m'.maxMoveBps = m.maxMoveBps) (slot : Nat) :
    owedAt m' slot = owedAt m slot := by
  have set_ : premium m' = premium m := by
    unfold premium
    rw [ewma]
  have fade : speed m' = speed m := by
    unfold speed top capBps fadeSlots
    rw [cfg, move]
  have sizes : size m' = size m := by
    funext i
    unfold size
    rw [set_, fade]
  unfold owedAt counted owed
  rw [set_, sizes, since, due, last]

/-- Each slot that passes adds at most the premium. -/
theorem grows (m : Rec.Market) {slot later : Nat} (le : slot ≤ later) :
    (owedAt m later - owedAt m slot).natAbs ≤ (premium m).natAbs * (later - slot) := by
  rw [owedAt_added, owedAt_added]
  let from' := max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat
  let n := counted m slot - m.premiumSlot.toNat - from'
  let n' := counted m later - m.premiumSlot.toNat - from'
  have le' : n ≤ n' := by
    simp only [n, n', counted]
    omega
  have few : n' - n ≤ later - slot := by
    simp only [n, n', counted]
    omega
  have split : added m later = added m slot + ((List.range' (from' + n) (n' - n)).map (size m)).sum := by
    change ((List.range' from' n').map (size m)).sum =
      ((List.range' from' n).map (size m)).sum + ((List.range' (from' + n) (n' - n)).map (size m)).sum
    rw [show List.range' from' n' = List.range' from' n ++ List.range' (from' + n) (n' - n) by
      rw [List.range'_append_1, show n + (n' - n) = n' by omega], List.map_append, List.sum_append]
  have most : ((List.range' (from' + n) (n' - n)).map (size m)).sum ≤ (premium m).natAbs * (later - slot) := by
    refine Nat.le_trans (sum_le _ _ (premium m).natAbs (fun j => by unfold size; omega)) ?_
    rw [List.length_range', Nat.mul_comm (premium m).natAbs]
    exact Nat.mul_le_mul_right _ few
  rw [split, Int.natCast_add, Int.mul_add, show ∀ a b c : Int, a + (b + c) - (a + b) = c by omega,
    Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (?_ : (premium m).sign.natAbs ≤ 1))
    (by rw [Nat.one_mul]; exact most)
  rcases Int.lt_trichotomy (premium m) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    decide
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    decide

/-! ### A write in between changes nothing: the fade's sum splits exactly -/

/-- `m'` is `m` after a write at `t` that leaves the premium as it is then. -/
structure Written (m m' : Rec.Market) (t : Nat) : Prop where
  prem  : premium m' = premiumAt m t
  since : m'.premiumSlot.toNat = t
  due   : owed m' = owedAt m t
  last  : m'.lastOracleSlot = m.lastOracleSlot
  cfg   : m'.fundingCfg = m.fundingCfg
  move  : m'.maxMoveBps = m.maxMoveBps

theorem speed_same {m m' : Rec.Market} {t : Nat} (w : Written m m' t) : speed m' = speed m := by
  unfold speed top capBps fadeSlots
  rw [w.cfg, w.move]

theorem premium_abs {m m' : Rec.Market} {t : Nat} (w : Written m m' t) :
    (premium m').natAbs = size m (t - m.premiumSlot.toNat) := by
  rw [w.prem]
  unfold premiumAt
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  rcases Int.lt_trichotomy (premium m) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; simp
  · simp [h, size]
  · rw [Int.sign_eq_one_of_pos h]; simp

theorem size_later {m m' : Rec.Market} {t : Nat} (w : Written m m' t) (i : Nat) :
    size m' i = size m (t - m.premiumSlot.toNat + i) := by
  unfold size
  rw [premium_abs w, speed_same w]
  unfold size
  rw [Nat.mul_add, Nat.sub_add_eq]

/-- The later slots count with the same sign: the sign only goes when nothing is left. -/
theorem signed_sum {m m' : Rec.Market} {t : Nat} (w : Written m m' t) (l : List Nat) :
    (premium m').sign * (((l.map (size m')).sum : Nat) : Int) =
      (premium m).sign * (((l.map (fun i => size m (t - m.premiumSlot.toNat + i))).sum : Nat) : Int) := by
  rw [show size m' = fun i => size m (t - m.premiumSlot.toNat + i) from funext (size_later w)]
  by_cases z : size m (t - m.premiumSlot.toNat) = 0
  · have none : (l.map (fun i => size m (t - m.premiumSlot.toNat + i))).sum = 0 := by
      refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      unfold size at z ⊢
      rw [Nat.mul_add]
      omega
    simp [none]
  · have : (premium m').sign = (premium m).sign := by
      rw [w.prem]
      unfold premiumAt
      rw [Int.sign_mul, Int.sign_sign,
        Int.sign_eq_one_of_pos (show (0 : Int) < size m (t - m.premiumSlot.toNat) by omega), Int.mul_one]
    rw [this]

theorem written (m m' : Rec.Market) (t later : Nat) (w : Written m m' t) (set_ : m.premiumSlot.toNat ≤ t)
    (priced : m.lastOracleSlot.toNat ≤ t) (le : t ≤ later) : owedAt m' later = owedAt m later := by
  have due := w.due
  unfold owedAt at due ⊢
  dsimp only at due ⊢
  rw [due, signed_sum w, Int.add_assoc, ← Int.mul_add, ← Int.natCast_add]
  congr 3
  have cap : SLOTS_PER_8H.toNat * 10 = 720000 := by decide
  unfold counted
  rw [w.since, w.last, cap]
  generalize m.premiumSlot.toNat = s at *
  generalize m.lastOracleSlot.toNat = p at *
  have shift : ∀ n, (List.range' 0 n).map (fun i => size m (t - s + i)) = (List.range' (t - s) n).map (size m) := by
    intro n
    rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => by simp
  rw [show max p t - t = 0 by omega, Nat.sub_zero, shift]
  by_cases far : t ≤ p + 720000
  · rw [← List.sum_append_nat, ← List.map_append]
    congr 2
    rw [show t - s = (max p s - s) + (p + min (t - p) 720000 - s - (max p s - s)) by omega, List.range'_append_1]
    congr 1
    omega
  · rw [show p + min (later - p) 720000 - t = 0 by omega]
    simp only [List.range'_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    rw [show min (t - p) 720000 = min (later - p) 720000 by omega]

end Percolator.Core.Proofs.FundingOwedAt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.FundingOwedAt."
