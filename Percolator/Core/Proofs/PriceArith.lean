import Percolator.Core.Audit.Cranks
import Percolator.Core.Proofs.FundingArith

/-!
# The arithmetic of a price update, on the page's numbers

What is charged is at most what is owed; what is owed afterwards; and what two updates charge and leave adds up to what
one does.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.PriceArith

open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Cranks Percolator.Core.Proofs.FundingArith

/-! ### Plain numbers -/

/-- The premium-slots of a funding, rounded up, are at most those it was taken from. -/
theorem ceil_le (f a mark pu : Nat) (h : f ≤ a * mark / pu) : (f * pu + mark - 1) / mark ≤ a := by
  rcases Nat.eq_zero_or_pos mark with zero | pos
  · simp [zero]
  have le : f * pu ≤ a * mark := Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self _ _)
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
  omega

/-- What is charged and what is left of an amount within the cap are that amount. -/
theorem took_left (o : Int) (c cap : Nat) (charged : c ≤ o.natAbs) (within : o.natAbs ≤ cap) :
    o.sign * c + o.sign * min (o.natAbs - c) cap = o := by
  rw [Nat.min_eq_left (by omega), ← Int.mul_add, ← Int.natCast_add, Nat.add_sub_cancel' charged,
    Int.sign_mul_natAbs]

/-- What was charged lies between 0 and what was owed. -/
theorem took_between (o : Int) (c : Nat) (charged : c ≤ o.natAbs) :
    (0 ≤ o.sign * c ∧ o.sign * c ≤ o) ∨ (o ≤ o.sign * c ∧ o.sign * c ≤ 0) := by
  rcases Int.lt_trichotomy o 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    omega
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    omega

/-- **Two updates.** The first finds `o` and charges `c` of it; then the premium adds `s`; the second charges `c'`.
Both amounts and `s` are within the cap: all that is charged, and what is left, is `o + s`. -/
theorem two_updates (o s : Int) (c c' cap : Nat) (first : c ≤ o.natAbs) (_old : o.natAbs ≤ cap)
    (all : (o + s).natAbs ≤ cap) (more : s.natAbs ≤ cap) (second : c' ≤ (o - o.sign * c + s).natAbs) :
    o.sign * c + (o - o.sign * c + s).sign * c' +
      (o - o.sign * c + s).sign * min ((o - o.sign * c + s).natAbs - c') cap = o + s := by
  have between := took_between o c first
  have within : (o - o.sign * c + s).natAbs ≤ cap := by omega
  have := took_left (o - o.sign * c + s) c' cap second within
  omega

/-! ### The page's numbers -/

theorem charged_le (d : Price) : d.charged ≤ d.owed.natAbs := by
  unfold Price.charged
  refine ceil_le _ _ _ _ ?_
  unfold Price.funding
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem left_le (d : Price) : d.left.natAbs ≤ Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) := by
  unfold Price.left
  split
  · exact Nat.zero_le _
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) (Nat.min_le_right _ _))
  rcases Int.lt_trichotomy d.owed 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    decide
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    decide

/-! ### What a market within the limits gives -/

theorem within {m : Rec.Market} (lim : Limits m) :
    Bounded m ∧ m.maxMoveBps.toNat ≤ 1500 ∧ m.markPrice.toNat ≤ MAX_PRICE.toNat ∧ m.oiLong.toNat ≤ MAX_OI.toNat ∧
      m.oiShort.toNat ≤ MAX_OI.toNat := by
  obtain ⟨_, long, short, _, _, _, _, _, _, _, _, _, _, _, _, _, move, mark, premium, owed, _⟩ := lim
  exact ⟨⟨premium, owed⟩, UInt64.le_iff_toNat_le.mp move, UInt64.le_iff_toNat_le.mp mark,
    UInt64.le_iff_toNat_le.mp long, UInt64.le_iff_toNat_le.mp short⟩

/-- The most that stays owed fits far inside a word. -/
theorem cap_le_word {m : Rec.Market} (lim : Limits m) :
    Funding.top m * (SLOTS_PER_8H.toNat * 10) ≤ 150000000000 * 720000 := by
  rw [eighty_page]
  exact Nat.mul_le_mul_right _ (top_le m (within lim).2.1)

/-- What is owed, as it is stored and read back. -/
theorem stored_owed (x : Int) (small : x.natAbs ≤ 150000000000 * 720000) :
    ((UInt64.ofNat (PREM_ZERO.toNat + x).toNat).toNat : Int) - PREM_ZERO.toNat = x := by
  have z := zero_nat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### What is owed adds up over two updates -/

/-- The slots up to `s`, and then those from `s` on, are the slots up to `f`. -/
theorem added_split (m : Rec.Market) (s f : UInt64) (first : m.lastOracleSlot.toNat ≤ s.toNat)
    (second : s.toNat ≤ f.toNat) (wait : f.toNat ≤ m.lastOracleSlot.toNat + SLOTS_PER_8H.toNat * 10) :
    added m f.toNat = added m s.toNat + added { m with lastOracleSlot := s } f.toNat := by
  rw [eighty_page] at wait
  have counted : ∀ (a : Rec.Market) (t : Nat), a.lastOracleSlot.toNat ≤ t → t ≤ a.lastOracleSlot.toNat + 720000 →
      Funding.counted a t = t := fun a t low high => by
    unfold Funding.counted
    rw [eighty_page]
    omega
  have c1 : Funding.counted m s.toNat = s.toNat := counted m _ first (by omega)
  have c2 : Funding.counted m f.toNat = f.toNat := counted m _ (by omega) wait
  have c3 : Funding.counted { m with lastOracleSlot := s } f.toNat = f.toNat :=
    counted _ _ second (show f.toNat ≤ s.toNat + 720000 by omega)
  have sizes : Funding.size { m with lastOracleSlot := s } = Funding.size m := rfl
  unfold added
  dsimp only
  rw [c1, c2, c3, sizes, ← List.sum_append, ← List.map_append]
  refine congrArg (fun l => (List.map (Funding.size m) l).sum) ?_
  by_cases later : m.premiumSlot.toNat ≤ s.toNat
  · have next : max s.toNat m.premiumSlot.toNat - m.premiumSlot.toNat =
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) +
          1 * (s.toNat - m.premiumSlot.toNat -
            (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat)) := by omega
    rw [next, List.range'_append]
    congr 1
    omega
  · have zero : s.toNat - m.premiumSlot.toNat -
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) = 0 := by omega
    have start : max s.toNat m.premiumSlot.toNat - m.premiumSlot.toNat =
        max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat := by omega
    rw [zero, start, List.range'_zero, List.nil_append]

/-- What the premium adds in at most 80 hours is within the cap. -/
theorem added_within (m : Rec.Market) (slot : Nat) (premium : (Funding.premium m).natAbs ≤ Funding.top m) :
    ((Funding.premium m).sign * (added m slot : Int)).natAbs ≤ Funding.top m * (SLOTS_PER_8H.toNat * 10) := by
  have slots : Funding.counted m slot - max m.lastOracleSlot.toNat m.premiumSlot.toNat ≤ SLOTS_PER_8H.toNat * 10 := by
    unfold Funding.counted
    omega
  have most : added m slot ≤ Funding.top m * (SLOTS_PER_8H.toNat * 10) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (added_le m slot) (Nat.mul_le_mul slots premium)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) most)
  rcases Int.lt_trichotomy (Funding.premium m) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    decide
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    decide

end Percolator.Core.Proofs.PriceArith
