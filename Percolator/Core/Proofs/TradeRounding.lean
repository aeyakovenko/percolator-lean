import Percolator.Core.Proofs.Settle

/-! # Rounding limits of a trade that is booked in pieces

One fill can have three pieces: both sides close, one side hands over, both sides open. The program rounds each piece by
itself. These limits hold for any split. -/
namespace Percolator.Core.Proofs.TradeRounding

open Percolator.Core.Proofs.Settle (ceilDiv)

/-- Price difference: three pieces cost at most 2 of the smallest money units more than the whole. -/
theorem price_pieces (a b c : Nat) : ceilDiv (a + b + c) 1000000 ≤ ceilDiv a 1000000 + ceilDiv b 1000000 +
    ceilDiv c 1000000 ∧ ceilDiv a 1000000 + ceilDiv b 1000000 + ceilDiv c 1000000 ≤
      ceilDiv (a + b + c) 1000000 + 2 := by
  simp only [Proofs.Settle.ceilDiv_eq]
  omega

/-- Fee: only a hand-over and an opening are charged. Two pieces cost at most 2 units more than the whole, if the fee
    is at most the whole value. -/
theorem fee_pieces {a b f : Nat} (hf : f ≤ 10000) :
    ceilDiv (ceilDiv a 1000000 * f) 10000 + ceilDiv (ceilDiv b 1000000 * f) 10000 ≤
      ceilDiv (ceilDiv (a + b) 1000000 * f) 10000 + 2 := by
  have h : ceilDiv a 1000000 + ceilDiv b 1000000 ≤ ceilDiv (a + b) 1000000 + 1 := by
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have m := Nat.mul_le_mul_right f h
  rw [Nat.add_mul, Nat.add_mul] at m
  generalize ceilDiv a 1000000 * f = x at *
  generalize ceilDiv b 1000000 * f = y at *
  generalize ceilDiv (a + b) 1000000 * f = z at *
  simp only [Proofs.Settle.ceilDiv_eq]
  omega

/-- Fewer contracts never pay a higher fee. -/
theorem fee_mono {a b f : Nat} (h : a ≤ b) :
    ceilDiv (ceilDiv a 1000000 * f) 10000 ≤ ceilDiv (ceilDiv b 1000000 * f) 10000 := by
  have h1 : ceilDiv a 1000000 ≤ ceilDiv b 1000000 := by
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have m := Nat.mul_le_mul_right f h1
  generalize ceilDiv a 1000000 * f = x at *
  generalize ceilDiv b 1000000 * f = y at *
  simp only [Proofs.Settle.ceilDiv_eq]
  omega

/-- Premium average: two moves towards the same target, each by at most a quarter of the way, go at most 7/16 of it. -/
theorem premium_pieces {old mid new target : Int}
    (h : min mid target ≤ new ∧ new ≤ max mid target) (q1 : 4 * (mid - old).natAbs ≤ (target - old).natAbs)
    (q2 : 4 * (new - mid).natAbs ≤ (target - mid).natAbs) :
    16 * (new - old).natAbs ≤ 7 * (target - old).natAbs := by
  omega

end Percolator.Core.Proofs.TradeRounding
