import Percolator.Core.Proofs.TradeAffords

/-! # The premises of `single_works` can all hold

Trades with real numbers that meet every premise at once, so the theorem is not about nothing. The price is $1, the
initial margin 10%, the maintenance margin 5%, the fee 0.1%. -/
namespace Percolator.Core.Proofs.TradeAffordsExample

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split.charged)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeReduces Percolator.Core.Proofs.TradeAffords

def terms : Terms :=
  { mark := 1_000_000, imBps := 1000, mmBps := 500, minMargin := 1000, lendBps := 5000, newMoney := 0, active := true,
    feeBps := 10, maxContracts := 1_000_000_000_000, premTop := 50_000_000_000, premSpeed := 0, lastSlot := 0,
    premium := true }

def fresh : Tally := ⟨0, 0, 0, 0, false⟩
def flat : Position := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Whatever the gains count, they can only help. -/
theorem atLeast {a b : Int} {c : Nat} (h : a ≤ b) : a ≤ b + (c : Int) := by omega

theorem atLeastMore {a b : Int} {c d : Nat} (h : a ≤ b + (c : Int)) : a ≤ b + ((c + d : Nat) : Int) := by omega

/-! ### Two newcomers: 100 contracts, 1% above the mark -/

def empty : Book := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0, 0⟩, 0, 0, 4611686018427387904, 0, 4611686018427387904⟩
def buy : Order := ⟨100_000_000, 1_010_000⟩
def rich : Purse := ⟨100_000_000, 0, 0, 0, fresh⟩

theorem both_open : ∃ r, (single terms true true 0 0 buy 0 empty flat flat rich rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### The buyer can only open with the gains that they have elsewhere

100 contracts need $10 of initial margin and cost $1.10. The buyer has $8 and $5 of credit from another market. -/

def poor : Purse := ⟨8_000_000, 0, 0, 0, fresh⟩

example : ¬ (11_100_000 ≤ poor.free.toNat) := by decide

theorem needs_credit : ∃ r, (single terms true true 5_000_000 0 buy 0 empty flat flat poor rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeastMore ?_; decide⟩)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### The buyer closes a short with a loss of $2, the seller takes it over -/

/-- The index of the short side fell since the buyer's position was last settled: it lost. -/
def held : Book :=
  ⟨⟨0, 100_000_000, 100_000_000⟩, ⟨999_999_800_000_000, 100_000_000, 100_000_000⟩, ⟨0, 0, 0, 0⟩, 2, 0,
    4611686018427387904, 0, 4611686018427387904⟩
def short : Position := ⟨0, 100_000_000, 1_000_000_000_000_000, 0, 5_000_000, 10_000_000, 5_000_000⟩
def atMark : Order := ⟨100_000_000, 0⟩
def holder : Purse := ⟨10_000_000, 5_000_000, 5_000_000, 10_000_000, fresh⟩
def newcomer : Purse := ⟨20_000_000, 0, 0, 0, fresh⟩

example : lossOf held.short.k held.pool (asTrader short) = 2_000_000 := by decide

theorem hands_over : ∃ r, (single terms true true 0 0 atMark 0 held short flat holder newcomer).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide))
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inl (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### Two newcomers in a market that a liquidation has cut

The long side has 3 units for every contract left, and the units do not divide evenly. -/

def cut : Book := ⟨⟨0, 50_000_000, 150_000_001⟩, ⟨0, 50_000_000, 50_000_000⟩, ⟨0, 0, 0, 0⟩, 2, 0, 4611686018427387904,
  0, 4611686018427387904⟩

theorem open_in_cut : ∃ r, (single terms true true 0 0 buy 0 cut flat flat rich rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### Refused: paying one's own money out through a price far from the mark

A owns $1000: $9000 of contracts in another market (initial margin $900) and $10 short here. B, a second account of the
same trader, is $10 long here. Both only close, so the price is not limited: at 50 times the mark A would pay B $490
and keep $510 behind $900 of initial margin. Who pays outside the band needs initial margin, so the check says no. -/

def both : Book := ⟨⟨10 ^ 15, 10_000_000, 10_000_000⟩, ⟨10 ^ 15, 10_000_000, 10_000_000⟩, ⟨0, 0, 0, 0⟩, 2, 0,
  4611686018427387904, 0, 4611686018427387904⟩
def shortY : Position := ⟨0, 10_000_000, 10 ^ 15, 0, 500_000, 1_000_000, 500_000⟩
def longY : Position := ⟨10_000_000, 0, 10 ^ 15, 0, 500_000, 1_000_000, 500_000⟩
def purseA : Purse := ⟨549_500_000, 450_500_000, 450_500_000, 901_000_000, fresh⟩
def purseB : Purse := ⟨100_000_000, 500_000, 500_000, 1_000_000, fresh⟩
def closeAt (price : UInt64) : Order := ⟨10_000_000, price⟩

def accepted (price : UInt64) : Bool :=
  (single terms true true 0 0 (closeAt price) 0 both shortY longY purseA purseB).eval.toOption.isSome

-- the fill itself takes the price, the check of A's money does not
#guard (fill terms (closeAt 50_000_000) 0 both shortY longY).eval.toOption.isSome
#guard match (single terms true true 0 0 (closeAt 50_000_000) 0 both shortY longY purseA purseB).eval with
  | .error e => e == PErr.insufficientMargin
  | .ok _ => false
-- at the mark and at the edge of the band the same close works
#guard accepted 1_000_000
#guard accepted 1_050_000
-- outside the band it works if the money still covers the $900: $50 leave $950
#guard accepted 6_000_000

end Percolator.Core.Proofs.TradeAffordsExample
