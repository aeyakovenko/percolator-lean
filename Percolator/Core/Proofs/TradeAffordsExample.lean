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
def flat : Position := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
/-- A factor of one: no bankruptcy has cut the side. -/
def one : UInt64 := 1_000_000_000_000_000_000

/-- Whatever the gains count, they can only help. -/
theorem atLeast {a b : Int} {c : Nat} (h : a ≤ b) : a ≤ b + (c : Int) := by omega

theorem atLeastMore {a b : Int} {c d : Nat} (h : a ≤ b + (c : Int)) : a ≤ b + ((c + d : Nat) : Int) := by omega

/-- The positions of both are within what their side has. -/
theorem sound_of {m : Book} {a b : Position} (sides : (a.long = 0 ∨ a.short = 0) ∧ (b.long = 0 ∨ b.short = 0))
    (within : ∀ p ∈ [a, b], (p.long = 0 ∨ 0 < p.factor.toNat ∧
        p.long.toNat * m.long.factor.toNat ≤ m.long.contracts.toNat * (p.factor.toNat * PARTS.toNat)) ∧
      (p.short = 0 ∨ 0 < p.factor.toNat ∧
        p.short.toNat * m.short.factor.toNat ≤ m.short.contracts.toNat * (p.factor.toNat * PARTS.toNat))) :
    Proofs.TradeEffects.Sound m a b :=
  have wa := within a List.mem_cons_self
  have wb := within b (List.mem_cons_of_mem _ List.mem_cons_self)
  ⟨sides, wa.1, wa.2, wb.1, wb.2⟩

/-! ### Two newcomers: 100 contracts, 1% above the mark -/

def empty : Book :=
  ⟨⟨0, 0, one⟩, ⟨0, 0, one⟩, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 4611686018427387904, 0, 4611686018427387904, 4611686018427387904⟩
def buy : Order := ⟨100_000_000, 1_010_000⟩
def rich : Purse := ⟨100_000_000, 0, 0, 0, fresh⟩

theorem both_open : ∃ r, (single terms true true 0 0 buy 0 empty flat flat rich rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · refine ⟨by decide, by decide, sound_of (by decide) (by decide), by decide, by decide, .inr (by decide),
      by decide, by decide, .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### The buyer can only open with the gains that they have elsewhere

100 contracts need $10 of initial margin and cost $1.10. The buyer has $8 and $5 of credit from another market. -/

def poor : Purse := ⟨8_000_000, 0, 0, 0, fresh⟩

example : ¬ (11_100_000 ≤ poor.free.toNat) := by decide

theorem needs_credit : ∃ r, (single terms true true 5_000_000 0 buy 0 empty flat flat poor rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeastMore ?_; decide⟩)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · refine ⟨by decide, by decide, sound_of (by decide) (by decide), by decide, by decide, .inr (by decide),
      by decide, by decide, .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### The buyer closes a short with a loss of $2, the seller takes it over -/

/-- The index of the short side fell since the buyer's position was last settled: it lost. -/
def held : Book :=
  ⟨⟨0, 100_000_000, one⟩, ⟨999_999_800_000_000, 100_000_000, one⟩, ⟨0, 0, 0, 0⟩, 1, 1, 2, 0,
    4611686018427387904, 0, 4611686018427387904, 4611686018427387904⟩
def short : Position :=
  ⟨0, 100_000_000_000_000, one, 1_000_000_000_000_000, 0, 5_000_000, 10_000_000, 5_000_000⟩
def atMark : Order := ⟨100_000_000, 0⟩
def holder : Purse := ⟨10_000_000, 5_000_000, 5_000_000, 10_000_000, fresh⟩
def newcomer : Purse := ⟨20_000_000, 0, 0, 0, fresh⟩

example : lossOf held.short.k held.pool (asTrader short) = 2_000_000 := by decide

theorem hands_over : ∃ r, (single terms true true 0 0 atMark 0 held short flat holder newcomer).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide))
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · exact ⟨by decide, by decide, sound_of (by decide) (by decide), by decide, by decide, .inl (by decide),
      by decide, by decide, .inl (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Two newcomers in a market that a liquidation has cut

The long side keeps a third of its size, and the third does not divide evenly. -/

def cut : Book := ⟨⟨0, 50_000_000, 333_333_333_333_333_333⟩, ⟨0, 50_000_000, one⟩, ⟨0, 0, 0, 0⟩, 1, 1, 2, 0,
  4611686018427387904, 0, 4611686018427387904, 4611686018427387904⟩

theorem open_in_cut : ∃ r, (single terms true true 0 0 buy 0 cut flat flat rich rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    (by decide) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
    (fun _ => ⟨rfl, by decide, by decide, fun _ => by refine atLeast ?_; decide⟩)
  · refine ⟨by decide, by decide, sound_of (by decide) (by decide), by decide, by decide, .inr (by decide),
      by decide, by decide, .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Refused: paying one's own money out through a price far from the mark

A owns $1000: $9000 of contracts in another market (initial margin $900) and $10 short here. B, a second account of the
same trader, is $10 long here. Both only close, so the price is not limited: at 50 times the mark A would pay B $490
and keep $510 behind $900 of initial margin. Who pays outside the band needs initial margin, so the check says no. -/

def both : Book := ⟨⟨10 ^ 15, 10_000_000, one⟩, ⟨10 ^ 15, 10_000_000, one⟩, ⟨0, 0, 0, 0⟩, 1, 1, 2, 0,
  4611686018427387904, 0, 4611686018427387904, 4611686018427387904⟩
def shortY : Position := ⟨0, 10_000_000_000_000, one, 10 ^ 15, 0, 500_000, 1_000_000, 500_000⟩
def longY : Position := ⟨10_000_000_000_000, 0, one, 10 ^ 15, 0, 500_000, 1_000_000, 500_000⟩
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

/-! ### Half a contract

A position can hold a fraction of a contract, which `position` does not count. It stays when the trader buys more on the
same side. It is dropped when the trader buys on the other side: there is no whole contract to take off, so all of them
are taken. -/

def one_left : Book :=
  ⟨⟨0, 1, one⟩, ⟨0, 1, one⟩, ⟨0, 0, 0, 0⟩, 1, 1, 2, 0, 4611686018427387904, 0, 4611686018427387904, 4611686018427387904⟩
def halfLong : Position := ⟨500_000, 0, one, 0, 0, 0, 0, 0⟩
def halfShort : Position := ⟨0, 500_000, one, 0, 0, 0, 0, 0⟩

/-- What the buyer holds, long and short, after buying 100 000 000 contracts. -/
def bought (a : Position) : Option (UInt64 × UInt64) :=
  (fill terms buy 0 one_left a flat).eval.toOption.map fun r => (r.2.1.1.long, r.2.1.1.short)

#guard bought halfLong == some (100_000_000_500_000, 0)
#guard bought halfShort == some (100_000_000_000_000, 0)

end Percolator.Core.Proofs.TradeAffordsExample
