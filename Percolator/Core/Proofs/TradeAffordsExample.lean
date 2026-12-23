import Percolator.Core.Proofs.TradeAffords

/-! # The premises of `single_works` can all hold

Two trades with real numbers that meet every premise at once, so the theorem is not about nothing. The price is $1, the
initial margin 10%, the maintenance margin 5%, the fee 0.1%. -/
namespace Percolator.Core.Proofs.TradeAffordsExample

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (split Split.charged)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeReduces Percolator.Core.Proofs.TradeAffords

def terms : Terms :=
  { mark := 1_000_000, imBps := 1000, mmBps := 500, minMargin := 1000, lendBps := 5000, active := true,
    feeBps := 10, maxContracts := 1_000_000_000_000, maxMoveBps := 500, premium := true }

def fresh : Tally := ⟨0, 0, 0, 0, false⟩
def flat : Position := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-! ### Two newcomers: 100 contracts, 1% above the mark -/

def empty : Book := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, 0, 0, 4611686018427387904⟩
def buy : Order := ⟨4, 100_000_000, 1_010_000⟩
def rich : Purse := ⟨100_000_000, 0, 0, 0, fresh⟩

theorem both_open : ∃ r, (single terms true true buy empty flat flat rich rich).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun _ => ⟨rfl, by decide, by decide, by decide⟩) (fun _ => ⟨rfl, by decide, by decide, by decide⟩)
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inr fun oi h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### The buyer closes a short with a loss of $2, the seller takes it over -/

/-- The index of the short side fell since the buyer's position was last settled: it lost. -/
def held : Book :=
  ⟨⟨0, 100_000_000, 100_000_000⟩, ⟨999_999_800_000_000, 100_000_000, 100_000_000⟩, ⟨0, 0, 0, 0, 0, 0⟩, 2, 0,
    4611686018427387904⟩
def short : Position := ⟨0, 100_000_000, 1_000_000_000_000_000, 0, 5_000_000, 10_000_000, 5_000_000⟩
def atMark : Order := ⟨4, 100_000_000, 0⟩
def holder : Purse := ⟨10_000_000, 5_000_000, 5_000_000, 10_000_000, fresh⟩
def newcomer : Purse := ⟨20_000_000, 0, 0, 0, fresh⟩

example : lossOf held.short.k held.pool (asTrader short) = 2_000_000 := by decide

theorem hands_over : ∃ r, (single terms true true atMark held short flat holder newcomer).eval = .ok r := by
  refine single_works ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_ ?_
    ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) (fun _ => ⟨rfl, by decide, by decide, by decide⟩)
  · exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inl (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

end Percolator.Core.Proofs.TradeAffordsExample
