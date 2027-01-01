import Percolator.Core.Proofs.CrossMarginFull
import Percolator.Core.Proofs.StoryBothWays

/-!
# Every gain becomes cash, on the history

`Headline.EveryGainBecomesCash` at the end where each of Ann, Bob and Cleo has something to win or lose and nobody has
booked any of it (`StoryBothWays.apart`). All that the sentence asks holds there together.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryCrossMargin

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Story Percolator.Core.Proofs.StoryBothWays

theorem small_apart : Small apart := small_of (by decide +kernel)

theorem fits_apart : Fits (chain apart) :=
  fits_of (by decide +kernel) apart_first _ apart_positions (by each)

theorem pays (who : Who) : PaysOwnLosses (chain apart) who.place := by
  unfold PaysOwnLosses
  rw [apart_positions who]
  unfold shortBy booked result
  cases who <;> decide +kernel

theorem active (who : Who) : ∀ l ∈ positions (chain apart) who.place,
    (marketAt (chain apart) l.market).status = STATUS_ACTIVE ∧
    (marketAt (chain apart) l.market).totalPosPnl.toNat + tokens (chain apart) vault ≤ most ∧
    (l.market = market ∨ l.market = second) := by
  rw [apart_positions who]
  cases who <;> decide +kernel

/-- Three traders, two markets: at most six unsigned refreshes bring each of the three up to date. Their cash and unpaid
    gains are then all that they were worth, and a market with no ROUNDING WON (`won`) leaves no gain unpaid. -/
theorem cashed : ∃ won : Pubkey → Rat, ∃ calls c', calls ≤ 6 ∧ Exit.Unsigned dep.progId (chain apart) calls c' ∧
    ∀ p ∈ [ann, bob, cleo], (money c' p + ((positions c' p).map (·.posPnl.toNat)).sum : Int) = worthNow (chain apart) p ∧
      ∀ l ∈ positions c' p, won l.market ≤ 0 → l.posPnl = 0 := by
  have vaultIs : (dexAt (chain apart) dex).vaultPda = vault := by decide +kernel
  have is : ∀ p ∈ [ann, bob, cleo], ∃ who : Who, p = who.place := by
    intro p member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨.one, rfl⟩
    · exact ⟨.two, rfl⟩
    · exact ⟨.three, rfl⟩
  have reached_ := way_withMarket.trans way_apart
  have histories : ∀ k, k = market ∨ k = second → ∃ won cut, History dep dex k (chain apart) won cut := by
    rintro k (rfl | rfl)
    · exact history_market reached_
    · exact history_second reached_
  let won : Pubkey → Rat := fun k =>
    open Classical in if h : k = market ∨ k = second then (histories k h).choose else 0
  have counted : ∀ k, k = market ∨ k = second → ∃ cut, History dep dex k (chain apart) (won k) cut := by
    intro k h
    have same : won k = (histories k h).choose := dif_pos h
    rw [same]
    exact (histories k h).choose_spec
  obtain ⟨calls, c', few, unsigned, each_⟩ := CrossMarginFull.everyGainBecomesCash dep (chain apart) dex
    [ann, bob, cleo] won apart_reached
    (show (_ ∧ _ ∧ _) by decide +kernel) (vaultIs ▸ onlyItSigns.1)
    (by rw [vaultIs]; decide +kernel)
    (fun k => Nat.le_trans (size_le small_apart k) (by decide))
    (by decide +kernel)
    (fun p member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide +kernel)
    (fun p there _ => by
      obtain ⟨who, rfl⟩ := who_of (w := apart) (by decide +kernel) there
      cases who <;> decide)
    (fun p member => by
      obtain ⟨who, rfl⟩ := is p member
      refine ⟨pays who, fun l inside => ?_⟩
      obtain ⟨on, -, which⟩ := active who l inside
      refine ⟨on, ?_⟩
      refine ⟨counted _ which, ?_⟩
      rcases which with h | h <;> rw [h]
      · exact fits_apart.1
      · exact fits_apart.2.1)
    (fun p member l inside => by
      obtain ⟨who, rfl⟩ := is p member
      rw [vaultIs]
      exact (active who l inside).2.1)
  exact ⟨won, calls, c', few, unsigned, fun p member =>
    ⟨(each_ p member).2.1, fun l inside => ((each_ p member).2.2.1 l inside).2⟩⟩

end Percolator.Core.Proofs.StoryCrossMargin

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryCrossMargin."
