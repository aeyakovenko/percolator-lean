import Percolator.Core.Proofs.TradeRows
import Percolator.Core.Audit.Trade

/-!
# The program looks a position up by the market's number, the promises by the market's address

`good_of` and `held_read`: in a sane DEX, if every market of a portfolio is among the passed ones and no two passed
markets have one number, both find the same record.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeBridge

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeRows (held held_some held_none)

theorem mem_positions {c : Chain} {p : Pubkey} {l : Rec.Leg} :
    l ∈ positions c p ↔ ∃ j < 8, positionIn (c.acctOrEmpty p).data j = l ∧ l.active ≠ 0 := by
  simp only [positions, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨⟨j, lt, rfl⟩, used⟩
    exact ⟨j, lt, rfl, used⟩
  · rintro ⟨j, lt, rfl, used⟩
    exact ⟨⟨j, lt, rfl⟩, used⟩

/-- No number twice in the list: no number in two places. -/
theorem places_once {f : Nat → Rec.Leg} : ∀ {l : List Nat},
    (((l.map f).filter (·.active ≠ 0)).map (·.marketId)).Nodup → ∀ i ∈ l, ∀ j ∈ l, (f i).active ≠ 0 →
    (f j).active ≠ 0 → (f i).marketId = (f j).marketId → i = j
  | [], _, _, h, _, _, _, _, _ => absurd h List.not_mem_nil
  | k :: l, nodup, i, hi, j, hj, ui, uj, same => by
    by_cases used : (f k).active ≠ 0
    case neg =>
      rw [List.map_cons, List.filter_cons_of_neg (by simpa using used)] at nodup
      have ne : ∀ a, (f a).active ≠ 0 → a ≠ k := fun a u e => used (e ▸ u)
      exact places_once nodup i ((List.mem_cons.mp hi).resolve_left (ne i ui)) j
        ((List.mem_cons.mp hj).resolve_left (ne j uj)) ui uj same
    case pos =>
      rw [List.map_cons, List.filter_cons_of_pos (by simpa using used), List.map_cons, List.nodup_cons] at nodup
      have other : ∀ a ∈ l, (f a).active ≠ 0 → (f a).marketId ≠ (f k).marketId := fun a mem u e =>
        nodup.1 (List.mem_map.mpr ⟨f a, List.mem_filter.mpr ⟨List.mem_map_of_mem mem, by simpa using u⟩, e⟩)
      rcases List.mem_cons.mp hi with rfl | hi'
      · rcases List.mem_cons.mp hj with rfl | hj'
        · rfl
        · exact absurd same.symm (other j hj' uj)
      · rcases List.mem_cons.mp hj with rfl | hj'
        · exact absurd same (other i hi' ui)
        · exact places_once nodup.2 i hi' j hj' ui uj same

theorem good_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    TradeRows.Good (c.acctOrEmpty p).data := by
  obtain ⟨-, free, once, -⟩ := sane.2.1 p is
  exact ⟨is.2.1, free, fun i hi j hj ui uj same =>
    places_once once i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) ui uj same⟩

/-- The number that the table finds is the market at this address. `passed`: the passed markets. -/
theorem held_read {c : Chain} {pid dex p k : Pubkey} {passed : List Pubkey} (sane : Sane c pid dex)
    (is : PortfolioOf c pid dex p) (markets : ∀ m ∈ passed, MarketOf c pid dex m)
    (apart : ∀ m ∈ passed, ∀ m' ∈ passed, (marketAt c m).marketId = (marketAt c m').marketId → m = m')
    (all : ∀ l ∈ positions c p, l.market ∈ passed) (mem : k ∈ passed) :
    held (c.acctOrEmpty p).data (marketAt c k).marketId = TradeDone.read c p k := by
  have good := good_of sane is
  have named : ∀ l ∈ positions c p, l.marketId = (marketAt c l.market).marketId := fun l hl =>
    ((sane.2.1 p is).2.2.2 l hl).2.1
  have iff : ∀ l ∈ positions c p, (l.marketId = (marketAt c k).marketId ↔ l.market = k) := fun l hl => by
    constructor
    · intro same
      exact apart _ (all l hl) _ mem ((named l hl).symm.trans same)
    · intro same
      rw [named l hl, same]
  unfold TradeDone.read
  split
  · next l rest first =>
    have inLegs : l ∈ legsIn c p k := first ▸ List.mem_cons_self
    obtain ⟨hl, at_⟩ := List.mem_filter.mp inLegs
    obtain ⟨j, lt, rfl, used⟩ := mem_positions.mp hl
    exact held_some good lt used ((iff _ hl).mpr (of_decide_eq_true at_))
  · next none =>
    refine held_none fun j lt used same => ?_
    have hl : positionIn (c.acctOrEmpty p).data j ∈ positions c p := mem_positions.mpr ⟨j, lt, rfl, used⟩
    have : positionIn (c.acctOrEmpty p).data j ∈ legsIn c p k :=
      List.mem_filter.mpr ⟨hl, decide_eq_true ((iff _ hl).mp same)⟩
    rw [none] at this
    exact List.not_mem_nil this

/-- In a sane DEX a flat record holds no margin, and none is needed for it. -/
theorem sane_flat_no_margin {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {l : Rec.Leg} (member : l ∈ positions c p) (flat : l.side = SIDE_FLAT) (m : Rec.Market) :
    l.cachedMm = 0 ∧ l.cachedIm = 0 ∧ mm l m = 0 ∧ im l m = 0 := by
  have none := ((sane.2.1 p isP).2.2.2 l member).2.2.2.2.1.mp flat
  obtain ⟨j, small, is, -⟩ := mem_positions.mp member
  have zero := (sane.2.1 p isP).1.2.2.2 j small (.inr (by rw [is]; exact flat))
  rw [is] at zero
  unfold mm im marginNeeded
  exact ⟨zero.2.1, zero.2.2, ite_eq_left none, ite_eq_left none⟩

end Percolator.Core.Proofs.TradeBridge
