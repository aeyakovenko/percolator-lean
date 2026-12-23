import Percolator.Core.Proofs.ClearPositionFacts

/-! # Proofs of the promises in `Audit/ClearPosition.lean` -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition

theorem mem_positions {c : Chain} {p : Pubkey} {x : Rec.Leg} :
    x ∈ positions c p ↔ ∃ j < 8, positionIn (c.acctOrEmpty p).data j = x ∧ x.active ≠ 0 := by
  unfold positions
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, hj, e⟩, a⟩
    exact ⟨j, hj, e, a⟩
  · rintro ⟨j, hj, e, a⟩
    exact ⟨⟨j, hj, e⟩, a⟩

/-- Two places in use with the same market number are the same place. -/
theorem one_place {c : Chain} {p : Pubkey} (once : ((positions c p).map (·.marketId)).Nodup) {i j : Nat}
    (hi : i < 8) (hj : j < 8) (ai : (positionIn (c.acctOrEmpty p).data i).active ≠ 0)
    (aj : (positionIn (c.acctOrEmpty p).data j).active ≠ 0)
    (e : (positionIn (c.acctOrEmpty p).data i).marketId = (positionIn (c.acctOrEmpty p).data j).marketId) : i = j := by
  unfold positions at once
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_map, List.pairwise_iff_getElem] at once
  simp only [List.length_range, List.getElem_range, decide_eq_true_eq] at once
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (once i j hi hj h ai aj)
  · exact h
  · exact absurd e.symm (once j i hj hi h aj ai)

variable {r : Clear} {i : Nat} {l : Rec.Leg} {n' : Numbers} {k : UInt64}

theorem Facts.member (f : Facts r i l n' k) : l ∈ positions r.c r.pfl.key :=
  mem_positions.mpr ⟨i, f.small, f.here, f.used⟩

theorem Facts.isMarket (f : Facts r i l n' k) : MarketOf r.c r.pid r.dex r.mkt.key := by
  have := ((r.sane.2.1 r.pfl.key r.ours).2.2.2 l f.member).1
  rwa [f.market] at this

/-- Sentence 1. -/
theorem only_dead (f : Facts r i l n' k) : OnlyDeadOrWindingDown r l := by
  refine ⟨?_, f.isMarket, f.member, f.market, f.open_, f.settled, ?_⟩
  · have size := f.data
    have first := r.isClear
    generalize r.ix = ix at size first
    obtain ⟨⟨data⟩⟩ := ix
    match data, size with
    | [b], _ =>
      change b = _ at first
      rw [first]
  · rcases f.status with s | s
    · refine .inr ⟨s, ?_⟩
      rcases f.closed.allowed with w | w
      · have : r.m.status = STATUS_WINDDOWN := beq_iff_eq.mp w
        rw [s] at this
        exact absurd this (by decide)
      · exact w
    · exact .inl s

theorem header_eq (f : Facts r i l n' k) : r.h' = { r.h with
    capital := n'.free, totalLockedMm := n'.locked, totalMm := n'.mm, totalIm := n'.im } := by
  obtain ⟨p, at_, -, now⟩ := f.portfolioAfter
  have small := f.small
  change Rec.Portfolio.readBytes (r.after.acctOrEmpty r.pfl.key).data = _
  rw [now]
  exact header_after f.portfolioSize (by omega) (by omega) _ _

/-- The position with nothing but its unpaid gain. -/
abbrev flatOf (l : Rec.Leg) : Rec.Leg :=
  { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }

theorem places_after (f : Facts r i l n' k) :
    (∀ j, j ≠ i → positionIn (r.after.acctOrEmpty r.pfl.key).data j = positionIn (r.c.acctOrEmpty r.pfl.key).data j) ∧
    (l.posPnl ≠ 0 → positionIn (r.after.acctOrEmpty r.pfl.key).data i = flatOf l) ∧
    (l.posPnl = 0 → positionIn (r.after.acctOrEmpty r.pfl.key).data i = noPosition) := by
  obtain ⟨p, at_, empty, now⟩ := f.portfolioAfter
  have small := f.small
  rw [now]
  refine ⟨fun j ne => others_after at_ small ne _ _ _, fun gain => ?_, fun none_ => ?_⟩
  · have e : p.empty = false := by
      rw [empty]
      exact beq_false_of_ne gain
    have := kept_after f.portfolioSize (by omega) (by omega) e n'
    rw [at_, ← positionIn_eq, ← positionIn_eq, f.here] at this
    exact this
  · have e : p.empty = true := by
      rw [empty, none_]
      rfl
    have paid : byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (144 + i * 104 + 64) = 0 :=
      (congrArg Rec.Leg.posPnl ((positionIn_eq _ _).symm.trans f.here)).trans none_
    have := gone_place f.portfolioSize (by omega) (by omega) e
      (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (144 + i * 104)) n' (at_ ▸ paid)
    rw [at_, ← positionIn_eq] at this
    exact this

/-- Sentence 2. -/
theorem money_free (f : Facts r i l n' k) : MyMoneyIsFree r l := by
  have h := header_eq f
  have small := f.small
  obtain ⟨others, stays, gone⟩ := places_after f
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [h]
    exact f.closed.free
  · unfold OnlySums
    rw [h]
  · have once := (r.sane.2.1 r.pfl.key r.ours).2.2.1
    have at_i (h : l.posPnl ≠ 0) : (flatOf l).active ≠ 0 := f.used
    constructor
    · intro member
      obtain ⟨j, hj, e, a⟩ := mem_positions.mp member
      by_cases ne : j = i
      · subst ne
        by_cases gain : l.posPnl = 0
        · exact absurd (e.symm.trans (gone gain) ▸ rfl) a
        · exact .inr ⟨e.symm.trans (stays gain), UInt64.pos_iff_ne_zero.mpr gain⟩
      · rw [others j ne] at e
        refine .inl ⟨mem_positions.mpr ⟨j, hj, e, a⟩, fun same => ne ?_⟩
        refine one_place once hj small (e ▸ a) (f.here ▸ f.used) ?_
        rw [e, f.here, same]
    · rintro (⟨member, other⟩ | ⟨rfl, gain⟩)
      · obtain ⟨j, hj, e, a⟩ := mem_positions.mp member
        have ne : j ≠ i := fun same => other (by rw [← e, same, f.here])
        exact mem_positions.mpr ⟨j, hj, (others j ne).trans e, a⟩
      · exact mem_positions.mpr ⟨i, small, stays (UInt64.pos_iff_ne_zero.mp gain), f.used⟩

theorem market_eq (f : Facts r i l n' k) : r.m' = if l.side = SIDE_LONG
    then { r.m with oiLong := n'.contracts, rawBasisLong := n'.units, adlLong := k, activeLegs := n'.openPositions }
    else { r.m with oiShort := n'.contracts, rawBasisShort := n'.units, adlShort := k,
                    activeLegs := n'.openPositions } := by
  change Rec.Market.readBytes (r.after.acctOrEmpty r.mkt.key).data = _
  rw [f.marketAfter]
  unfold sideOf
  split
  · exact market_long f.marketSize _ _
  · exact market_short f.marketSize _ _

/-- Sentence 3. -/
theorem others_keep (f : Facts r i l n' k) : OthersKeepTheirs r l := by
  have c := f.closed
  have m := market_eq f
  have gone : held (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (144 + i * 104)))
      (numbersOf l r.m r.h) = if r.m.status = STATUS_WINDDOWN then contracts l r.m else 0 := by
    split
    · rfl
    · next s => exact c.allowed.resolve_left fun w => s (beq_iff_eq.mp w)
  have h1 := c.contracts
  rw [gone] at h1
  have h2 := c.units
  have h3 := c.openPositions
  have h4 := c.index
  unfold OthersKeepTheirs
  by_cases s : l.side = SIDE_LONG
  · simp only [numbersOf, mineOf, sideContracts, sideUnits, s, beq_self_eq_true, ↓reduceIte] at h1 h2 h3 h4 m ⊢
    rw [m]
    exact ⟨rfl, h3, h1, h2, h4, rfl, rfl, rfl⟩
  · simp only [numbersOf, mineOf, sideContracts, sideUnits, s, beq_iff_eq, ↓reduceIte] at h1 h2 h3 h4 m ⊢
    rw [m]
    exact ⟨rfl, h3, h1, h2, h4, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.ClearPosition
