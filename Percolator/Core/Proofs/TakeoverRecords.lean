import Percolator.Core.Proofs.TakeoverOpened

/-! # The words of a takeover are the numbers of the calculation -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt Hit.number)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored one_record contracts_eq)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

theorem read_is (c : Chain) (p k : Pubkey) : read c p k = positionOf (positionAt c p k) := by
  unfold TradeDone.read positionAt
  cases legsIn c p k <;> rfl

/-- What `Sane` says of the position of `p` in market `k`, whether there is one or not. -/
structure Tidy (l : Rec.Leg) : Prop where
  side : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT
  empty : l.side = SIDE_FLAT ↔ l.qty = 0
  written : Settle.Written l.qty l.factor

theorem tidy {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) (k : Pubkey) :
    Tidy (positionAt c p k) := by
  unfold positionAt
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · rw [e]
    exact ⟨.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩, .inl rfl⟩
  · rw [e]
    have rules := (sane.2.1 p is).2.2.2 l mem
    refine ⟨rules.2.2.2.1, rules.2.2.2.2.1, ?_⟩
    by_cases flat : l.side = SIDE_FLAT
    · exact .inl (rules.2.2.2.2.1.mp flat)
    · exact .inr (rules.2.2.2.2.2.1 flat).1

theorem units_of {l : Rec.Leg} (t : Tidy l) : (positionOf l).long + (positionOf l).short = l.qty := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold positionOf
  rcases t.side with s | s | s
  · simp only [s, d.1, d.2.1, ite_false, t.empty.mp s]
    rfl
  · simp only [s, d.2.2.2, ite_true, ite_false, UInt64.add_zero]
  · simp only [s, d.2.2.1, ite_true, ite_false, UInt64.zero_add]

/-- The side of a position, as the calculation picks it. -/
theorem side_of {l : Rec.Leg} (t : Tidy l) (some : l.side ≠ SIDE_FLAT) (m : Rec.Market) :
    (sideAt (bookOf m) (positionOf l)).contracts = sideContracts l m ∧
      (sideAt (bookOf m) (positionOf l)).factor = sideFactor l m := by
  have d : SIDE_SHORT ≠ SIDE_LONG := by decide
  have held : l.qty ≠ 0 := fun e => some (t.empty.mpr e)
  unfold sideAt positionOf bookOf sideContracts sideFactor
  rcases t.side with s | s | s
  · exact absurd s some
  · simp [s, held]
  · simp [s, d]

theorem number_ok {n : Scalar UInt64} {v : UInt64} (h : n.eval = .ok v) : Hit.number n = v.toNat := by
  unfold Hit.number
  rw [h]

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- The amounts in words are the ones of the calculation. -/
structure Amounts (h : Hit) (b : Between) : Prop where
  held : h.held = b.held.toNat
  smallest : h.smallest = b.smallest.toNat
  needed : h.needed = b.need.toNat
  qty : h.qty = b.qty.toNat
  size : contractsUp h.x h.m = b.size.toNat

/-- What the calculation finds as needed, for a shortfall `short` of a position with `held` contracts. -/
theorem needed_words {h : Hit} {held short smallest need : UInt64}
    (h2 : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps h.side).eval = .ok smallest)
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps h.side held short smallest).eval = .ok need) :
    need.toNat = (let n := max h.smallest (Hit.number (Impl.Takeover.enoughFor h.terms h.m.liqFeeBps h.side short))
      if held.toNat - n ≤ h.smallest then held.toNat else n) := by
  have smallest_ : h.smallest = smallest.toNat := number_ok h2
  simp only [Impl.Takeover.needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
  obtain ⟨enough, h1, h3⟩ := h3
  have enough_ : Hit.number (Impl.Takeover.enoughFor h.terms h.m.liqFeeBps h.side short) = enough.toNat := number_ok h1
  have g := Settle.greatest_toNat smallest enough
  have x := Settle.excess_toNat held (Impl.Settle.greatest smallest enough)
  dsimp only
  rw [smallest_, enough_, ← h3]
  by_cases c : Impl.Settle.excess held (Impl.Settle.greatest smallest enough) ≤ smallest
  · rw [ite_eq_left c, ite_eq_left (by rw [UInt64.le_iff_toNat_le] at c; omega)]
  · rw [ite_eq_right c, ite_eq_right (by rw [UInt64.le_iff_toNat_le] at c; omega), g]

/-- The words of `Hit` are the numbers that the calculation finds. -/
theorem words_of {h : Hit} {held smallest need : UInt64}
    (written : Settle.Written h.x.qty h.x.factor)
    (h1 : (Impl.Settle.contractsDown h.side.factor h.x.qty h.x.factor).eval = .ok held)
    (h2 : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps h.side).eval = .ok smallest)
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps h.side held (h.x.cachedMm - h.x.lockedMm) smallest).eval =
      .ok need) : h.held = held.toNat ∧ h.smallest = smallest.toNat ∧ h.needed = need.toNat := by
  have held_ : h.held = held.toNat := (Settle.contractsDown_ok written h1).symm
  have smallest_ : h.smallest = smallest.toNat := number_ok h2
  refine ⟨held_, smallest_, ?_⟩
  have n := needed_words h2 h3
  unfold Hit.needed Hit.enough
  rw [held_]
  exact n.symm

theorem contracts_le_up (l : Rec.Leg) (m : Rec.Market) : contracts l m ≤ contractsUp l m :=
  Takeover.floor_le_ceil _ _

/-- The size that the fee's share divides by is the page's `contractsUp`. -/
theorem size_words {h : Hit} {size : UInt64} (written : Settle.Written h.x.qty h.x.factor)
    (hz : (Impl.Settle.contractsOf h.side h.x.qty h.x.factor).eval = .ok size) : contractsUp h.x h.m = size.toNat := by
  rw [Settle.contractsOf_ok written hz]
  rfl

/-- The margin of what a piece leaves, as the page writes it. -/
theorem rest_margin (h : Hit) (bps : UInt64) :
    Settle.marginNat (termsOf h.m).toTerms h.side h.rest.qty h.side.factor bps = marginNeeded h.rest h.m bps := by
  have f : sideFactor h.rest h.m = sideFactor h.x h.m := rfl
  unfold Settle.marginNat marginNeeded Settle.contractsNat contractsUp
  rw [f]
  by_cases none_ : h.rest.qty = 0
  · rw [ite_eq_left none_, ite_eq_left none_]
  rw [ite_eq_right none_, ite_eq_right none_, Nat.max_comm]
  rfl

/-- What the calculation finds as needed after the piece is what the page says. -/
theorem after_words {h : Hit} {held smallest qty fee mm still : UInt64}
    (h2 : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps h.side).eval = .ok smallest)
    (heldIs : h.held = held.toNat) (qtyIs : h.qty = qty.toNat) (le : qty ≤ held) (feeIs : h.fee = fee.toNat)
    (fits : fee ≤ h.x.lockedMm) (mmIs : mm.toNat = marginNeeded h.rest h.m h.m.mmBps)
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps h.side (held - qty)
      (Impl.Settle.excess mm (h.x.lockedMm - fee)) smallest).eval = .ok still) : h.neededAfter = still.toNat := by
  have n := needed_words h2 h3
  have short : (marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee)).toUInt64 =
      Impl.Settle.excess mm (h.x.lockedMm - fee) := by
    rw [← mmIs, feeIs, ← Settle.sub_toNat (UInt64.le_iff_toNat_le.mp fits), ← Settle.excess_toNat]
    exact UInt64.ofNat_toNat
  unfold Hit.neededAfter
  dsimp only
  rw [short, heldIs, qtyIs, ← Settle.sub_toNat (UInt64.le_iff_toNat_le.mp le)]
  exact n.symm

/-- The side of the calculation is the side in words. -/
theorem input_side {h : Hit} (gains other : UInt64) (t : Tidy h.x) (some : h.x.side ≠ SIDE_FLAT) :
    (inputOf h gains other).side = h.side := by
  have e : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  obtain ⟨sc, sf⟩ := side_of t some h.m
  unfold Input.side inputOf Hit.side
  dsimp only
  rw [e, sc, sf]

theorem amounts {h : Hit} {gains other : UInt64} {o : Output} {b : Between} (op : Opened h gains other o b)
    (t : Tidy h.x) (some : h.x.side ≠ SIDE_FLAT) : Amounts h b := by
  have e : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have s := op.steps
  have side := input_side gains other t some
  have held := s.held.1
  have need := s.need
  have smallest := s.smallest
  have size := s.size
  rw [side] at held need smallest size
  unfold inputOf at held need size
  dsimp only at held need size
  rw [e] at held need size
  rw [units_of t, show (positionOf h.x).factor = h.x.factor from rfl] at held size
  obtain ⟨a, b_, c⟩ := words_of t.written held smallest need
  refine ⟨a, b_, c, ?_, size_words t.written size⟩
  unfold Hit.qty
  rw [c]
  exact op.facts.qty.1.symm

/-- A record afterwards, from what is stored, also if nothing is left of it. -/
structure Now (l : Rec.Leg) (y : Position) : Prop where
  tidy : Tidy l
  side : l.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT
  numbers : l.qty = y.long + y.short ∧ l.posPnl = y.unpaid ∧ l.cachedMm = y.mm ∧ l.cachedIm = y.im ∧
    l.lockedMm = y.lock
  kept : y.long + y.short ≠ 0 → l.factor = y.factor ∧ l.entryK = y.entryK

theorem now {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (one : y.long = 0 ∨ y.short = 0) (written : Settle.Written (y.long + y.short) y.factor) (none_ : y.long + y.short = 0 → y.mm = 0 ∧ y.im = 0 ∧ y.lock = 0) :
    Now (positionAt c p k) y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold Stored at stored
  unfold positionAt
  split at stored
  · rename_i gone
    obtain ⟨g1, g2, g3⟩ := gone
    have z : y.long + y.short = 0 := by rw [g1, g2]; rfl
    obtain ⟨m0, i0, l0⟩ := none_ z
    rw [stored]
    refine ⟨⟨.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩, .inl rfl⟩, ?_, ?_, fun some => absurd z some⟩
    · simp only [g1, g2, ne_eq, not_true_eq_false, ite_false]
      rfl
    · rw [z, g3, m0, i0, l0]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨l, e, holds⟩ := stored
    rw [e]
    dsimp only [List.headD_cons]
    have side := holds.side
    obtain ⟨raw, factor, entry, pnl, cmm, cim, lock⟩ := holds.numbers
    have w : Settle.Written l.qty l.factor := by rw [raw, factor]; exact written
    refine ⟨?_, side, ⟨raw, pnl, cmm, cim, lock⟩, fun _ => ⟨factor, entry⟩⟩
    by_cases a : y.long = 0
    · by_cases b : y.short = 0
      · simp only [a, b, ne_eq, not_true_eq_false, ite_false] at side raw
        exact ⟨.inl side, ⟨fun _ => raw, fun _ => side⟩, w⟩
      · simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, UInt64.zero_add] at side raw
        exact ⟨.inr (.inr side), ⟨fun h => absurd (h.symm.trans side) d.2.1, fun h => absurd (raw.symm.trans h) b⟩, w⟩
    · have b := one.resolve_left a
      simp only [a, b, ne_eq, not_false_eq_true, ite_true, UInt64.add_zero] at side raw
      exact ⟨.inr (.inl side), ⟨fun h => absurd (h.symm.trans side) d.1, fun h => absurd (raw.symm.trans h) a⟩, w⟩

end Percolator.Core.Proofs.TakeoverDone
