import Percolator.Core.Proofs.TakeoverFine
import Percolator.Core.Proofs.TakeoverRecords

/-!
# What a takeover does to its market

It is a hand-over at the mark without a fee, between two positions that are settled. So the market keeps its contracts,
its factors, its money and its premium average; only the counts of positions change.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt)
open Percolator.Core.Proofs.TradeFill (closed)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf one_record positionOf)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeEffects (Sound counted)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-- **The market keeps its sides, its money, its premium average and its fees.** Only the counts of positions change,
    and a side with positions keeps them. -/
structure MarketKept (m m' : Book) : Prop where
  long : m'.long = m.long
  short : m'.short = m.short
  pool : m'.pool = m.pool
  premium : m'.premium = m.premium
  since : m'.premiumSlot = m.premiumSlot
  owed : m'.fundingOwed = m.fundingOwed
  stood : m'.premiumStood = m.premiumStood
  fees : m'.fees = m.fees
  holdsLong : m'.holdersLong = m.holdersLong ∨ m'.holdersLong ≠ 0
  holdsShort : m'.holdersShort = m.holdersShort ∨ m'.holdersShort ≠ 0
  some : ¬(m'.holdersLong = 0 ∧ m'.holdersShort = 0)

/-- What a hand-over does to the side on which it happens, and to the other one. `x`, `y` are the counts of holders
    that the loser and the taker were before, `x'`, `y'` after. -/
theorem side_kept {s : Impl.Settle.Side} {mine mine' other' : UInt64} {x y x' : Nat}
    (n : mine'.toNat + x + y = mine.toNat + x' + 1) (_one : x = 1) (_two : x + y ≤ mine.toNat) (_less : y ≤ 1) :
    mine' ≠ 0 ∧ closed s mine' other' = s := by
  have ne : mine' ≠ 0 := fun e => by
    rw [e, show (0 : UInt64).toNat = 0 from rfl] at n
    omega
  refine ⟨ne, ?_⟩
  unfold closed
  rw [ite_eq_right (fun h => ne h.1), ite_eq_right ne]

/-- The other side, which neither of the two is on. -/
theorem other_kept {s : Impl.Settle.Side} {mine mine' other' : UInt64} (n : mine'.toNat = mine.toNat)
    (ne : other' ≠ 0) (empty : mine = 0 → s.factor = Percolator.FACTOR_ONE) :
    mine' = mine ∧ closed s mine' other' = s := by
  have e : mine' = mine := UInt64.toNat_inj.mp n
  refine ⟨e, ?_⟩
  unfold closed
  rw [ite_eq_right (fun h => ne h.2), e]
  by_cases z : mine = 0
  · rw [ite_eq_left z, ← empty z]
  · rw [ite_eq_right z]

/-- A record's count on the side that its position is written on. -/
theorem holds_counted {l : Rec.Leg} (t : Tidy l) :
    counted (positionOf l).long = holds SIDE_LONG l ∧ counted (positionOf l).short = holds SIDE_SHORT l := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have flat : l.side ≠ SIDE_FLAT → l.qty ≠ 0 := fun ne e => ne (t.empty.mpr e)
  unfold TradeEffects.counted positionOf holds
  dsimp only
  rcases t.side with s | s | s
  · simp only [s, d.1, d.2.1, ite_false, ite_true, and_self]
  · have q : l.qty ≠ 0 := flat (s ▸ Ne.symm d.1)
    simp only [s, q, d.2.2.2, ite_false, ite_true, and_self]
  · have q : l.qty ≠ 0 := flat (s ▸ Ne.symm d.2.1)
    simp only [s, q, d.2.2.1, ite_false, ite_true, and_self]

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf marketAt positionAt

/-- **The takeover leaves its market's sides, money, premium average and fees.** -/
theorem market_kept {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64}
    {o : Output} {b : Between} (f : Filled h gains other o b) : MarketKept (bookOf h.m) o.m := by
  obtain ⟨s', took, added, hand, moved, -⟩ := f.facts.hand
  have ex : (inputOf h gains other).x = positionOf (positionAt h.before h.loser h.market) := read_is _ _ _
  have ey : (inputOf h gains other).y = positionOf (positionAt h.before h.taker h.market) := read_is _ _ _
  have em : (inputOf h gains other).m = bookOf h.m := rfl
  have tx : Tidy (positionAt h.before h.loser h.market) := tidy sane done.records.1 _
  have ty : Tidy (positionAt h.before h.taker h.market) := tidy sane done.records.2.1 _
  have same : s' = TakeoverPiece.sideAt (inputOf h gains other).m (inputOf h gains other).x := by
    have c := moved.contracts
    have e : s'.contracts = (TakeoverPiece.sideAt (inputOf h gains other).m (inputOf h gains other).x).contracts :=
      UInt64.toNat_inj.mp (by omega)
    have i := moved.index
    have g := moved.factor
    generalize TakeoverPiece.sideAt (inputOf h gains other).m (inputOf h gains other).x = s at e i g ⊢
    cases s
    cases s'
    simp only at e i g
    rw [e, i, g]
  have takes : added ≠ 0 := fun e => by
    have a := moved.added
    have q := UInt64.lt_iff_toNat_lt.mp f.facts.qty.2.2
    have million : Percolator.PARTS.toNat = 1000000 := rfl
    rw [e, million] at a
    rw [show (0 : UInt64).toNat = 0 from rfl] at a q
    omega
  have n := Proofs.TradeEffects.fill_counts f.run
  have sums := sane.1 [h.loser, h.taker] (by simpa using done.two) (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact done.records.1
    · rw [List.mem_singleton.mp hp]
      exact done.records.2.1) h.market done.records.2.2
  have two (k : UInt8) : heldIn h.before [h.loser, h.taker] h.market (holds k) =
      holds k (positionAt h.before h.loser h.market) + holds k (positionAt h.before h.taker h.market) ∨
      k = SIDE_FLAT := by
    refine (Classical.em (k = SIDE_FLAT)).symm.imp_left fun ne => ?_
    have one (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) :
        (((positions h.before p).filter (·.market = h.market)).map (holds k)).sum =
          holds k (positionAt h.before p h.market) := by
      change ((legsIn h.before p h.market).map (holds k)).sum = _
      unfold positionAt
      rcases one_record (k := h.market) sane is with e | ⟨l, e, -, -⟩
      · rw [e]
        have : holds k noPosition = 0 := by
          unfold holds
          rw [ite_eq_right (fun e => ne (e.symm.trans rfl))]
        exact this.symm
      · rw [e]
        simp
    unfold heldIn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [one _ done.records.1, one _ done.records.2.1]
  have long2 := (two SIDE_LONG).resolve_right (by decide)
  have short2 := (two SIDE_SHORT).resolve_right (by decide)
  have long := sums.1
  have short := sums.2.1
  rw [long2] at long
  rw [short2] at short
  change _ ≤ h.m.holdersLong.toNat at long
  change _ ≤ h.m.holdersShort.toNat at short
  have limits := sane.limits h.market done.records.2.2
  obtain ⟨-, -, -, -, -, -, -, emptyL, emptyS, -⟩ := limits
  change h.m.holdersLong = 0 → h.m.factorLong.toNat = Audit.FACTOR_ONE at emptyL
  change h.m.holdersShort = 0 → h.m.factorShort.toNat = Audit.FACTOR_ONE at emptyS
  rw [← (holds_counted tx).1, ← (holds_counted ty).1] at long
  rw [← (holds_counted tx).2, ← (holds_counted ty).2] at short
  -- both positions as the calculation has them
  have start_x : (h.start b.fee h.loser).long = (inputOf h gains other).x.long ∧
      (h.start b.fee h.loser).short = (inputOf h gains other).x.short := by
    obtain ⟨lock, e⟩ := start_eq h b.fee (.inl rfl) done.two
    rw [e]
    exact ⟨rfl, rfl⟩
  have start_y : (h.start b.fee h.taker).long = (inputOf h gains other).y.long ∧
      (h.start b.fee h.taker).short = (inputOf h gains other).y.short := by
    obtain ⟨lock, e⟩ := start_eq h b.fee (.inr rfl) done.two
    rw [e]
    exact ⟨rfl, rfl⟩
  have counts : o.m.holdersLong.toNat + counted (inputOf h gains other).x.long +
        counted (inputOf h gains other).y.long =
        h.m.holdersLong.toNat + counted b.x.long + counted b.y.long ∧
      o.m.holdersShort.toNat + counted (inputOf h gains other).x.short +
        counted (inputOf h gains other).y.short =
        h.m.holdersShort.toNat + counted b.x.short + counted b.y.short := by
    have l := n.2.1
    have s := n.2.2
    change _ = h.m.holdersLong.toNat + _ + _ at l
    change _ = h.m.holdersShort.toNat + _ + _ at s
    have who : (h.buyer = h.loser ∧ h.seller = h.taker ∧ h.pos.long = 0) ∨
        (h.buyer = h.taker ∧ h.seller = h.loser ∧ h.pos.long ≠ 0) := by
      unfold Hit.buyer Hit.seller
      by_cases c : h.pos.long = 0
      · exact .inl ⟨ite_eq_left c, ite_eq_left c, c⟩
      · exact .inr ⟨ite_eq_right c, ite_eq_right c, c⟩
    rcases who with ⟨u, v, c⟩ | ⟨u, v, c⟩
    · rw [u, v, ite_eq_left c, ite_eq_left c, start_x.1, start_y.1] at l
      rw [u, v, ite_eq_left c, ite_eq_left c, start_x.2, start_y.2] at s
      exact ⟨l, s⟩
    · rw [u, v, ite_eq_right c, ite_eq_right c, start_x.1, start_y.1] at l
      rw [u, v, ite_eq_right c, ite_eq_right c, start_x.2, start_y.2] at s
      exact ⟨by omega, by omega⟩
  rw [ex, ey] at counts
  have sides := hand.sides
  have facts := f.facts.one
  have both := f.steps.sameSide
  rw [same, em, ex] at sides
  rw [ex] at facts
  rw [ex, ey] at both
  have z : counted 0 = 0 := rfl
  have le1 (q : UInt64) : TradeEffects.counted q ≤ 1 := by unfold TradeEffects.counted; split <;> omega
  have c1 (q : UInt64) (ne : q ≠ 0) : counted q = 1 := ite_eq_right ne
  have c2 : counted added = 1 := c1 _ takes
  have money := hand.pool
  by_cases c : (positionOf (positionAt h.before h.loser h.market)).long = 0
  · have sh : (positionOf (positionAt h.before h.loser h.market)).short ≠ 0 := fun e => facts (by rw [c, e])
    have flat : (positionOf (positionAt h.before h.taker h.market)).long = 0 := both.2.resolve_left sh
    rw [ite_eq_right (show ¬ _ ≠ (0 : UInt64) from fun ne => ne (by exact c))] at sides
    obtain ⟨es, el, x1, x2, y1, y2⟩ := sides
    rw [c, flat, x2, y2, z] at counts
    rw [c1 _ sh, x1, y1, c2] at counts
    rw [c1 _ sh] at short
    have at_ : TakeoverPiece.sideAt (bookOf h.m) (positionOf (positionAt h.before h.loser h.market)) =
        (bookOf h.m).short := by
      unfold TakeoverPiece.sideAt
      rw [ite_eq_right (fun ne => ne c)]
    have mine := side_kept (s := (bookOf h.m).short) (other' := o.m.holdersLong) (x := 1)
      (y := counted (positionOf (positionAt h.before h.taker h.market)).short) (x' := counted took)
      (mine := h.m.holdersShort) (mine' := o.m.holdersShort) (by have := counts.2; omega) rfl short (le1 _)
    have rest := other_kept (s := (bookOf h.m).long) (mine := h.m.holdersLong) (mine' := o.m.holdersLong)
      (other' := o.m.holdersShort) (by have := counts.1; omega) mine.1
      (fun e => UInt64.toNat_inj.mp (emptyL e))
    rw [at_] at es
    rw [mine.2] at es
    refine ⟨el.trans rest.2, es, money.1, money.2.2.1, money.2.2.2.1, money.2.2.2.2.1, money.2.2.2.2.2, money.2.1, .inl rest.1,
      .inr mine.1, fun e => mine.1 e.2⟩
  · have flat : (positionOf (positionAt h.before h.taker h.market)).short = 0 := both.1.resolve_left c
    have sh : (positionOf (positionAt h.before h.loser h.market)).short = 0 :=
      Classical.byContradiction fun ne => by
        have d : SIDE_SHORT ≠ SIDE_LONG := by decide
        unfold positionOf at c ne
        dsimp only at c ne
        by_cases e : (positionAt h.before h.loser h.market).side = SIDE_LONG
        · exact ne (ite_eq_right (fun f => d (f.symm.trans e)))
        · exact c (ite_eq_right e)
    rw [ite_eq_left (show _ ≠ (0 : UInt64) from by exact c)] at sides
    obtain ⟨el, es, x1, x2, y1, y2⟩ := sides
    rw [sh, flat, x2, y2, z] at counts
    rw [c1 _ c, x1, y1, c2] at counts
    rw [c1 _ c] at long
    have at_ : TakeoverPiece.sideAt (bookOf h.m) (positionOf (positionAt h.before h.loser h.market)) =
        (bookOf h.m).long := by
      unfold TakeoverPiece.sideAt
      rw [ite_eq_left c]
    have mine := side_kept (s := (bookOf h.m).long) (other' := o.m.holdersShort) (x := 1)
      (y := counted (positionOf (positionAt h.before h.taker h.market)).long) (x' := counted took)
      (mine := h.m.holdersLong) (mine' := o.m.holdersLong) (by have := counts.1; omega) rfl long (le1 _)
    have rest := other_kept (s := (bookOf h.m).short) (mine := h.m.holdersShort) (mine' := o.m.holdersShort)
      (other' := o.m.holdersLong) (by have := counts.2; omega) mine.1
      (fun e => UInt64.toNat_inj.mp (emptyS e))
    rw [at_] at el
    rw [mine.2] at el
    refine ⟨el, es.trans rest.2, money.1, money.2.2.1, money.2.2.2.1, money.2.2.2.2.1, money.2.2.2.2.2, money.2.1, .inr mine.1,
      .inl rest.1, fun e => mine.1 e.1⟩

/-- So the market keeps everything but its counts of positions. -/
theorem marketWith_kept {r : Rec.Market} {b : Book} (kept : MarketKept (bookOf r) b) :
    marketWith r b =
      { r with
        holdersLong := b.holdersLong
        holdersShort := b.holdersShort
        activeLegs := b.openLegs } := by
  unfold marketWith
  rw [kept.long, kept.short, kept.pool, kept.premium, kept.since, kept.owed, kept.stood, kept.fees]
  rfl

/-- The market's record afterwards: only its counts of positions are new. -/
theorem market_counts {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    ∃ long short legs : UInt64, marketAt h.after h.market =
      { h.m with holdersLong := long, holdersShort := short, activeLegs := legs } := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  refine ⟨o.m.holdersLong, o.m.holdersShort, o.m.openLegs, ?_⟩
  rw [f.market.2]
  exact marketWith_kept (market_kept done sane f)

end Percolator.Core.Proofs.TakeoverDone
