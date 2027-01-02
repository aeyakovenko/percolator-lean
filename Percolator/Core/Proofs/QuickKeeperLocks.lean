import Percolator.Core.Proofs.LateKeeper
import Percolator.Core.Proofs.FactorTop
import Percolator.Core.Proofs.TradePage

/-! # What one instruction leaves of the locks of a market (percolator-lean#450)

At most two portfolios change in one instruction. A position that changed in an uncut market is settled, and it has a
full lock, or it is a part of what was there. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.QuickKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)
open Percolator.Core.Proofs.LateKeeper (factorOf sideFactor_eq Step g3_call g3_portfolios g3_committed g3_back
  g4_same settles_by_rest
  settles_by_others g6_other_price)

/-- A settled position in an uncut market with a full lock, or with no more units than there were on its side. -/
structure Kept (a b : Chain) (k p : Pubkey) (l' : Rec.Leg) : Prop where
  settled : l'.entryK = index (marketAt b k) l'.side
  margin : l'.cachedMm.toNat = mm l' (marketAt b k)
  uncut : Uncut (marketAt b k)
  lock : l'.cachedMm ≤ l'.lockedMm ∨ ∃ l ∈ held a p k, l'.side = l.side ∧ l'.qty.toNat ≤ l.qty.toNat

/-- No position was written at a factor above one. -/
def Tops (c : Chain) (pid : Pubkey) : Prop := FactorTop.Top c pid

theorem Tops.held {c : Chain} {pid dex p : Pubkey} (tops : Tops c pid) (is : PortfolioOf c pid dex p) (k : Pubkey) :
    ∀ l ∈ held c p k, l.factor.toNat ≤ Audit.FACTOR_ONE := fun l mem => by
  obtain ⟨inside, sided_⟩ := List.mem_filter.mp mem
  obtain ⟨inside, side⟩ := List.mem_filter.mp inside
  exact tops dex p is l inside (of_decide_eq_true side)

/-- Every position of the market is as it was, except for those of at most two portfolios, and those are `Kept`. -/
def Few (a b : Chain) (pid dex k : Pubkey) : Prop :=
  ∃ two : List Pubkey, two.length = 2 ∧ ∀ p, PortfolioOf b pid dex p → held b p k = [] ∨ PortfolioOf a pid dex p ∧
    ((∀ l ∈ held b p k, l ∈ held a p k) ∨ p ∈ two ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ Kept a b k p l)

theorem held_same {a b : Chain} {k p : Pubkey} (same : positions b p = positions a p) : held b p k = held a p k := by
  unfold held sided
  rw [same]

theorem portfolio_same {a b : Chain} {pid dex p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p)
    (is : PortfolioOf b pid dex p) : PortfolioOf a pid dex p := by
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [same] at is

theorem account_same {a b : Chain} {k p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    held b p k = held a p k := held_same (by unfold positions; rw [same])

theorem mem_held {c : Chain} {p k : Pubkey} {l : Rec.Leg} :
    l ∈ held c p k ↔ l ∈ positions c p ∧ l.side ≠ SIDE_FLAT ∧ l.market = k := by
  unfold held sided
  rw [List.mem_filter, List.mem_filter]
  simp only [decide_eq_true_eq, and_assoc, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]

/-! ### Trades -/

/-- On a side that no bankruptcy has cut, a position that the market holds was written at factor one. -/
theorem written_at_one {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (uncut : Uncut (marketAt c k)) {l : Rec.Leg} (mem : l ∈ held c p k) (top : l.factor.toNat ≤ Audit.FACTOR_ONE) :
    sideFactor l (marketAt c k) = l.factor ∧ 0 < l.factor.toNat := by
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  have shape := (sane.2.1 p is).2.2.2 l inside
  have written := shape.2.2.2.2.2.1 side
  rw [at_] at written
  have one : (sideFactor l (marketAt c k)).toNat = Audit.FACTOR_ONE := by
    unfold sideFactor
    split
    · exact uncut.1
    · exact uncut.2
  have le := UInt64.le_iff_toNat_le.mp written.2
  exact ⟨UInt64.toNat_inj.mp (by omega), UInt64.lt_iff_toNat_lt.mp written.1⟩

open Percolator.Core.Audit.TradeText in
/-- A record of an uncut side stands for its whole contracts. -/
theorem position_uncut {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (uncut : Uncut (marketAt c k)) {l : Rec.Leg} (mem : l ∈ held c p k) (top : l.factor.toNat ≤ Audit.FACTOR_ONE) :
    l.side = SIDE_LONG ∧ position c p k = (l.qty.toNat / 1000000 : Nat) ∨
      l.side = SIDE_SHORT ∧ position c p k = -((l.qty.toNat / 1000000 : Nat) : Int) := by
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  have shape := (sane.2.1 p is).2.2.2 l inside
  have one : legsIn c p k = [l] := by
    rcases TradeDone.one_record (k := k) sane is with none_ | ⟨q, one_, q_mem, q_market⟩
    · have : l ∈ legsIn c p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
      rw [none_] at this
      exact absurd this List.not_mem_nil
    · rw [one_, Lock.one_per_market sane is inside q_mem (q_market.trans at_.symm)]
  have worth : contracts l (marketAt c k) = l.qty.toNat / 1000000 := by
    obtain ⟨same, pos⟩ := written_at_one sane is uncut mem top
    have parts : Audit.PARTS = 1000000 := by decide
    unfold contracts
    rw [same, parts, Nat.mul_comm l.factor.toNat, Nat.mul_div_mul_right _ _ pos]
  have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
  unfold position
  rw [one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, worth]
  rcases shape.2.2.2.1 with flat | long | short
  · exact absurd flat side
  · exact .inl ⟨long, ite_eq_left long⟩
  · refine .inr ⟨short, ?_⟩
    rw [ite_eq_right (by rw [short]; exact ne), ite_eq_left short]

open Percolator.Core.Impl.TradeFill Percolator.Core.Impl.Settle in
/-- Somebody whose position a fill leaves at no contract has nothing written there: who takes off all his whole
contracts drops the rest. -/
theorem flat_of_none {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally} (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)))
    (sound : Proofs.TradeEffects.Sound m a b) (pos : 0 < o.qty.toNat) :
    (Proofs.TradeEffects.position m' a' = 0 → a'.long = 0 ∧ a'.short = 0) ∧
      (Proofs.TradeEffects.position m' b' = 0 → b'.long = 0 ∧ b'.short = 0) := by
  obtain ⟨heldShort, heldLong, hs, hl, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, -, -, -, -,
    ⟨as, ass, bs, bss⟩, -, -⟩, shortIs, longIs⟩ := Proofs.TradeEffects.sides_moved h sound
  obtain ⟨-, -, -, -, -, -, movedA, movedB⟩ := Proofs.TradeEffects.moves h sound
  obtain ⟨g1, g2, g3, g4, -⟩ := Proofs.TradeEffects.held_after h sound hs hl
  have bt := Proofs.TradeEffects.split_parts o.qty heldShort heldLong true
  have bf := Proofs.TradeEffects.split_parts o.qty heldShort heldLong false
  dsimp only at bt bf g1 g2 g3 g4
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
  have noParts (f g : UInt64) : Proofs.TradeSides.partsNat f 0 g = 0 := by simp [Proofs.TradeSides.partsNat]
  have z (s : Impl.Settle.Side) (f : UInt64) : Proofs.TradeEffects.heldOf s 0 f = 0 :=
    Proofs.TradeEffects.heldOf_zero s f
  constructor
  · intro none
    unfold Proofs.TradeEffects.position at none movedA
    rw [g1, g2] at none
    rcases sound.oneSide.1 with l | sh
    · rw [l, z] at none movedA g1
      have all : ((Impl.TradeMoney.split o.qty heldShort heldLong).charged true).toNat = 0 ∧
          ((Impl.TradeMoney.split o.qty heldShort heldLong).takenOff true).toNat = heldShort.toNat := by
        rcases Nat.eq_zero_or_pos ((Impl.TradeMoney.split o.qty heldShort heldLong).charged true).toNat with c | c
        · omega
        · have := bt.2.2 c
          omega
      have x : a'.short = 0 := ass ▸ movedS.all (UInt64.toNat_inj.mp all.2)
      have y : a'.long = 0 := by
        rw [as]
        refine zero _ ?_
        simp [movedL.added, l, noParts, all.1]
      exact ⟨y, x⟩
    · rw [sh, z] at shortIs
      rw [sh, z] at none movedA
      omega
  · intro none
    unfold Proofs.TradeEffects.position at none movedB
    rw [g3, g4] at none
    rcases sound.oneSide.2 with l | sh
    · rw [l, z] at longIs
      rw [l, z] at none movedB
      omega
    · rw [sh, z] at none movedB
      have all : ((Impl.TradeMoney.split o.qty heldShort heldLong).charged false).toNat = 0 ∧
          ((Impl.TradeMoney.split o.qty heldShort heldLong).takenOff false).toNat = heldLong.toNat := by
        rcases Nat.eq_zero_or_pos ((Impl.TradeMoney.split o.qty heldShort heldLong).charged false).toNat with c | c
        · omega
        · have := bf.2.2 c
          omega
      have x : b'.long = 0 := bs ▸ movedL.all (UInt64.toNat_inj.mp all.2)
      have y : b'.short = 0 := by
        rw [bss]
        refine zero _ ?_
        simp [movedS.added, sh, noParts, all.1]
      exact ⟨x, y⟩

open Percolator.Core.Impl.TradeFill Percolator.Core.Impl.Settle in
/-- A traded market: a record that is left holds a contract or more, and the order was for something. -/
theorem traded_holds {d : Audit.TradeText.Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Audit.TradeText.Fill} (mem : f ∈ d.fills) {p : Pubkey}
    (one : p ∈ [d.a, d.b])
    {l : Rec.Leg} (inside : l ∈ held d.after p f.market) :
    0 < f.qty ∧ Audit.TradeText.position d.after p f.market ≠ 0 := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := TradeDone.filled done mem
  have so := TradeDone.sound done sane mem
  have after := Proofs.TradeEffects.one_side_after fd.run so
  obtain ⟨record, side, -⟩ := mem_held.mp inside
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (done.header f mem).sizes.1
  have positive : 0 < f.qty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, q, -⟩ := (Proofs.TradeFill.fill_ok fd.run).parts
    have := UInt64.lt_iff_toNat_lt.mp q
    rwa [qty] at this
  have none_ := flat_of_none fd.run so (by rwa [qty])
  have some (y : Position) (lock : UInt64)
      (stored : TradeDone.Stored d.after p f.market (f.m d.before).marketId { y with lock }) :
      ¬ (y.long = 0 ∧ y.short = 0) := by
    have leg : l ∈ Audit.TradeText.legsIn d.after p f.market :=
      List.mem_filter.mpr ⟨record, decide_eq_true (mem_held.mp inside).2.2⟩
    unfold TradeDone.Stored at stored
    split at stored
    · rw [stored] at leg
      exact absurd leg List.not_mem_nil
    obtain ⟨q, legs, holds_⟩ := stored
    rw [legs, List.mem_singleton] at leg
    intro both
    refine side ?_
    rw [leg, holds_.side]
    simp only [both.1, both.2, ne_eq, not_true_eq_false, ite_false]
  refine ⟨positive, fun zero => ?_⟩
  have who : p = f.buyer ∨ p = f.seller := by
    have either : p = d.a ∨ p = d.b := by simpa using one
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact either
    · exact either.symm
  rcases who with rfl | rfl
  · have eq := TradeDone.position_after (y := { a' with lock := lockB }) fd.buyer fd.market after.1
    rw [zero] at eq
    exact some a' lockB fd.buyer (none_.1 eq.symm)
  · have eq := TradeDone.position_after (y := { b' with lock := lockS }) fd.seller fd.market after.2
    rw [zero] at eq
    exact some b' lockS fd.seller (none_.2 eq.symm)

open Percolator.Core.Audit.TradeText in
/-- Who comes out with more than before on that side, or on the other side, has added something. -/
theorem grown_adds (f : Fill) (c : Chain) (p : Pubkey) (now : Int) (two : f.buyer ≠ f.seller)
    (who : p = f.buyer ∧ now = position c p f.market + f.qty ∨ p = f.seller ∧ now = position c p f.market - f.qty)
    (more : 0 < now ∧ position c p f.market < now ∨ now < 0 ∧ now < position c p f.market) : 0 < f.adds c p := by
  have calc_ (B S q : Nat) (first : Bool) (h : if first then B < q else S < q) :
      0 < (q - min q (min B S) - min (q - min q (min B S)) (max B S - min q (min B S))) +
        if first = decide (min q (min B S) < S) then min (q - min q (min B S)) (max B S - min q (min B S)) else 0 := by
    have small : min q (min B S) = min B S ∧ min q (min B S) < q := by
      cases first <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> omega
    obtain ⟨least, less⟩ := small
    rw [least] at less ⊢
    cases first <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
    · split
      · omega
      · rename_i c
        have : min B S < S := by simpa using c
        omega
    · split
      · omega
      · rename_i c
        have : ¬ min B S < S := by simpa using c
        omega
  unfold Fill.adds Fill.bothOpen Fill.handedOver Fill.bothClose
  rcases who with ⟨rfl, now_⟩ | ⟨rfl, now_⟩
  · have := calc_ (-position c f.buyer f.market).toNat (position c f.seller f.market).toNat f.qty true (by
      simp only [ite_true]
      omega)
    simpa using this
  · have ne : ¬ f.seller = f.buyer := fun e => two e.symm
    have := calc_ (-position c f.buyer f.market).toNat (position c f.seller f.market).toNat f.qty false (by
      simp only [Bool.false_eq_true, ite_false]
      omega)
    simpa [ne] using this

open Percolator.Core.Audit.TradeText in
theorem trade_kept {d : Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) (saneAfter : Sane d.after d.pid d.dex) (k p : Pubkey) (one : p = d.a ∨ p = d.b)
    (uncut : Uncut (marketAt d.before k)) (tops : ∀ l ∈ held d.before p k, l.factor.toNat ≤ Audit.FACTOR_ONE)
    (topsAfter : ∀ l ∈ held d.after p k, l.factor.toNat ≤ Audit.FACTOR_ONE) :
    ∀ l ∈ held d.after p k, l ∈ held d.before p k ∨ Kept d.before d.after k p l := by
  intro l mem
  obtain ⟨was, is, others⟩ := TradeDone.trader done one
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  by_cases traded : k ∈ d.fills.map (·.market)
  rotate_left
  · left
    have : l ∈ legsIn d.after p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
    rw [others k traded] at this
    exact mem_held.mpr ⟨(List.mem_filter.mp this).1, side, at_⟩
  right
  obtain ⟨f, fmem, rfl⟩ := List.mem_map.mp traded
  have mine : p ∈ [d.a, d.b] := by simpa using one
  have settled := TradeDone.settled_after done sane p mine l inside side
  rw [at_] at settled
  have uncut' : Uncut (marketAt d.after f.market) := TradeDone.stays_uncut done sane f fmem uncut
  refine ⟨settled.1, settled.2.1, uncut', ?_⟩
  obtain ⟨mb, ms, -⟩ := (TradeDone.contracts_moved done sane fmem).moved
  have traded_ := traded_holds done sane fmem mine mem
  have two : f.buyer ≠ f.seller := by
    have ab := done.two
    rcases (done.markets f fmem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ab
    · exact ab.symm
  have who : p = f.buyer ∧ position d.after p f.market = position d.before p f.market + f.qty ∨
      p = f.seller ∧ position d.after p f.market = position d.before p f.market - f.qty := by
    rcases (done.markets f fmem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases one with rfl | rfl
    · exact .inl ⟨h1.symm, h1 ▸ mb⟩
    · exact .inr ⟨h2.symm, h2 ▸ ms⟩
    · exact .inr ⟨h2.symm, h2 ▸ ms⟩
    · exact .inl ⟨h1.symm, h1 ▸ mb⟩
  have now := position_uncut saneAfter is uncut' mem (topsAfter l mem)
  by_cases more : 0 < position d.after p f.market ∧ position d.before p f.market < position d.after p f.market ∨
      position d.after p f.market < 0 ∧ position d.after p f.market < position d.before p f.market
  · left
    have adds := grown_adds f d.before p _ two who more
    exact ((TradeDone.moreNeedsAll done sane p mine).1 (.inl ⟨f, fmem, .inl adds⟩)).2.2 l inside
  right
  -- there was a position on the same side, with more contracts
  obtain ⟨positive, nonzero⟩ := traded_
  have some : position d.before p f.market ≠ 0 := by omega
  obtain ⟨q, legs, q_mem, q_at⟩ : ∃ q, legsIn d.before p f.market = [q] ∧ q ∈ positions d.before p ∧
      q.market = f.market := by
    rcases TradeDone.one_record (k := f.market) sane was with none_ | h
    · refine absurd ?_ some
      unfold position
      rw [none_]
      rfl
    · exact h
  have q_side : q.side ≠ SIDE_FLAT := fun flat => some (by
    unfold position
    rw [legs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, flat]
    rfl)
  have q_held : q ∈ held d.before p f.market := mem_held.mpr ⟨q_mem, q_side, q_at⟩
  have old := position_uncut sane was uncut q_held (tops q q_held)
  refine ⟨q, q_held, ?_⟩
  rcases now with ⟨s, n⟩ | ⟨s, n⟩ <;> rcases old with ⟨s', n'⟩ | ⟨s', n'⟩ <;>
    first
    | exact ⟨s.trans s'.symm, by omega⟩
    | omega

theorem few_trade {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Trades d) (sane : ∀ x, Sane d.c d.pid x) (after : ∀ x, Sane d.committed d.pid x)
    (dex k : Pubkey) (uncut : Uncut (marketAt d.c k)) (tops : Tops d.c d.pid) (topsAfter : Tops d.committed d.pid) :
    Few d.c d.committed d.pid dex k := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨t, matcher, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  refine ⟨[t.a, t.b], rfl, fun p isP => .inr ?_⟩
  by_cases here : dex = t.dex
  rotate_left
  · have same := others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))
    rw [still.1] at same
    exact ⟨portfolio_same same isP, .inl fun l mem => by rwa [account_same same] at mem⟩
  subst here
  have was : PortfolioOf d.c d.pid t.dex p := (TradeDone.kinds_after done p).2.1.mp isP
  refine ⟨was, ?_⟩
  by_cases one : p = t.a ∨ p = t.b
  · have wasAfter : PortfolioOf d.committed d.pid t.dex p := isP
    exact .inr ⟨by simpa using one, trade_kept done (sane _) (after _) k p one uncut (tops.held was k)
      (topsAfter.held wasAfter k)⟩
  · refine .inl fun l mem => ?_
    have same : held d.committed p k = held d.c p k :=
      held_same (TradeDone.untouched done was (fun e => one (.inl e)) fun e => one (.inr e)).1
    exact same ▸ mem

/-! ### Takeover -/

open Percolator.Core.Audit.TakeoverText (Hit positionAt) in
theorem takeover_kept {h : Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex)
    (saneAfter : Sane h.after h.pid h.dex) (k p : Pubkey) (one : p = h.loser ∨ p = h.taker)
    (uncut : Uncut (marketAt h.before k)) : ∀ l ∈ held h.after p k, l ∈ held h.before p k ∨
      Kept h.before h.after k p l := by
  intro l mem
  obtain ⟨-, -, others, -, -, was⟩ := TakeoverDone.party done one
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  have leg : l ∈ TradeText.legsIn h.after p k := List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩
  by_cases traded : k = h.market
  rotate_left
  · left
    rw [others k traded] at leg
    exact mem_held.mpr ⟨(List.mem_filter.mp leg).1, side, at_⟩
  right
  subst traded
  have mine : p ∈ [h.loser, h.taker] := by simpa using one
  have settled := TakeoverDone.settled_after done sane p mine l inside side
  rw [at_] at settled
  have uncut' : Uncut (marketAt h.after h.market) := by
    have m := (TakeoverDone.marketStays done sane).1
    change Uncut h.m'
    rw [m]
    exact uncut
  refine ⟨settled.1, settled.2.1, uncut', ?_⟩
  obtain ⟨gains, other, o, b, op⟩ := TakeoverDone.opened done sane
  obtain ⟨nx, ny, -, s, s', took, added, see, -⟩ := TakeoverDone.seen done sane op
  have only : ∀ {c : Chain} {x : Pubkey} {l : Rec.Leg}, TradeText.legsIn c x h.market = [l] →
      positionAt c x h.market = l := fun e => by
    unfold positionAt
    rw [e]
    rfl
  have here : positionAt h.after p h.market = l := by
    refine only ?_
    have is := (TakeoverDone.kinds_after done sane p).2.1.mpr was
    rcases TradeDone.one_record (k := h.market) saneAfter is with none_ | ⟨q, legs, -, -⟩
    · rw [none_] at leg
      exact absurd leg List.not_mem_nil
    · rw [legs, List.mem_singleton] at leg
      rw [legs, leg]
  rcases one with rfl | rfl
  · right
    have eq : h.x' = l := here
    have sx := see.sideX
    rw [eq] at sx
    have rx := see.rawX
    rw [eq] at rx
    have sidex : l.side = h.x.side := by
      rw [sx]
      refine ite_eq_right fun z => side ?_
      rw [sx, ite_eq_left z]
    have units : l.qty.toNat ≤ h.x.qty.toNat := by
      have fewer : h.qty < h.held := by
        have le := see.left
        have : h.qty ≠ h.held := fun e => side (by
          rw [sx, ite_eq_left]
          rw [← eq]
          exact see.flat.mpr e)
        omega
      have parts := see.parts fewer
      rw [eq] at parts
      have shape := (sane.2.1 h.loser was).2.2.2
      have x_mem : h.x ∈ positions h.before h.loser := by
        rcases TradeDone.one_record (k := h.market) sane was with none_ | ⟨q, legs, q_mem, -⟩
        · refine absurd ?_ see.some
          unfold Hit.x positionAt
          rw [none_]
          rfl
        · rw [show h.x = q from only legs]
          exact q_mem
      have written := (shape h.x x_mem).2.2.2.2.2.1 see.some
      have atM : h.x.market = h.market := by
        rcases TradeDone.one_record (k := h.market) sane was with none_ | ⟨q, legs, -, q_at⟩
        · refine absurd ?_ see.some
          unfold Hit.x positionAt
          rw [none_]
          rfl
        · rw [show h.x = q from only legs]
          exact q_at
      rw [atM] at written
      have le : h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat ≤ h.x.qty.toNat :=
        Nat.div_le_of_le_mul (by
          rw [Nat.mul_comm h.x.factor.toNat]
          exact Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp written.2))
      omega
    refine ⟨h.x, ?_, sidex, units⟩
    rcases TradeDone.one_record (k := h.market) sane was with none_ | ⟨q, legs, q_mem, q_at⟩
    · refine absurd ?_ see.some
      unfold Hit.x positionAt
      rw [none_]
      rfl
    · have qx : h.x = q := only legs
      rw [qx]
      exact mem_held.mpr ⟨q_mem, qx ▸ see.some, q_at⟩
  · left
    have eq : h.y' = l := here
    have full := (TakeoverDone.locks op.fine op.steps op.facts).2
    obtain ⟨-, -, mm_, -, lock⟩ := ny.numbers
    rw [eq] at mm_ lock
    rw [mm_, lock, full]
    exact UInt64.le_refl _

theorem few_takeover {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Takes d) (sane : ∀ x, Sane d.c d.pid x) (after : ∀ x, Sane d.committed d.pid x)
    (dex k : Pubkey) (uncut : Uncut (marketAt d.c k)) : Few d.c d.committed d.pid dex k := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨h, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  refine ⟨[h.loser, h.taker], rfl, fun p isP => .inr ?_⟩
  by_cases here : dex = h.dex
  rotate_left
  · have same := others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))
    rw [still.1] at same
    exact ⟨portfolio_same same isP, .inl fun l mem => by rwa [account_same same] at mem⟩
  subst here
  have was : PortfolioOf d.c d.pid h.dex p := (TakeoverDone.kinds_after done (sane _) p).2.1.mp isP
  refine ⟨was, ?_⟩
  by_cases one : p = h.loser ∨ p = h.taker
  · exact .inr ⟨by simpa using one, takeover_kept done (sane _) (after _) k p one uncut⟩
  · refine .inl fun l mem => ?_
    have notM : p ≠ h.market := fun e => by
      have m := done.records.2.2
      have size : Rec.Portfolio.accountSize.toNat = Rec.Market.size.toNat := was.2.1.symm.trans (e ▸ m.2.1)
      exact absurd size (by decide)
    have same : held d.committed p k = held d.c p k :=
      account_same (TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notM)
    exact same ▸ mem

/-! ### Refresh and closing -/

theorem few_portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex k : Pubkey) (after : Sane r.committed r.pid dex) (uncut : Uncut (marketAt r.c k)) :
    Few r.c r.committed r.pid dex k := by
  refine ⟨[r.portfolio.key, r.portfolio.key], rfl, fun p isP => .inr ?_⟩
  obtain ⟨was, unchanged | ⟨mine, -⟩⟩ := g3_portfolios r which h dex p isP
  · exact ⟨was, .inl fun l mem => by rwa [account_same unchanged] at mem⟩
  subst mine
  refine ⟨was, .inr ⟨List.mem_cons_self, fun l' mem => .inr ?_⟩⟩
  have same := g3_committed r which h.1
  have sameP : positions r.committed r.portfolio.key = positions r.after r.portfolio.key := by
    unfold positions
    rw [same]
  have sameM : marketAt r.committed k = marketAt r.after k := by
    unfold marketAt
    rw [same]
  obtain ⟨inside, side, at_⟩ := mem_held.mp mem
  rw [sameP] at inside
  have settled := (Proofs.PortfolioThen.upToDateAfterwards r which h).1 l' inside side
  rw [at_, ← sameM] at settled
  have once := (after.2.1 _ isP).2.2.1
  rw [sameP] at once
  obtain ⟨l, l_mem, -, market, sides, units, moved⟩ := g3_back r which h once l' inside
  have here : l.market = k := market.symm.trans at_
  refine ⟨settled.1, settled.2.1, ?_, .inr ⟨l, mem_held.mpr ⟨l_mem, sides ▸ side, here⟩, sides,
    Nat.le_of_eq (congrArg UInt64.toNat units)⟩⟩
  rw [sameM]
  unfold OnlyMoneyMoved at moved
  rw [here] at moved
  rw [moved]
  change Uncut (marketAt r.c l.market)
  rw [here]
  exact uncut

/-! ### Every instruction -/

theorem few (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (uncut : Uncut (marketAt a k)) : Few a b dep.progId dex k := by
  cases e with
  | other q =>
    refine ⟨[k, k], rfl, fun p is => .inr ?_⟩
    have h := settles_by_others dep dex k a b q s p is
    exact ⟨h.1, .inl fun l mem => h.2.1 ▸ mem⟩
  | ours metas sg data calls =>
    have saneA := (Never.reached_sane Never.opsStep s.reached).2
    have saneB := (Never.reached_sane Never.opsStep (LateKeeper.g6_reached_after dep a b _ s.reached s.step)).2
    have entry : dep.entrypoint = Percolator.Core.program := s.reached.1
    by_cases portfolio : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate
    · refine g3_call dep dex k a b metas sg data calls s portfolio (Q := fun b' => b' = b → Few a b' dep.progId dex k)
        (fun r which h pid same _ now => ?_) rfl
      have := few_portfolio r which h dex k (by rw [pid, now]; exact saneB dex) (by rw [same]; exact uncut)
      rwa [pid, same] at this
    have topsA : Tops a dep.progId := FactorTop.reached_top dep a s.reached
    have topsB : Tops b dep.progId :=
      FactorTop.reached_top dep b (LateKeeper.g6_reached_after dep a b _ s.reached s.step)
    have each : ∀ (op : UInt8) (run : Ptr → SolanaM Unit), Attempt.Routes Percolator.Core.program op run →
        byteArrayRead data 0 = op →
        (∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → (∀ x, Sane d.committed d.pid x) →
          Uncut (marketAt d.c k) → Tops d.c d.pid → Tops d.committed d.pid → Few d.c d.committed d.pid dex k) →
          Few a b dep.progId dex k :=
      fun op run routed byte goal => Pays.of_call routed (Q := fun b' => b' = b → Few a b' dep.progId dex k) entry byte
        s.step (fun d ok pid same _ _ now => by
          have := goal d ok (fun x => by rw [pid, same]; exact saneA x) (fun x => by rw [pid, now]; exact saneB x)
            (by rw [same]; exact uncut) (by rw [same, pid]; exact topsA) (by rw [now, pid]; exact topsB)
          rwa [pid, same] at this) rfl
    by_cases trade : byteArrayRead data 0 = IxOp.trade
    · exact each _ _ Percolator.Core.itself trade fun d ok h h' u t t' =>
        few_trade d ok (TradeSignedAttempts.trades d ok) h h' dex k u t t'
    by_cases matched : byteArrayRead data 0 = IxOp.tradeWithMatcher
    · exact each _ _ Percolator.Core.itself matched fun d ok h h' u t t' =>
        few_trade d ok (TradeWithMatcherAttempts.trades d ok) h h' dex k u t t'
    by_cases takeover : byteArrayRead data 0 = IxOp.takeover
    · exact each _ _ Percolator.Core.itself takeover fun d ok h h' u _ _ =>
        few_takeover d ok (TakeoverAttempts.takes d ok) h h' dex k u
    by_cases price : byteArrayRead data 0 = IxOp.updateOracle
    · have unnamed : ∀ m ∈ metas, m.key ≠ k := fun m inMetas e =>
        quiet (by simpa [UpdatesPrice, price] using ⟨m, inMetas, e⟩)
      have h := (g6_other_price dep dex k a b metas sg data calls s price unnamed).2
      exact ⟨[k, k], rfl, fun p is => .inr ⟨(h p is).1, .inl fun l mem => (h p is).2 ▸ mem⟩⟩
    refine ⟨[k, k], rfl, fun p is => ?_⟩
    rcases settles_by_rest dep dex k a b metas sg data calls s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at portfolio ⊢
      exact ⟨portfolio.1, portfolio.2, trade, matched, takeover, price⟩) p is with none_ | ⟨was, old⟩
    · exact .inl none_
    · exact .inr ⟨was, .inl old⟩

end Percolator.Core.Proofs.QuickKeeper
