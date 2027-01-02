import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.TradeSentences
import Percolator.Core.Proofs.TradeCounts

/-!
# `LockStaysWithSize` for the trades, from `TradeDone.Done`
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Never Percolator.Core.Audit.Headline
open Percolator.Core.Impl.TradeFill

/-- One side of a trader's position after a fill: what is left there is written at the side's factor `f`, and it is
    more than the size before only if the trader needs full locks. -/
def SideKept (f qty factor qty' factor' : UInt64) (n : Tally) : Prop :=
  qty' ≠ 0 → factor' = f ∧ (qty'.toNat ≤ Proofs.TradeSides.partsNat f qty factor ∨ n.needsInitial = true)

/-- What a fill leaves locked for one trader, `a` before and `a'` after: at least what the loss leaves, up to the
    maintenance margin. A trader whose size grew needs full locks. -/
def LockKept (k : UInt64) (p : Impl.Settle.Pool) (m : Book) (a a' : Position) (n : Tally) : Prop :=
  min (a.lock.toNat - Proofs.TradeWorks.lossOf k p (Proofs.TradeReduces.asTrader a)) a'.mm.toNat ≤ a'.lock.toNat ∧
  SideKept m.long.factor a.long a.factor a'.long a'.factor n ∧
  SideKept m.short.factor a.short a.factor a'.short a'.factor n

theorem fill_lock {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Proofs.TradeEffects.Sound m a b) :
    LockKept (Proofs.TradeEffects.indexOf m a) m.pool m a a' ta ∧
    LockKept (Proofs.TradeEffects.indexOf m b) m.pool m b b' tb := by
  obtain ⟨heldShort, heldLong, x, y, _, _, _, _, _, _, _, hs, hl, -, -, -, -, h10, -, -, -, -,
    -, -, pa, pb, -, -, na, -, -, nb⟩ := (Proofs.TradeFill.fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (Proofs.TradeEffects.indexOf m a) (Proofs.TradeEffects.indexOf m b) m.pool
    (Proofs.TradeReduces.asTrader a) (Proofs.TradeReduces.asTrader b)).eval = .ok (m'.pool, x, y, ta.debt, tb.debt)
    at h10
  obtain ⟨p1, p2, a1, b1, h1, h2, paid⟩ := Proofs.CreditSafe.bookBoth_credit sound.written.1 sound.written.2 h10
  have ka := (Proofs.TradeCredit.book_trader sound.written.1 h1).2
  have kb := (Proofs.TradeCredit.book_trader sound.written.2 h2).2
  have cash : a1.cash.toNat ≤ x.cash.toNat ∧ b1.cash.toNat ≤ y.cash.toNat := by
    rcases paid with ⟨u, v, c, d⟩ | ⟨rfl, rfl, -⟩
    · have ux : x.unpaid.toNat = 0 := by rw [u]; rfl
      have vy : y.unpaid.toNat = 0 := by rw [v]; rfl
      omega
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have any : Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf m b) p1 (Proofs.TradeReduces.asTrader b) =
      Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf m b) m.pool (Proofs.TradeReduces.asTrader b) :=
    Proofs.TradeWorks.loss_any _ _ _ (Proofs.TradeReduces.asTrader b) b.lock
  rw [any] at kb
  have ca : (Proofs.TradeReduces.asTrader a).cash = a.lock := rfl
  have cb : (Proofs.TradeReduces.asTrader b).cash = b.lock := rfl
  rw [ca] at ka
  rw [cb] at kb
  -- the sides
  obtain ⟨hS, hL, evS, evL, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, rl, rs, mL, mS,
    ⟨as, ass, bs, bss⟩, fa, fb⟩, -, -⟩ := Proofs.TradeEffects.sides_moved h sound
  obtain rfl : hS = heldShort := Except.ok.inj (evS.symm.trans hs)
  obtain rfl : hL = heldLong := Except.ok.inj (evL.symm.trans hl)
  have keepL (some : bought ≠ 0 ∨ sold ≠ 0) : m'.long.factor = m.long.factor := by
    rw [mL]
    change (if m'.holdersLong = 0 then FACTOR_ONE else long.factor) = _
    rw [ite_eq_right (Proofs.TradeEffects.recount_some rl some), movedL.factor]
  have keepS (some : covered ≠ 0 ∨ shorted ≠ 0) : m'.short.factor = m.short.factor := by
    rw [mS]
    change (if m'.holdersShort = 0 then FACTOR_ONE else short.factor) = _
    rw [ite_eq_right (Proofs.TradeEffects.recount_some rs some), movedS.factor]
  have one := Proofs.TradeEffects.one_side_after h sound
  have onLong (y : Position) (u v : UInt64) (f : y.factor = (Proofs.TradeFill.sideOf m' u v).factor) (n : u ≠ 0) :
      y.factor = m'.long.factor := by
    rw [f]
    simp [Proofs.TradeFill.sideOf, Proofs.TradeFill.pick_eq, n]
  have onShort (y : Position) (u v : UInt64) (f : y.factor = (Proofs.TradeFill.sideOf m' u v).factor) (z : u = 0)
      (n : v ≠ 0) : y.factor = m'.short.factor := by
    rw [f]
    simp [Proofs.TradeFill.sideOf, Proofs.TradeFill.pick_eq, z, n]
  have kept_ {s s' : Impl.Settle.Side} {q g held removes yq yg adds x y : UInt64}
      (mv : Proofs.TradeSides.Moved s s' q g held removes yq yg adds x y) :
      x.toNat ≤ Proofs.TradeSides.partsNat s.factor q g := by
    by_cases all : removes = held
    · rw [mv.all all]
      exact Nat.zero_le _
    · have := mv.rest all
      omega
  have added_ {s s' : Impl.Settle.Side} {q g held removes yq yg adds x y : UInt64}
      (mv : Proofs.TradeSides.Moved s s' q g held removes yq yg adds x y) (none : adds = 0) :
      y.toNat ≤ Proofs.TradeSides.partsNat s.factor yq yg := by
    rw [mv.added, none, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  refine ⟨⟨?_, fun some => ?_, fun some => ?_⟩, ?_, fun some => ?_, fun some => ?_⟩
  · have := pa.lock
    omega
  · have some' : bought ≠ 0 := as ▸ some
    refine ⟨(onLong a' _ _ fa some').trans (keepL (.inl some')), ?_⟩
    by_cases none : (Impl.TradeMoney.split o.qty hS hL).charged true = 0
    · exact .inl (as ▸ added_ movedL none)
    · exact .inr (by rw [na, Bool.or_eq_true]; exact .inl (bne_iff_ne.mpr none))
  · have some' : covered ≠ 0 := ass ▸ some
    have z : bought = 0 := by
      rcases one.1 with z | z
      · exact as.symm.trans z
      · exact absurd z some
    exact ⟨(onShort a' _ _ fa z some').trans (keepS (.inl some')), .inl (ass ▸ kept_ movedS)⟩
  · have := pb.lock
    omega
  · have some' : sold ≠ 0 := bs ▸ some
    exact ⟨(onLong b' _ _ fb some').trans (keepL (.inr some')), .inl (bs ▸ kept_ movedL)⟩
  · have some' : shorted ≠ 0 := bss ▸ some
    have z : sold = 0 := by
      rcases one.2 with z | z
      · exact bs.symm.trans z
      · exact absurd z some
    refine ⟨(onShort b' _ _ fb z some').trans (keepS (.inr some')), ?_⟩
    by_cases none : (Impl.TradeMoney.split o.qty hS hL).charged false = 0
    · exact .inl (bss ▸ added_ movedS none)
    · exact .inr (by rw [nb.1, Bool.or_eq_true]; exact .inl (bne_iff_ne.mpr none))

/-- **4c for a trade.** -/
theorem lockStaysWithSize {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey}
    (sane : Sane d.before d.pid d.dex) (one : p = d.a ∨ p = d.b) : Lock.Holds d.before d.after p := by
  intro l first l' second market sameSide
  have was := (trader done one).1
  have is := (trader done one).2.1
  have inBefore := (List.mem_filter.mp first).1
  by_cases traded : l.market ∈ d.fills.map (·.market)
  rotate_left
  · have legs := (trader done one).2.2 l.market traded
    have held : l' ∈ positions d.before p := by
      have : l' ∈ legsIn d.after p l.market :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp second).1, decide_eq_true market⟩
      rw [legs] at this
      exact (List.mem_filter.mp this).1
    have eq := Lock.one_per_market sane was inBefore held market
    subst eq
    refine Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans (Nat.div_le_of_le_mul (Nat.le_of_eq ?_)) (Nat.sub_le _ (-booked d.before l').toNat))
    rw [Nat.mul_assoc, Nat.mul_comm]
  obtain ⟨f, mem, at_⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := Proofs.TradeDone.sound done sane mem
  obtain ⟨ka, kb⟩ := fill_lock fd.run so
  have sides := Proofs.TradeEffects.one_side_after fd.run so
  have words := cost_in_words done sane mem fd.run
  -- the record before
  have legOne : legsIn d.before p f.market = [l] := by
    rcases one_record (k := f.market) sane was with none | ⟨q, one_, q_mem, q_market⟩
    · have : l ∈ legsIn d.before p f.market := List.mem_filter.mpr ⟨inBefore, decide_eq_true at_.symm⟩
      rw [none] at this
      exact absurd this List.not_mem_nil
    · rw [one_, Lock.one_per_market sane was inBefore q_mem (q_market.trans at_)]
  have readIs : read d.before p f.market = positionOf l := by
    unfold read
    rw [legOne]
  have inAfter : l' ∈ legsIn d.after p f.market :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp second).1, decide_eq_true (market.trans at_.symm)⟩
  have finish : ∀ (y : Position) (lock : UInt64) (n : Tally),
      Stored d.after p f.market (f.m d.before).marketId { y with lock } →
      (y.long = 0 ∨ y.short = 0) → y.lock ≤ lock →
      LockKept (Proofs.TradeEffects.indexOf (bookOf (f.m d.before)) (positionOf l)) (bookOf (f.m d.before)).pool
        (bookOf (f.m d.before)) (positionOf l) y n →
      (n.needsInitial = true → NeedsInitial d.before p d.fills) →
      min ((l.lockedMm.toNat - (-(booked d.before l)).toNat) * l'.qty.toNat * l.factor.toNat /
        (l.qty.toNat * l'.factor.toNat)) l'.cachedMm.toNat ≤ l'.lockedMm.toNat := by
    intro y lock n stored oneSide up kept needs
    unfold Stored at stored
    split at stored
    · rw [stored] at inAfter
      exact absurd inAfter List.not_mem_nil
    obtain ⟨q, q_is, holds⟩ := stored
    rw [q_is, List.mem_singleton] at inAfter
    subst inAfter
    have factor : l'.factor = y.factor := by
      have := (stored_record (y := { y with lock }) holds oneSide).2.2.2
      exact this
    have sideIs : l'.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT :=
      holds.side
    obtain ⟨raw, -, -, -, cmm, -, locked⟩ := holds.numbers
    have raw : l'.qty = y.long + y.short := raw
    have cmm : l'.cachedMm = y.mm := cmm
    have locked : l'.lockedMm = lock := locked
    have sideNow : l.side ≠ SIDE_FLAT := of_decide_eq_true (List.mem_filter.mp first).2
    have shape := (sane.2.1 p was).2.2.2 l inBefore
    have d' : SIDE_LONG ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_FLAT ∧ SIDE_SHORT ≠ SIDE_FLAT := by
      decide
    have loss : Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf (bookOf (f.m d.before)) (positionOf l))
        (bookOf (f.m d.before)).pool (Proofs.TradeReduces.asTrader (positionOf l)) = (-(booked d.before l)).toNat := by
      have words := (loss_in_words (k := f.market) sane was (bookOf (f.m d.before)).pool (f.m d.before) rfl
        (positionOf l) readIs.symm).1
      rw [legOne] at words
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at words
      unfold Proofs.TradeWorks.lossOf
      rw [words]
      unfold booked Headline.result
      have m : marketAt d.before l.market = f.m d.before := by rw [← at_]; rfl
      rw [m]
      rfl
    have low := kept.1
    rw [loss] at low
    have old : (positionOf l).lock.toNat = l.lockedMm.toNat := rfl
    rw [old] at low
    have le := UInt64.le_iff_toNat_le.mp up
    rw [show l'.cachedMm.toNat = y.mm.toNat by rw [cmm], show l'.lockedMm.toNat = lock.toNat by rw [locked]]
    -- on the side of the position: at most the size before, or full locks
    have size : l'.qty.toNat * l.factor.toNat ≤ l.qty.toNat * l'.factor.toNat ∨ n.needsInitial = true := by
      have rounded_ {F q q' g : UInt64} (live : g ≠ 0) (le : q'.toNat ≤ Proofs.TradeSides.partsNat F q g) :
          q'.toNat * g.toNat ≤ q.toNat * F.toNat := by
        have pos : 0 < g.toNat := Nat.pos_of_ne_zero fun z => live (UInt64.toNat_inj.mp z)
        unfold Proofs.TradeSides.partsNat at le
        rw [Nat.max_eq_left pos] at le
        exact (Nat.le_div_iff_mul_le pos).mp le
      have live : l.factor ≠ 0 := fun z => by
        have := (shape.2.2.2.2.2.1 sideNow).1
        rw [z] at this
        exact absurd this (by decide)
      have atSide : sideFactor l (f.m d.before) ≤ l.factor := by
        have := (shape.2.2.2.2.2.1 sideNow).2
        rwa [show marketAt d.before l.market = f.m d.before by rw [← at_]; rfl] at this
      rcases shape.2.2.2.1 with flat | long | short
      · exact absurd flat sideNow
      · have has : y.long ≠ 0 := fun z => by
          rw [sameSide, long, ite_eq_right (fun h => h z)] at sideIs
          split at sideIs
          · exact d'.1 sideIs
          · exact d'.2.2.1 sideIs
        have q' : l'.qty = y.long := by
          rw [raw, oneSide.resolve_left has, UInt64.add_zero]
        have q : (positionOf l).long = l.qty := by simp [positionOf, long]
        obtain ⟨g, le | full⟩ := kept.2.1 has
        · rw [q] at le
          refine .inl ?_
          rw [q', factor, g]
          exact rounded_ live le
        · exact .inr full
      · have has : y.short ≠ 0 := fun z => by
          rw [sameSide, short] at sideIs
          split at sideIs
          · exact d'.2.1 sideIs
          · rw [ite_eq_right (fun h => h z)] at sideIs
            exact d'.2.2.2 sideIs
        have none : y.long = 0 := oneSide.resolve_right has
        have q' : l'.qty = y.short := by rw [raw, none, UInt64.zero_add]
        have q : (positionOf l).short = l.qty := by
          simp [positionOf, short, d'.2.1]
        obtain ⟨g, le | full⟩ := kept.2.2 has
        · rw [q] at le
          refine .inl ?_
          rw [q', factor, g]
          exact rounded_ live le
        · exact .inr full
    rcases size with small | grew
    · have scaled : (l.lockedMm.toNat - (-(booked d.before l)).toNat) * l'.qty.toNat * l.factor.toNat /
          (l.qty.toNat * l'.factor.toNat) ≤ l.lockedMm.toNat - (-(booked d.before l)).toNat := by
        refine Nat.div_le_of_le_mul ?_
        rw [Nat.mul_assoc, Nat.mul_comm (l.qty.toNat * l'.factor.toNat)]
        exact Nat.mul_le_mul_left _ small
      omega
    · -- a larger size: the locks are full
      have full := ((moreNeedsAll done sane p (by rcases one with h | h <;> simp [h])).1
        (.inl (needs grew))).2.2 l' (List.mem_filter.mp second).1
      have := UInt64.le_iff_toNat_le.mp full
      rw [cmm, locked] at this
      exact Nat.le_trans (Nat.min_le_right _ _) this
  have needsOf : ∀ (n : Tally), (n.needsInitial = true ↔
      0 < f.adds d.before p ∨ f.Outside d.before ∧ 0 < f.cost d.before p) →
      n.needsInitial = true → NeedsInitial d.before p d.fills :=
    fun n iff h => ⟨f, mem, iff.mp h⟩
  have who : p = f.buyer ∨ p = f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases one with h | h
    · exact .inl (h.trans h1.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inl (h.trans h1.symm)
  rcases who with buyer | seller
  · rw [← buyer, readIs] at ka
    exact finish a' lockB ta (buyer ▸ fd.buyer) sides.1 fd.locks.1 ka (needsOf ta (buyer ▸ words.2.2.2.1))
  · rw [← seller, readIs] at kb
    exact finish b' lockS tb (seller ▸ fd.seller) sides.2 fd.locks.2.2.1 kb (needsOf tb (seller ▸ words.2.2.2.2))

end Percolator.Core.Proofs.TradeDone
