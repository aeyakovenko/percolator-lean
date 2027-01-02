import Percolator.Core.Proofs.TakeoverSteps
import Percolator.Core.Proofs.TradeEffects
import Percolator.Core.Proofs.TakeoverRuns

/-! # A hand-over at the mark: all that it does

Both positions are up to date and there is no fee, so nothing is settled and nobody pays: contracts go from one position to
the other, and each keeps as much of its lock as its new margin needs. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverHand

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side contractsDown)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fill fillTaker pick recount count)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Takeover
open Percolator.Core.Proofs.TradeFill (fill_ok fillTaker_eq pick_eq sideOf closed)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TakeoverPiece (sideAt split_over held_zero)
open Percolator.Core.Proofs.TakeoverRuns (move_nothing)
open Percolator.Core.Proofs.TradeEffects (Sound)

/-- What the hand-over does to one trader's money: no loss, no gain, no cost. The lock falls to the new margin, and what
    it loses is free money. -/
structure Calm (x x' : Position) (n : Tally) : Prop where
  debt : n.debt = 0
  cost : n.pays = n.gets
  unpaid : x'.unpaid = x.unpaid
  lock : x'.lock.toNat = min x.lock.toNat x'.mm.toNat
  freed : n.freed.toNat + x'.lock.toNat = x.lock.toNat

theorem fill_calm {t : Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (free : t.feeBps = 0) (atMark : o.price = 0) (qa : Quiet t.toTerms (sideAt m a).k m.pool (asTrader a))
    (qb : Quiet t.toTerms (sideAt m b).k m.pool (asTrader b))
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    m'.pool = m.pool ∧ m'.fees = m.fees ∧
    (m'.premium = m.premium ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed ∧
      m'.premiumStood = m.premiumStood) ∧
    Calm a a' ta ∧ Calm b b' tb := by
  have index (z : Position) : pick z.long m.long.k m.short.k = (sideAt m z).k := by
    rw [pick_eq]
    unfold sideAt
    by_cases c : z.long = 0 <;> simp [c]
  obtain ⟨_, _, x, y, z, _, _, _, _, _, _, -, -, -, -, -, -, booked, -, -, paid, fees, prem, -, pa, pb, ga, sa, -, gb,
    sb, -⟩ := (fill_ok h).parts
  have premium : m'.premium = m.premium ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed ∧
      m'.premiumStood = m.premiumStood := by
    have still : ∀ s : Percolator.Core.Impl.TradeMoney.Split, ¬ Proofs.TradeFill.Moves t s := fun _ moves =>
      moves.2 free
    have p1 := prem.premium
    have p2 := prem.since
    have p3 := prem.owed
    have p4 := prem.stood
    rw [ite_eq_right (still _)] at p1 p2 p3 p4
    exact ⟨p1, p2, p3, p4⟩
  rw [index, index] at booked
  obtain ⟨pool, rfl, rfl, da, db⟩ := bookBoth_quiet qa qb booked
  have none_ (q : UInt64) : TradeStep.feeOf t q = 0 := by
    unfold TradeStep.feeOf
    rw [free, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero]
    decide
  have level : TradeStep.priceDiff t o.qty (pick o.price o.price t.mark) = 0 := by
    rw [pick_eq, ite_eq_left atMark]
    have : TradeStep.gap t o.qty t.mark = 0 := by
      unfold TradeStep.gap
      rw [Nat.sub_self, Nat.add_zero, Nat.mul_zero]
      decide
    unfold TradeStep.priceDiff
    rw [this]
    split <;> rfl
  have e1 := paid.buyer
  have e2 := paid.seller
  have e3 := paid.fees
  rw [none_, level] at e1 e2
  rw [none_, none_] at e3
  refine ⟨pool, ?_, premium, ⟨da, ?_, pa.unpaid, ?_, pa.freed⟩, ⟨db, ?_, pb.unpaid, ?_, pb.freed⟩⟩
  · rw [fees]
    exact UInt64.toNat_inj.mp e3
  · rw [ga, sa]
    exact UInt64.toNat_inj.mp (by omega)
  · rw [pa.lock]
    exact congrArg (Nat.min · _) (Nat.min_self _)
  · rw [gb, sb]
    exact UInt64.toNat_inj.mp (by omega)
  · rw [pb.lock]
    exact congrArg (Nat.min · _) (Nat.min_self _)

theorem nonzero {q : UInt64} (h : 0 < q) : q ≠ 0 := fun e => by
  rw [e] at h
  exact absurd h (by decide)

theorem recount_swap (n a b a' b' : UInt64) : recount n a b a' b' = recount n b a b' a' := by
  unfold recount
  rw [UInt64.add_comm (count a), UInt64.add_comm (count a')]

/-- **A hand-over.** Of the position `x` there are `took` parts left, `y` has `added` parts afterwards, both on the side
    of `x`; the other side of the market, its money, fees and premium stay. -/
structure Handed (t : Terms) (m m' : Book) (x y x' y' : Position) (tx ty : Tally) (qty held : UInt64) (s' : Side)
    (took added : UInt64) : Prop where
  moved : (move (sideAt m x) (x.long + x.short) x.factor held qty (y.long + y.short) y.factor qty).eval =
    .ok (s', took, added)
  sides : if x.long ≠ 0 then
      m'.long = closed s' m'.holdersLong m'.holdersShort ∧
        m'.short = closed m.short m'.holdersShort m'.holdersLong ∧ x'.long = took ∧ x'.short = 0 ∧
        y'.long = added ∧ y'.short = 0
    else m'.short = closed s' m'.holdersShort m'.holdersLong ∧
        m'.long = closed m.long m'.holdersLong m'.holdersShort ∧ x'.short = took ∧ x'.long = 0 ∧
        y'.short = added ∧ y'.long = 0
  counted : (recount m.holdersLong x.long y.long x'.long y'.long).eval = .ok m'.holdersLong ∧
    (recount m.holdersShort x.short y.short x'.short y'.short).eval = .ok m'.holdersShort ∧
    (recount m.openLegs (x.long + x.short) (y.long + y.short) (x'.long + x'.short) (y'.long + y'.short)).eval =
      .ok m'.openLegs
  pool : m'.pool = m.pool ∧ m'.fees = m.fees ∧
    (m'.premium = m.premium ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed ∧
      m'.premiumStood = m.premiumStood)
  loser : Calm x x' tx
  taker : Calm y y' ty
  /-- The taker is asked for initial margin. -/
  needs : ty.needsInitial = true
  /-- Both are settled at the side that they stand on afterwards. -/
  placed : ∀ z ∈ [x', y'], z.entryK = (sideOf m' z.long z.short).k ∧ z.factor = (sideOf m' z.long z.short).factor ∧
    Written (z.long + z.short) z.factor ∧
    z.mm.toNat = marginNat t.toTerms (sideOf m' z.long z.short) (z.long + z.short) z.factor t.mmBps ∧
    z.im.toNat = marginNat t.toTerms (sideOf m' z.long z.short) (z.long + z.short) z.factor t.imBps

theorem hand {t : Terms} {qty held : UInt64} {m m' : Book} {x y x' y' : Position} {tx ty : Tally}
    (free : t.feeBps = 0) (one : (x.long = 0) ≠ (x.short = 0))
    (qx : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x))
    (qy : Quiet t.toTerms (sideAt m y).k m.pool (asTrader y))
    (same : (x.long = 0 ∨ y.short = 0) ∧ (x.short = 0 ∨ y.long = 0)) (sound : Sound m x y)
    (heldIs : (contractsDown (sideAt m x).factor (x.long + x.short) x.factor).eval = .ok held) (le : qty ≤ held)
    (h : (fillTaker (x.long != 0) t ⟨qty, 0⟩ 0 m y x).eval = .ok (m', (y', ty), (x', tx))) :
    ∃ s' took added, Handed t m m' x y x' y' tx ty qty held s' took added := by
  simp only [fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨m1, a, b⟩, h, rfl, h2, h3⟩ := h
  by_cases l : x.long = 0
  · have sh : x.short ≠ 0 := fun e => one (by rw [l, e])
    have side : sideAt m x = m.short := by unfold sideAt; simp [l]
    simp only [l, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h h2 h3
    subst h2
    subst h3
    obtain ⟨pool, fees, premium, cx, cy⟩ := fill_calm free rfl qx qy h
    have placed := Proofs.TradeEffects.fill_placed h sound
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, long, short, hs, hl, some, -, -, -, -, ml, ms,
      -, -, -, -, pa, pb, -, -, -, -, -, needs, -, cl, cs, co, el, es⟩ := (fill_ok h).parts
    have flat : y.long = 0 := same.2.resolve_left sh
    have total : x.long + x.short = x.short := by rw [l, UInt64.zero_add]
    have totalY : y.long + y.short = y.short := by rw [flat, UInt64.zero_add]
    obtain rfl : held = heldShort := by
      rw [side, total] at heldIs
      exact Except.ok.inj (heldIs.symm.trans hs)
    have none_ : heldLong = 0 := held_zero (factor := y.factor) (side := m.long.factor) (flat ▸ hl)
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inr ⟨none_, le⟩)
    have no : decide (held = 0) = false := decide_eq_false fun e => by
      rw [e, UInt64.le_iff_toNat_le] at le
      rw [UInt64.lt_iff_toNat_lt] at some
      exact absurd (Nat.lt_of_lt_of_le some le) (Nat.lt_irrefl _)
    rw [no] at e1 e2 e3 e4
    simp only [Bool.not_false] at e1 e2 e3 e4
    dsimp only at ml ms needs some
    rw [e2] at needs
    rw [e1, e2] at ms
    rw [e3, e4, flat, l, none_] at ml
    have quiet := Except.ok.inj (ml.symm.trans (move_nothing _ _ _))
    simp only [Prod.mk.injEq] at quiet
    obtain ⟨same_, rfl, rfl⟩ := quiet
    subst same_
    have xl := pa.size.1
    have xs := pa.size.2
    have yl := pb.size.1
    have ys := pb.size.2
    refine ⟨short, covered, shorted, ?_, ?_, ?_, ⟨pool, fees, premium⟩, cx, cy, ?_, ?_⟩
    · rw [side, total, totalY]
      exact ms
    · rw [ite_eq_right (by simp [l])]
      exact ⟨es, el, xs, xl, ys, yl⟩
    · rw [xl, xs, yl, ys]
      rw [l, flat] at cl co ⊢
      refine ⟨cl, cs, ?_⟩
      simpa only [UInt64.zero_add] using co
    · rw [needs, bne_iff_ne.mpr (nonzero some), Bool.true_or]
    · exact placed
  · have sh : x.short = 0 := Classical.byContradiction fun e => one (by rw [eq_false l, eq_false e])
    have side : sideAt m x = m.long := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = true := bne_iff_ne.mpr l
    simp only [yes, ↓reduceIte] at h h2 h3
    subst h2
    subst h3
    obtain ⟨pool, fees, premium, cy, cx⟩ := fill_calm free rfl qy qx h
    have placed := Proofs.TradeEffects.fill_placed h
      ⟨⟨sound.oneSide.2, sound.oneSide.1⟩, sound.within.2.2.1, sound.within.2.2.2, sound.within.1, sound.within.2.1⟩
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, long, short, hs, hl, some, -, -, -, -, ml, ms,
      -, -, -, -, pa, pb, -, -, needs, -, -, -, -, cl, cs, co, el, es⟩ := (fill_ok h).parts
    have flat : y.short = 0 := same.1.resolve_left l
    have total : x.long + x.short = x.long := by rw [sh, UInt64.add_zero]
    have totalY : y.long + y.short = y.long := by rw [flat, UInt64.add_zero]
    obtain rfl : held = heldLong := by
      rw [side, total] at heldIs
      exact Except.ok.inj (heldIs.symm.trans hl)
    have none_ : heldShort = 0 := held_zero (factor := y.factor) (side := m.short.factor) (flat ▸ hs)
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inl ⟨none_, le⟩)
    rw [decide_eq_true none_] at e1 e2 e3 e4
    simp only [Bool.not_true] at e1 e2 e3 e4
    dsimp only at ml ms needs some
    rw [e2] at needs
    rw [e1, e2] at ml
    rw [e3, e4, flat, sh, none_] at ms
    have quiet := Except.ok.inj (ms.symm.trans (move_nothing _ _ _))
    simp only [Prod.mk.injEq] at quiet
    obtain ⟨same_, rfl, rfl⟩ := quiet
    subst same_
    have yl := pa.size.1
    have ys := pa.size.2
    have xl := pb.size.1
    have xs := pb.size.2
    refine ⟨long, sold, bought, ?_, ?_, ?_, ⟨pool, fees, premium⟩, cx, cy, ?_, ?_⟩
    · rw [side, total, totalY]
      exact ml
    · rw [ite_eq_left l]
      exact ⟨el, es, xl, xs, yl, ys⟩
    · rw [xl, xs, yl, ys]
      rw [sh, flat] at cs co ⊢
      rw [recount_swap m.holdersLong] at cl
      rw [recount_swap m.holdersShort] at cs
      rw [recount_swap m.openLegs] at co
      refine ⟨cl, cs, ?_⟩
      simpa only [UInt64.add_zero] using co
    · rw [needs, bne_iff_ne.mpr (nonzero some), Bool.true_or]
    · intro w hw
      exact placed w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; exact hw.symm)

end Percolator.Core.Proofs.TakeoverHand
