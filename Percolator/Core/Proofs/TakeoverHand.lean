import Percolator.Core.Proofs.TakeoverSteps
import Percolator.Core.Proofs.TradeEffects

/-! # A hand-over at the mark: all that it does

Both positions are up to date and there is no fee, so nothing is settled and nobody pays: units go from one position to
the other, and each keeps as much of its lock as its new margin needs. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverHand

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fill fillTaker pick)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Takeover
open Percolator.Core.Proofs.TradeFill (fill_ok fillTaker_eq pick_eq sideOf)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TakeoverPiece (sideAt split_over worth_zero)

/-- What the hand-over does to one trader's money: no loss, no gain, no cost. The lock falls to the new margin, and what
    it loses is free money. -/
structure Calm (x x' : Position) (n : Tally) : Prop where
  debt : n.debt = 0
  cost : n.pays = n.gets
  unpaid : x'.unpaid = x.unpaid
  lock : x'.lock.toNat = min x.lock.toNat x'.mm.toNat
  freed : n.freed.toNat + x'.lock.toNat = x.lock.toNat

theorem fill_calm {t : Terms} {o : Order} {m m' : Book} {a b a' b' : Position} {ta tb : Tally} (free : t.feeBps = 0)
    (atMark : o.price = 0) (qa : Quiet t.toTerms (sideAt m a).k m.pool (asTrader a))
    (qb : Quiet t.toTerms (sideAt m b).k m.pool (asTrader b))
    (h : (fill t o m a b).eval = .ok (m', (a', ta), (b', tb))) :
    m'.pool = m.pool ∧ m'.fees = m.fees ∧ m'.premium = m.premium ∧ Calm a a' ta ∧ Calm b b' tb := by
  have index (z : Position) : pick z.long m.long.k m.short.k = (sideAt m z).k := by
    rw [pick_eq]
    unfold sideAt
    by_cases c : z.long = 0 <;> simp [c]
  have premium : m'.premium = m.premium := by
    have h := h
    simp only [fill, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, z, paid, _, -, _, -, _, -, _, -, h⟩ := h
    simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [Impl.TradeMoney.pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at paid
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := paid
    simp [Impl.TradeStep.movePremium, free]
  obtain ⟨_, _, x, y, z, _, _, _, _, -, -, -, -, -, -, booked, -, -, paid, fees, -, -, pa, pb, ga, sa, -, gb, sb, -⟩ :=
    (fill_ok h).parts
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

/-- A side where nobody takes off or adds stays as it is. -/
theorem move_none {s s' : Side} {held a b : UInt64} (z : held = 0)
    (h : (move s 0 held 0 0).eval = .ok (s', a, b)) : s' = s ∧ a = 0 ∧ b = 0 := by
  subst z
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, h1, _, h2, c, h3, u, h4, _, -, rfl, rfl, rfl⟩ := h
  rw [Scalar.eval_ite] at h1 h2
  simp only [true_or, decide_true, ↓reduceIte] at h1 h2
  obtain rfl := Except.ok.inj h1
  obtain rfl := Except.ok.inj h2
  have e3 := (checkedAdd_exact h3).2.1
  have e4 := (checkedAdd_exact h4).2.1
  rw [UInt64.sub_zero, UInt64.add_zero] at e3 e4
  exact ⟨by rw [e3, e4], rfl, rfl⟩

/-- **A hand-over.** `took` units leave `x`, `added` units come to `y`, on the side of `x`; the other side of the
    market, its money, fees and premium stay. -/
structure Handed (t : Terms) (m m' : Book) (x y x' y' : Position) (tx ty : Tally) (qty held : UInt64) (s' : Side)
    (took added : UInt64) : Prop where
  moved : (move (sideAt m x) (x.long + x.short) held qty qty).eval = .ok (s', took, added)
  sides : if x.long ≠ 0 then
      m'.long = s' ∧ m'.short = m.short ∧ x'.long = x.long - took ∧ x'.short = 0 ∧
        y'.long = y.long + added ∧ y'.short = 0
    else m'.short = s' ∧ m'.long = m.long ∧ x'.short = x.short - took ∧ x'.long = 0 ∧
        y'.short = y.short + added ∧ y'.long = 0
  pool : m'.pool = m.pool ∧ m'.fees = m.fees ∧ m'.premium = m.premium
  loser : Calm x x' tx
  taker : Calm y y' ty
  /-- The taker is asked for initial margin. -/
  needs : ty.needsInitial = true
  /-- Both are settled at the side that they stand on afterwards. -/
  placed : ∀ z ∈ [x', y'], z.entryK = (sideOf m' z.long z.short).k ∧
    z.mm.toNat = marginNat t.toTerms (sideOf m' z.long z.short) (z.long + z.short) t.mmBps ∧
    z.im.toNat = marginNat t.toTerms (sideOf m' z.long z.short) (z.long + z.short) t.imBps

theorem hand {t : Terms} {qty held : UInt64} {m m' : Book} {x y x' y' : Position} {tx ty : Tally}
    (free : t.feeBps = 0) (one : (x.long = 0) ≠ (x.short = 0))
    (qx : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x))
    (qy : Quiet t.toTerms (sideAt m y).k m.pool (asTrader y))
    (same : (x.long = 0 ∨ y.short = 0) ∧ (x.short = 0 ∨ y.long = 0))
    (worth_ : held.toNat = TradeSides.worth (sideAt m x).units.toNat (sideAt m x).contracts.toNat
      (x.long + x.short).toNat) (le : qty ≤ held)
    (h : (fillTaker (x.long != 0) t ⟨qty, 0⟩ m y x).eval = .ok (m', (y', ty), (x', tx))) :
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
    have placed := Proofs.TradeEffects.fill_placed h
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, hs, hl, some, -, -, -, -, ml, ms,
      -, -, -, -, pa, pb, -, -, -, -, -, needs⟩ := (fill_ok h).parts
    have flat : y.long = 0 := same.2.resolve_left sh
    obtain rfl : held = heldShort := UInt64.toNat_inj.mp (by rw [worth_, hs, side, l, UInt64.zero_add])
    have none_ : heldLong = 0 := UInt64.toNat_inj.mp (by rw [hl, flat]; exact worth_zero _ _)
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
    rw [e3, e4, flat] at ml
    obtain ⟨same_, rfl, rfl⟩ := move_none none_ ml
    refine ⟨m1.short, covered, shorted, ?_, ?_, ⟨pool, fees, premium⟩, cx, cy, ?_, ?_⟩
    · rw [side, l, UInt64.zero_add]
      exact ms
    · rw [ite_eq_right (by simp [l])]
      refine ⟨rfl, same_, pa.units.2, ?_, pb.units.2, ?_⟩
      · rw [pa.units.1, l, UInt64.add_zero]
      · rw [pb.units.1, flat, UInt64.sub_zero]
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
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, hs, hl, some, -, -, -, -, ml, ms,
      -, -, -, -, pa, pb, -, -, needs, -⟩ := (fill_ok h).parts
    have flat : y.short = 0 := same.1.resolve_left l
    obtain rfl : held = heldLong := UInt64.toNat_inj.mp (by rw [worth_, hl, side, sh, UInt64.add_zero])
    have none_ : heldShort = 0 := UInt64.toNat_inj.mp (by rw [hs, flat]; exact worth_zero _ _)
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inl ⟨none_, le⟩)
    rw [decide_eq_true none_] at e1 e2 e3 e4
    simp only [Bool.not_true] at e1 e2 e3 e4
    dsimp only at ml ms needs some
    rw [e2] at needs
    rw [e1, e2] at ml
    rw [e3, e4, flat] at ms
    obtain ⟨same_, rfl, rfl⟩ := move_none none_ ms
    refine ⟨m1.long, sold, bought, ?_, ?_, ⟨pool, fees, premium⟩, cx, cy, ?_, ?_⟩
    · rw [side, sh, UInt64.add_zero]
      exact ml
    · rw [ite_eq_left l]
      refine ⟨rfl, same_, pb.units.1, ?_, pa.units.1, ?_⟩
      · rw [pb.units.2, sh, UInt64.add_zero]
      · rw [pa.units.2, flat, UInt64.sub_zero]
    · rw [needs, bne_iff_ne.mpr (nonzero some), Bool.true_or]
    · intro w hw
      exact placed w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; exact hw.symm)

end Percolator.Core.Proofs.TakeoverHand
