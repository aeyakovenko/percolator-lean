import Percolator.Core.Proofs.TakeoverHand
import Percolator.Core.Proofs.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverWorks
import Percolator.Core.Proofs.TradePurseExact

/-! # The money of both portfolios in a takeover

The loser's cash falls by the fee, the taker's grows by it, and nothing else moves money. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverMoney

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally topUp)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TakeoverSteps Percolator.Core.Proofs.TakeoverHand
open Percolator.Core.Proofs.TakeoverPiece (sideAt)
open Percolator.Core.Proofs.TradeReduces (InLimits)
open Percolator.Core.Proofs.TakeoverDone (Numbers)

/-- The purse has this position in its sums, the other locks are within their margins, and no fill was added yet. -/
structure Holds (p : Purse) (x : Position) : Prop where
  fresh : p.sum = ⟨0, 0, 0, 0, false⟩
  lock : x.lock.toNat ≤ p.locked.toNat
  mm : x.mm.toNat ≤ p.allMm.toNat
  im : x.im.toNat ≤ p.allIm.toNat
  others : p.locked.toNat + x.mm.toNat ≤ p.allMm.toNat + x.lock.toNat

/-- One purse, from the position `x` before to `z` afterwards, when `away` leaves the lock and `extra` comes in. -/
structure Moved (p r : Purse) (x y z : Position) (away extra : Nat) (needs : Bool) : Prop where
  cash : r.free.toNat + r.locked.toNat + away = p.free.toNat + p.locked.toNat + extra
  locked : r.locked.toNat + x.lock.toNat = p.locked.toNat + z.lock.toNat
  allMm : r.allMm.toNat + x.mm.toNat = p.allMm.toNat + z.mm.toNat
  allIm : r.allIm.toNat + x.im.toNat = p.allIm.toNat + z.im.toNat
  /-- Only the lock is filled up, as far as the free money goes. -/
  same : z = { y with lock := z.lock }
  lock : y.lock.toNat ≤ z.lock.toNat ∧ z.lock.toNat ≤ y.mm.toNat ∧ (z.lock = y.mm ∨ r.free = 0)
  needs : r.sum.needsInitial = needs

theorem moved {p p1 p2 r : Purse} {x y z : Position} {n : Tally} {away extra : Nat} (holds : Holds p x)
    (debt : n.debt = 0) (cost : n.gets.toNat = n.pays.toNat + extra)
    (freed : n.freed.toNat + y.lock.toNat + away = x.lock.toNat) (short : y.lock.toNat ≤ y.mm.toNat)
    (h1 : (p.add x y n).eval = .ok p1) (h2 : p1.settled.eval = .ok p2) (h3 : (r, z) = topUp p2 y) :
    Moved p r x y z away extra n.needsInitial := by
  have one : (TradePurse.addAll p [⟨x, y, n⟩]).eval = .ok p1 := by
    simp only [TradePurse.addAll, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨p1, h1, rfl⟩
  obtain ⟨f, l, m, i, d, fr, g, pa, needs⟩ := TradePurse.addAll_exact one (by simpa using holds.lock)
    (by simpa using holds.mm) (by simpa using holds.im)
  simp only [TradePurse.total_cons, TradePurse.total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left,
    holds.fresh, debt, UInt64.toNat_zero, Nat.zero_add, Bool.false_eq_true, false_or] at l m i d fr g pa needs
  obtain ⟨-, -, -, e, money⟩ := TradePurse.settled_iff.mp h2
  have e1 : p2.locked = p1.locked := by rw [e]
  have e2 : p2.allMm = p1.allMm := by rw [e]
  have e3 : p2.allIm = p1.allIm := by rw [e]
  have e4 : p2.sum = p1.sum := by rw [e]
  have h := Prod.mk.injEq .. ▸ h3
  obtain ⟨rfl, rfl⟩ := h
  have others := holds.others
  have top := p1.allMm.toNat_lt
  have s := sub_toNat short
  have lo := least_toNat (y.mm - y.lock) p2.free
  have k1 := sub_toNat (a := p2.free) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  have k2 := congrArg UInt64.toNat e1
  have k3 := congrArg UInt64.toNat f
  have k4 := add_toNat (a := p2.locked) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  have k5 := add_toNat (a := y.lock) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by
    have := y.mm.toNat_lt
    omega)
  refine ⟨?_, ?_, ?_, ?_, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [topUp]
    omega
  · dsimp only [topUp]
    omega
  · dsimp only [topUp]
    rw [e2]
    exact m
  · dsimp only [topUp]
    rw [e3]
    exact i
  · dsimp only [topUp]
    omega
  · dsimp only [topUp]
    omega
  · dsimp only [topUp]
    by_cases c : y.mm.toNat - y.lock.toNat ≤ p2.free.toNat
    · exact .inl (UInt64.toNat_inj.mp (by omega))
    · exact .inr (UInt64.toNat_inj.mp (by
        rw [show (0 : UInt64).toNat = 0 from rfl]
        omega))
  · dsimp only [topUp]
    rw [e4]
    exact Bool.eq_iff_iff.mpr needs

/-! ### The whole takeover -/

/-- What the records guarantee before the call. -/
structure Fine (i : Input) : Prop where
  limits : InLimits i.t i.m
  mark : 0 < i.t.mark
  loser : Numbers i.t i.m i.x
  taker : Numbers i.t i.m i.y
  p : Holds i.p i.x
  q : Holds i.q i.y

/-- **What an accepted takeover does with contracts, units and money.** -/
structure Facts (i : Input) (o : Output) (b : Between) : Prop where
  one : (i.x.long = 0) ≠ (i.x.short = 0)
  held : b.held.toNat = TradeSides.worth (sideAt i.m i.x).units.toNat (sideAt i.m i.x).contracts.toNat
    (i.x.long + i.x.short).toNat
  qty : b.qty.toNat = min i.asks.toNat b.need.toNat ∧ b.qty ≤ b.held ∧ 0 < b.qty
  fee : b.fee.toNat ≤ i.x.lock.toNat
  hand : ∃ s' took added, Handed { i.t with feeBps := 0 } i.m o.m { i.x with lock := i.x.lock - b.fee } i.y b.x b.y b.tx
      b.ty b.qty b.held s' took added ∧
    TradeSides.Moved (sideAt i.m i.x) s' (i.x.long + i.x.short) b.qty b.qty took added ∧
    -- the taker gets at least a unit for each contract, and never more units than the loser gives
    b.qty.toNat ≤ added.toNat ∧ added.toNat ≤ took.toNat ∧
    b.fee.toNat = min (b.qty.toNat * i.t.mark.toNat / 10 ^ 6 * i.feeBps.toNat / 10 ^ 4)
      (i.x.lock.toNat * took.toNat / (i.x.long + i.x.short).toNat)
  loser : Moved i.p o.p i.x b.x o.x b.fee.toNat 0 b.tx.needsInitial
  taker : Moved i.q o.q i.y b.y o.y 0 b.fee.toNat true

theorem facts {i : Input} {o : Output} {b : Between} (fine : Fine i) (s : Steps i o b) : Facts i o b := by
  have held := TradeFill.worth_ok s.held.1
  have pos := UInt64.lt_iff_toNat_lt.mp s.held.2
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [z] at pos
  have one : (i.x.long = 0) ≠ (i.x.short = 0) := fun e => by
    have both : i.x.long = 0 ∧ i.x.short = 0 := by
      rcases fine.loser.oneSide with h | h
      · exact ⟨h, e ▸ h⟩
      · exact ⟨e.symm ▸ h, h⟩
    rw [both.1, both.2, UInt64.add_zero] at held
    have := held.trans (TakeoverPiece.worth_zero _ _)
    omega
  obtain ⟨q1, -⟩ := TakeoverPiece.taken_ok s.qty
  have need := TakeoverPiece.needed_ok s.need
  have le : b.qty.toNat ≤ b.held.toNat := by
    rcases need with e | ⟨_, -, -, -, h⟩
    · rw [e] at q1
      omega
    · omega
  have le' := UInt64.le_iff_toNat_le.mpr le
  obtain ⟨units, u1, had, fee⟩ := Takeover.feeFor_ok s.fee
  -- the fee is a part of the lock
  have sides : (sideAt i.m i.x).contracts.toNat ≤ (sideAt i.m i.x).units.toNat ∧ (sideAt i.m i.x).units ≤ MAX_RAW := by
    unfold sideAt
    split
    · exact ⟨fine.limits.long.1, fine.limits.long.2.1⟩
    · exact ⟨fine.limits.short.1, fine.limits.short.2.1⟩
  have part := UInt64.le_iff_toNat_le.mp fine.loser.part
  have hx := fine.loser.now.quiet
  have qx : Takeover.Quiet i.t.toTerms (sideAt i.m i.x).k i.m.pool
      (TradeReduces.asTrader { i.x with lock := i.x.lock - b.fee }) := ⟨hx.booked, hx.owed, hx.waits⟩
  have fill := s.fill
  obtain ⟨s', took, added, hand⟩ := hand (t := { i.t with feeBps := 0 })
    (x := { i.x with lock := i.x.lock - b.fee }) rfl one qx fine.taker.now.quiet s.sameSide held le' fill
  have some : 0 < b.qty := by
    simp only [TradeFill.fillTaker_eq, Scalar.eval_ok_bind] at fill
    obtain ⟨⟨_, ⟨_, _⟩, _, _⟩, h, -⟩ := fill
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, some, -⟩ := (TradeFill.fill_ok h).parts
    exact some
  have moved_ := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr sides.1) fine.loser.part held le' hand.moved
  have few : units = took := by
    by_cases e : b.qty = b.held
    · rw [ite_eq_left e] at u1
      rw [u1]
      exact (moved_.all (by rw [e]; exact held)).symm
    · rw [ite_eq_right e] at u1
      have h5 := hand.moved
      simp only [Impl.TradeSides.move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
        Prod.mk.injEq] at h5
      obtain ⟨_, -, _, c, -, -, -, -, -, -, -, rfl, -⟩ := h5
      rw [Scalar.eval_ite, decide_eq_false e] at c
      exact Except.ok.inj (u1.symm.trans c)
  subst few
  have fits : b.fee.toNat ≤ i.x.lock.toNat := by
    have : i.x.lock.toNat * units.toNat / (i.x.long + i.x.short).toNat ≤ i.x.lock.toNat :=
      Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm (i.x.long + i.x.short).toNat]
        exact Nat.mul_le_mul_left _ moved_.enough)
    omega
  have paid := sub_toNat fits
  -- what the taker gets
  have fewer : added.toNat ≤ units.toNat := by
    obtain ⟨_, _, _, same, h⟩ := TakeoverWorks.hand_works sides.1 sides.2 part held some le'
    have e := Except.ok.inj (hand.moved.symm.trans same)
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact h.fewer
  have more : b.qty.toNat ≤ added.toNat := by
    have h5 := hand.moved
    simp only [Impl.TradeSides.move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
      Prod.mk.injEq] at h5
    obtain ⟨_, c, _, -, -, -, -, -, -, -, -, -, rfl⟩ := h5
    rw [Scalar.eval_ite] at c
    split at c
    · rw [Except.ok.inj c]
      exact Nat.le_refl _
    · obtain ⟨d, -, e, -⟩ := mulDivFloor_exact c
      rw [e, Nat.le_div_iff_mul_le d]
      exact Nat.mul_le_mul_left _ sides.1
  obtain ⟨l1, l2, l3⟩ := s.loser
  obtain ⟨t1, t2, t3⟩ := s.taker
  have gets := (checkedAdd_exact s.gets).2.2
  have a1 := hand.loser.lock
  have a2 := hand.loser.freed
  have b1 := hand.taker.lock
  have b2 := hand.taker.freed
  dsimp only at a1 a2
  refine ⟨one, held, ⟨q1, le', some⟩, fits, ⟨s', units, added, hand, moved_, more, fewer, fee⟩, ?_, ?_⟩
  · exact moved (extra := 0) fine.p hand.loser.debt (by rw [hand.loser.cost]; rfl) (by omega) (by omega) l1 l2 l3
  · have := moved (away := 0) (extra := b.fee.toNat) fine.q (n := { b.ty with gets := b.gets }) hand.taker.debt
      (by dsimp only; rw [gets, hand.taker.cost]) (by dsimp only; omega) (by omega) t1 t2 t3
    rwa [show ({ b.ty with gets := b.gets } : Tally).needsInitial = true from hand.needs] at this

end Percolator.Core.Proofs.TakeoverMoney
