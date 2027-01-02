import Percolator.Core.Proofs.CreditSafe
import Percolator.Core.Proofs.TakeoverFill

/-! # Nobody is blocked

For a position that can be taken over, every allowed amount can be taken. -/
namespace Percolator.Core.Proofs.TakeoverRuns

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side contractsDown partsAt excess)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fill fillTaker pick topUp count)
open Percolator.Core.Proofs.TradeSides (partsNat)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.TradeBook Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill
open Percolator.Core.Proofs.Takeover Percolator.Core.Proofs.TakeoverPiece Percolator.Core.Proofs.TakeoverWorks
open Percolator.Core.Proofs.TakeoverFill
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader Contains bookBoth_works)

theorem loss_quiet {t : Impl.Settle.Terms} {k : UInt64} {p : Impl.Settle.Pool} {x : Impl.Settle.Trader}
    (q : Quiet t k p x) : lossOf k p x = 0 := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have b1 := p.owed.toNat_lt
  have b2 := x.unpaid.toNat_lt
  have none_ : accrued k x = 0 := by
    unfold accrued
    rcases q.booked with u | e
    · rw [u, z, Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
    · have still : movedBy k x.entryK x.factor = 0 := by
        rw [e]
        unfold movedBy
        simp
        omega
      rw [still, Int.mul_zero, Int.zero_ediv]
  unfold lossOf booked
  rw [none_]
  omega

/-- Nothing written is no parts. -/
theorem parts_nothing (side f : UInt64) : (partsAt side 0 f).eval = .ok 0 := by
  have g := greatest_toNat f 1
  have o : (1 : UInt64).toNat = 1 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨r, h⟩ := floor_works (a := 0) (b := side) (d := Impl.Settle.greatest f 1) (by omega)
    (by rw [z, Nat.zero_mul, Nat.zero_div]; decide)
  have : r = 0 := UInt64.toNat_inj.mp (by rw [(mulDivFloor_exact h).2.2.1, z, Nat.zero_mul, Nat.zero_div])
  unfold partsAt
  rw [h, this]

theorem down_nothing (side f : UInt64) : (contractsDown side 0 f).eval = .ok 0 := by
  simp only [contractsDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨0, parts_nothing _ _, rfl⟩

/-- Whoever has nothing and neither takes off nor adds leaves the side as it is. -/
theorem move_nothing (s : Side) (xf yf : UInt64) : (move s 0 xf 0 0 0 yf 0).eval = .ok (s, 0, 0) := by
  have off : (checkedMul 0 PARTS).eval = .ok 0 :=
    (checkedMul_eval_ok_iff ..).mpr ⟨by decide, rfl, by decide⟩
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨0, parts_nothing _ _, 0, off, 0, ?_, 0, parts_nothing _ _, 0, off, 0, add_zero_works _ _,
    s.contracts, ?_, rfl⟩
  · rw [Scalar.eval_ite]
    simp only [decide_true, ↓reduceIte]
    rfl
  · simpa using add_zero_works s.contracts _

/-- The initial margin is never below the maintenance margin. -/
theorem margin_order {t : Impl.Settle.Terms} {s : Side} {qty factor a b : UInt64} (h : a ≤ b) :
    marginNat t s qty factor a ≤ marginNat t s qty factor b := by
  rw [UInt64.le_iff_toNat_le] at h
  have mono {x y d : Nat} (hd : 0 < d) (h : x ≤ y) : ceilDiv x d ≤ ceilDiv y d :=
    ceilDiv_le hd hd (Nat.mul_le_mul_right d h)
  have := mono (d := BPS_DEN.toNat) (by decide)
    (Nat.mul_le_mul_left (ceilDiv (contractsNat s qty factor * t.mark.toNat) POS_SCALE.toNat) h)
  unfold marginNat
  split <;> omega

/-- A position's margin needs only the factor of its side. -/
theorem margin_at {t : Impl.Settle.Terms} {s side : Side} {qty bps : UInt64} (h : qty ≠ 0 → side.factor = s.factor) :
    marginNat t side qty side.factor bps = marginNat t s qty s.factor bps := by
  by_cases z : qty = 0
  · simp only [marginNat, z, ↓reduceIte]
  rw [h z]
  exact margin_side (h z)

theorem parts_le {s : Side} {qty factor : UInt64} (fit : Within s qty factor) :
    partsNat s.factor qty factor ≤ s.contracts.toNat * PARTS.toNat := by
  unfold partsNat
  rcases fit with rfl | ⟨pos, le⟩
  · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]
    exact Nat.zero_le _
  rw [Nat.max_eq_left (show 1 ≤ factor.toNat by omega)]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_left_comm factor.toNat]; exact le)

/-- What the hand-over gives to a taker `y'` who had nothing in this market, and leaves to the other one, `x'`. -/
structure Hands (t : Terms) (s : Side) (held qty : UInt64) (x x' y' : Position) (fx fy : UInt64) : Prop where
  small : (y'.mm.toNat ≤ 2 ^ 57 ∧ y'.im.toNat ≤ 2 ^ 57) ∧ x'.mm.toNat ≤ 2 ^ 57 ∧ x'.im.toNat ≤ 2 ^ 57
  im : y'.im.toNat ≤ marginNat t.toTerms s (x.long + x.short) x.factor t.imBps
  mm : y'.mm.toNat ≤ y'.im.toNat
  empty : fy.toNat + y'.lock.toNat = 0
  lock : fx.toNat + x'.lock.toNat = x.lock.toNat
  /-- What is left of the position, and its margin. -/
  rest : ∃ kept : UInt64,
    (qty ≠ held → kept.toNat + qty.toNat * PARTS.toNat = partsNat s.factor (x.long + x.short) x.factor) ∧
    x'.mm.toNat = marginNat t.toTerms s kept s.factor t.mmBps

theorem hand_over_works {t : Terms} {qty held k : UInt64} {m : Book} {x : Position} (limits : InLimits t m)
    (free : t.feeBps = 0) (one : (x.long = 0) ≠ (x.short = 0))
    (fit : Within (sideAt m x) (x.long + x.short) x.factor)
    (hx : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x))
    (h1 : (contractsDown (sideAt m x).factor (x.long + x.short) x.factor).eval = .ok held) (some : 0 < qty)
    (le : qty ≤ held)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + x.lock.toNat < 2 ^ 64)
    (holders : ((count x.long).toNat ≤ m.holdersLong.toNat ∧ m.holdersLong.toNat < 2 ^ 63) ∧
      (count x.short).toNat ≤ m.holdersShort.toNat ∧ m.holdersShort.toNat < 2 ^ 63)
    (legs : 1 ≤ m.openLegs.toNat ∧ m.openLegs.toNat < 2 ^ 63) :
    ∃ m' y' fy x' fx, (fillTaker (x.long != 0) t ⟨qty, 0⟩ 0 m ⟨0, 0, 0, k, 0, 0, 0, 0⟩
      x).eval = .ok (m', (y', ⟨0, fy, 0, 0, true⟩), (x', ⟨0, fx, 0, 0, false⟩)) ∧
      Hands t (sideAt m x) held qty x x' y' fx fy := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have eP : PARTS.toNat = 1000000 := rfl
  have adds : (qty != 0) = true := bne_iff_ne.mpr fun e => by
    rw [e] at some
    exact absurd some (by decide)
  have written : Written (x.long + x.short) x.factor := fit.written
  have quiet (j : UInt64) : Quiet t.toTerms j m.pool (asTrader ⟨0, 0, 0, k, 0, 0, 0, 0⟩) :=
    ⟨.inl rfl, .inl rfl, by dsimp only [asTrader]; rw [z]; exact Nat.zero_le _, .inl rfl⟩
  have few := move_few fit h1
  have le' := UInt64.le_iff_toNat_le.mp le
  have some' := UInt64.lt_iff_toNat_lt.mp some
  have isHeld := contractsDown_ok written h1
  have partsLe := parts_le fit
  -- a side on which something is held has a factor above 0
  have live : partsNat (sideAt m x).factor (x.long + x.short) x.factor ≠ 0 → 0 < (sideAt m x).factor.toNat :=
    fun h => Nat.pos_of_ne_zero fun e => h (by unfold partsNat; rw [e, Nat.mul_zero, Nat.zero_div])
  have factorPos : 0 < (sideAt m x).factor.toNat := by
    refine live fun e => ?_
    have none_ : (x.long + x.short).toNat * (sideAt m x).factor.toNat / (x.factor.toNat * PARTS.toNat) = 0 := by
      rcases written with u | pos
      · rw [u, z, Nat.zero_mul, Nat.zero_div]
      unfold partsNat at e
      rw [Nat.max_eq_left (show 1 ≤ x.factor.toNat by omega)] at e
      rw [← Nat.div_div_eq_div_mul, e, Nat.zero_div]
    omega
  have both : partsNat (sideAt m x).factor (x.long + x.short) x.factor + partsNat (sideAt m x).factor 0 0 ≤
      (sideAt m x).contracts.toNat * PARTS.toNat := by
    have : partsNat (sideAt m x).factor 0 0 = 0 := by unfold partsNat; rw [z, Nat.zero_mul, Nat.zero_div]
    omega
  have oi : (sideAt m x).contracts.toNat ≤ 10 ^ 13 ∧ (sideAt m x).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    unfold sideAt
    split
    · exact limits.long
    · exact limits.short
  obtain ⟨s', kept, got, hand⟩ := hand_works (yQty := 0) (yFactor := 0) oi.1 fit both h1 le
  have moved := TradeSides.move_ok (Nat.le_trans le' few) hand
  have factor' := moved.factor
  have contracts' : s'.contracts = (sideAt m x).contracts := by
    refine UInt64.toNat_inj.mp ?_
    have := moved.contracts
    omega
  have isGot : got.toNat = qty.toNat * PARTS.toNat := by
    have := moved.added
    have none_ : partsNat (sideAt m x).factor 0 0 = 0 := by unfold partsNat; rw [z, Nat.zero_mul, Nat.zero_div]
    omega
  have gotSome : got ≠ 0 := fun e => by
    rw [e, z, eP] at isGot
    omega
  have keptLe : kept.toNat ≤ partsNat (sideAt m x).factor (x.long + x.short) x.factor := by
    by_cases c : qty = held
    · rw [moved.all c, z]
      exact Nat.zero_le _
    · have := moved.rest c
      omega
  have keptSized : Sized s' kept := by
    by_cases c : kept = 0
    · exact .inl c
    refine .inr ⟨by rw [factor']; exact factorPos, ?_⟩
    rw [contracts']
    exact Nat.le_trans keptLe partsLe
  have gotSized : Sized s' got := by
    refine .inr ⟨by rw [factor']; exact factorPos, ?_⟩
    rw [contracts', isGot]
    exact Nat.mul_le_mul_right _ (Nat.le_trans le' few)
  have bound : s'.contracts.toNat ≤ 10 ^ 13 ∧ s'.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    rw [contracts']
    exact oi
  have qtyFew : qty.toNat ≤ 10 ^ 13 := Nat.le_trans le' (Nat.le_trans few oi.1)
  have value : qty.toNat * t.mark.toNat ≤ 10 ^ 23 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans le' few)) oi.2
  -- the taker's margin, on the side that he gets
  have takerIm {side : Side} (f : side.factor = s'.factor) :
      marginNat t.toTerms side got side.factor t.imBps ≤
        marginNat t.toTerms (sideAt m x) (x.long + x.short) x.factor t.imBps := by
    rw [margin_at (s := s') (fun _ => f)]
    exact taker_margin written h1 le factor' isGot
  have zero (n : UInt64) : (0 : UInt64) + n = n := UInt64.zero_add n
  by_cases l : x.long = 0
  · have sh : x.short ≠ 0 := fun e => one (by rw [l, e])
    have side : sideAt m x = m.short := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = false := by rw [l]; rfl
    have total : x.long + x.short = x.short := by rw [l, zero]
    rw [side] at hx factorPos factor' contracts'
    have h1' := h1
    have hand' := hand
    rw [side, total] at h1' hand'
    obtain ⟨e1, e2, e3, e4, e5⟩ := split_over some (.inr ⟨rfl, le⟩)
    have no : decide (held = 0) = false := decide_eq_false fun e => by
      rw [e, z] at le'
      omega
    rw [no] at e1 e2 e3 e4
    simp only [Bool.not_false] at e1 e2 e3 e4
    obtain ⟨p', a, b, dA, dB, h3, -⟩ := bookBoth_works (t := t) (kA := m.short.k) (kB := m.short.k) (p := m.pool)
      (a := asTrader x) (b := asTrader ⟨0, 0, 0, k, 0, 0, 0, 0⟩) limits.bps.2.2
      (by have := hx.owed; dsimp only [asTrader] at this ⊢; rw [z]; omega) written (.inl rfl)
      (by rw [loss_quiet hx, loss_quiet (quiet _)]; dsimp only [asTrader]; rw [z]; omega)
    obtain ⟨-, eb, ea, rfl, rfl⟩ := bookBoth_quiet hx (quiet _) h3
    have hl := holders.1.1
    rw [l] at hl
    have hs := holders.2.1
    obtain ⟨m', x', fx, y', fy, -, -, -, fS, ran, px, py, sx, sy⟩ := fill_free (o := ⟨qty, 0⟩) (m := m)
      (a := x) (b := ⟨0, 0, 0, k, 0, 0, 0, 0⟩) free rfl ⟨limits.bps.1, limits.bps.2.1⟩ limits.order limits.minimum
      limits.mark h1' (down_nothing _ _) some qtyFew value e5
      (by rw [pick_eq, pick_eq, ite_eq_left l, ite_eq_left rfl]; exact h3)
      (long := m.long) (sold := 0) (bought := 0)
      (by rw [e3, e4, l]; exact move_nothing _ _ _) (by rw [e1, e2]; exact hand')
      limits.long bound (.inl rfl) (.inl rfl) ⟨.inl rfl, keptSized⟩ ⟨.inl rfl, gotSized⟩
      (by simp only [l]; exact Nat.zero_le _) holders.1.2
      (by simpa [count, sh] using hs) holders.2.2
      (by simpa [count, sh, l] using legs.1) legs.2
    rw [e2, e4, adds, bne_self_eq_false] at ran
    have fS' : got ≠ 0 → m'.short.factor = s'.factor := fun e => fS (.inr e)
    have iy := py.im
    have my := py.mm
    have mx := px.mm
    have sideY : (sideOf m' 0 got).factor = m'.short.factor := by
      simp [sideOf, pick_eq, gotSome]
    have wy : Written (0 + got) (sideOf m' 0 got).factor :=
      .inr (by rw [sideY, fS' gotSome, factor']; exact factorPos)
    have sideX : kept ≠ 0 → (sideOf m' 0 kept).factor = m.short.factor := fun c => by
      have : (sideOf m' 0 kept).factor = m'.short.factor := by simp [sideOf, pick_eq, c]
      rw [this, fS (.inl c), factor']
    have wx : Written (0 + kept) (sideOf m' 0 kept).factor := by
      rw [zero]
      by_cases c : kept = 0
      · exact .inl c
      exact .inr (by rw [sideX c]; exact factorPos)
    have iy := iy wy
    have my := my wy
    have mx := mx wx
    rw [zero] at iy my mx
    rw [margin_at (s := m.short) sideX] at mx
    have ly := py.lock
    have fy' := py.freed
    have fx' := px.freed
    rw [ea] at ly fy'
    rw [eb] at fx'
    dsimp only [asTrader] at ly fy' fx'
    refine ⟨m', y', fy, x', fx, ?_, ⟨sy, sx⟩, ?_, ?_, ?_, fx', ⟨kept, moved.rest, ?_⟩⟩
    · simp only [fillTaker_eq, yes, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, ran, rfl⟩
    · rw [iy]
      exact takerIm (sideY.trans (fS' gotSome))
    · rw [iy, my]
      exact margin_order limits.order
    · rw [z] at fy'
      exact fy'
    · rw [side]
      exact mx
  · have sh : x.short = 0 := Classical.byContradiction fun e => one (by rw [eq_false l, eq_false e])
    have side : sideAt m x = m.long := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = true := bne_iff_ne.mpr l
    have total : x.long + x.short = x.long := by rw [sh, UInt64.add_zero]
    rw [side] at hx factorPos factor' contracts'
    have h1' := h1
    have hand' := hand
    rw [side, total] at h1' hand'
    obtain ⟨e1, e2, e3, e4, e5⟩ := split_over some (.inl ⟨rfl, le⟩)
    simp only [decide_true, Bool.not_true] at e1 e2 e3 e4
    obtain ⟨p', a, b, dA, dB, h3, -⟩ := bookBoth_works (t := t) (kA := m.short.k) (kB := m.long.k) (p := m.pool)
      (a := asTrader ⟨0, 0, 0, k, 0, 0, 0, 0⟩) (b := asTrader x) limits.bps.2.2
      (by have := hx.owed; dsimp only [asTrader] at this ⊢; rw [z]; omega) (.inl rfl) written
      (by rw [loss_quiet (quiet _), loss_quiet hx]; dsimp only [asTrader]; rw [z]; omega)
    obtain ⟨-, ea, eb, rfl, rfl⟩ := bookBoth_quiet (quiet _) hx h3
    have hl := holders.1.1
    have hs := holders.2.1
    rw [sh] at hs
    obtain ⟨m', y', fy, x', fx, -, -, fL, -, ran, py, px, sy, sx⟩ := fill_free (o := ⟨qty, 0⟩) (m := m)
      (a := ⟨0, 0, 0, k, 0, 0, 0, 0⟩) (b := x) free rfl ⟨limits.bps.1, limits.bps.2.1⟩ limits.order limits.minimum
      limits.mark (down_nothing _ _) h1' some qtyFew value e5
      (by rw [pick_eq, pick_eq, ite_eq_left rfl, ite_eq_right l]; exact h3)
      (short := m.short) (covered := 0) (shorted := 0)
      (by rw [e1, e2]; exact hand') (by rw [e3, e4, sh]; exact move_nothing _ _ _)
      bound limits.short (.inr rfl) (.inr rfl) ⟨gotSized, .inl rfl⟩ ⟨keptSized, .inl rfl⟩
      (by simpa [count, l] using hl) holders.1.2
      (by simp only [sh]; exact Nat.zero_le _) holders.2.2
      (by simpa [count, sh, l] using legs.1) legs.2
    rw [e2, e4, adds, bne_self_eq_false] at ran
    have fL' : got ≠ 0 → m'.long.factor = s'.factor := fun e => fL (.inl e)
    have iy := py.im
    have my := py.mm
    have mx := px.mm
    have sideY : (sideOf m' got 0).factor = m'.long.factor := by
      simp [sideOf, pick_eq, gotSome]
    have wy : Written (got + 0) (sideOf m' got 0).factor :=
      .inr (by rw [sideY, fL' gotSome, factor']; exact factorPos)
    have sideX : kept ≠ 0 → (sideOf m' kept 0).factor = m.long.factor := fun c => by
      have : (sideOf m' kept 0).factor = m'.long.factor := by simp [sideOf, pick_eq, c]
      rw [this, fL (.inr c), factor']
    have wx : Written (kept + 0) (sideOf m' kept 0).factor := by
      rw [UInt64.add_zero]
      by_cases c : kept = 0
      · exact .inl c
      exact .inr (by rw [sideX c]; exact factorPos)
    have iy := iy wy
    have my := my wy
    have mx := mx wx
    rw [UInt64.add_zero] at iy my mx
    rw [margin_at (s := m.long) sideX] at mx
    have ly := py.lock
    have fy' := py.freed
    have fx' := px.freed
    rw [ea] at ly fy'
    rw [eb] at fx'
    dsimp only [asTrader] at ly fy' fx'
    refine ⟨m', y', fy, x', fx, ?_, ⟨sy, sx⟩, ?_, ?_, ?_, fx', ⟨kept, moved.rest, ?_⟩⟩
    · simp only [fillTaker_eq, yes, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨_, ran, rfl⟩
    · rw [iy]
      exact takerIm (sideY.trans (fL' gotSome))
    · rw [iy, my]
      exact margin_order limits.order
    · rw [z] at fy'
      exact fy'
    · rw [side]
      exact mx

/-! ### The purses -/

/-- A purse after a fill that cost nothing and settled nothing. -/
theorem purse_free {p : Purse} {x y : Position} {freed gets : UInt64} {adds : Bool}
    (fresh : p.sum = ⟨0, 0, 0, 0, false⟩)
    (parts : x.lock.toNat ≤ p.locked.toNat ∧ x.mm.toNat ≤ p.allMm.toNat ∧ x.im.toNat ≤ p.allIm.toNat)
    (sums : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62) (small : y.mm.toNat ≤ 2 ^ 57 ∧ y.im.toNat ≤ 2 ^ 57)
    (money : p.free.toNat + p.locked.toNat + freed.toNat + gets.toNat + y.lock.toNat < 2 ^ 64 + x.lock.toNat) :
    ∃ p1 p2, (p.add x y ⟨0, freed, gets, 0, adds⟩).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      p2.free.toNat = p.free.toNat + freed.toNat + gets.toNat ∧
      p2.locked.toNat + x.lock.toNat = p.locked.toNat + y.lock.toNat ∧
      p2.allMm.toNat + x.mm.toNat = p.allMm.toNat + y.mm.toNat ∧
      p2.allIm.toNat + x.im.toNat = p.allIm.toNat + y.im.toNat := by
  obtain ⟨c1, c2, c3⟩ := parts
  have z : (0 : UInt64).toNat = 0 := rfl
  have s1 := sub_toNat c1
  have s2 := sub_toNat c2
  have s3 := sub_toNat c3
  have a1 := add_toNat (a := p.locked - x.lock) (b := y.lock) (by omega)
  have a2 := add_toNat (a := p.allMm - x.mm) (b := y.mm) (by omega)
  have a3 := add_toNat (a := p.allIm - x.im) (b := y.im) (by omega)
  have a4 := add_toNat (a := p.free) (b := freed) (by omega)
  have a5 := add_toNat (a := p.free + freed) (b := gets) (by omega)
  have b2 := freed.toNat_lt
  have b3 := gets.toNat_lt
  refine ⟨⟨p.free, p.locked - x.lock + y.lock, p.allMm - x.mm + y.mm, p.allIm - x.im + y.im,
    ⟨0, freed, gets, 0, adds⟩⟩, ⟨p.free + freed + gets, p.locked - x.lock + y.lock, p.allMm - x.mm + y.mm,
    p.allIm - x.im + y.im, ⟨0, freed, gets, 0, adds⟩⟩, ?_, ?_, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩
  · have zero (n : UInt64) (e : UInt64) : (checkedAdd 0 n e).eval = .ok n := by
      have := add_works (a := 0) (b := n) (by have := n.toNat_lt; omega) e
      rwa [UInt64.zero_add] at this
    simp only [Purse.add, fresh, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Bool.false_or]
    exact ⟨_, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _, zero _ _, _, zero _ _,
      _, zero _ _, _, zero _ _, rfl⟩
  · have less (a e : UInt64) : (checkedSub a 0 e).eval = .ok a := by
      have := sub_works (a := a) (b := 0) (by omega) e
      rwa [UInt64.sub_zero] at this
    simp only [Purse.settled, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, less _ _, _, add_works (by omega) _, _, add_works (by omega) _, _, less _ _, rfl⟩

theorem smallest_some {t : Terms} {feeBps smallest : UInt64} {s : Side}
    (h : (smallestPiece t feeBps s).eval = .ok smallest) : 1 ≤ smallest.toNat := by
  simp only [smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨_, -, _, -, _, -, rfl⟩ := h
  split
  · decide
  · rw [greatest_toNat]
    exact Nat.le_max_left _ _

/-- After a fill that books no debt, the credit of any gain can be computed. -/
theorem credit_runs {t : Terms} {o : Order} {slot : UInt64} {buys : Bool} {m m' : Book} {x y x' y' : Position}
    {fx fy gx px gy py : UInt64} {ax ay : Bool}
    (h : (fillTaker buys t o slot m x y).eval = .ok (m', (x', ⟨0, fx, gx, px, ax⟩), (y', ⟨0, fy, gy, py, ay⟩)))
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + x.lock.toNat + y.lock.toNat < 2 ^ 64) (u : UInt64)
    (wx : Written (x.long + x.short) x.factor) (wy : Written (y.long + y.short) y.factor) :
    ∃ credit, (Impl.Settle.credit t.toTerms m'.pool u).eval = .ok credit := by
  have z : (0 : UInt64).toNat = 0 := rfl
  simp only [fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨m1, a, b⟩, h, rfl, h2, h3⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, book, -⟩ := (fill_ok h).parts
  have none_ : a.2.debt = 0 ∧ b.2.debt = 0 := by
    cases buys <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 h3 <;> subst h2 <;> subst h3 <;> exact ⟨rfl, rfl⟩
  have wa : Written (asTrader (if buys then x else y)).qty (asTrader (if buys then x else y)).factor := by
    cases buys
    · exact wy
    · exact wx
  have wb : Written (asTrader (if buys then y else x)).qty (asTrader (if buys then y else x)).factor := by
    cases buys
    · exact wx
    · exact wy
  obtain ⟨c, hc, -⟩ := CreditSafe.credit_after wa wb book (by
    rw [none_.1, none_.2, z]
    cases buys <;> simp only [asTrader, Bool.false_eq_true, ↓reduceIte] <;> omega) u
  exact ⟨c, hc⟩

/-- **Nobody is blocked.** If a position can be taken over (`can`) and is worth at least one contract, then asking for
    an amount that `taken` accepts succeeds, whatever the size of the position, if after a piece what is still needed
    is smaller by at least the piece. Everything needed is always accepted (`taken_all`). The taker `q` has nothing in
    this market yet, full locks elsewhere, and money for the initial margin that the whole position needs now. His
    credit is not needed. -/
theorem nobody_is_blocked {t : Terms} {feeBps asks gains other k : UInt64} {m : Book} {x : Position} {p q : Purse}
    (limits : InLimits t m) (mark : 0 < t.mark) (rate : feeBps.toNat ≤ 10 ^ 4)
    (one : (x.long = 0) ≠ (x.short = 0)) (fit : Within (sideAt m x) (x.long + x.short) x.factor)
    (hx : UpToDate t m x) (px : Contains p x)
    (contract : 0 < (x.long + x.short).toNat * (sideAt m x).factor.toNat / (x.factor.toNat * PARTS.toNat))
    (can : (Impl.Takeover.allowed p x gains).eval = .ok true)
    (fair : let s : Side := ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩
      ∀ held size smallest need, (contractsDown s.factor (x.long + x.short) x.factor).eval = .ok held →
        (Impl.Settle.contractsOf s (x.long + x.short) x.factor).eval = .ok size →
        (smallestPiece t feeBps s).eval = .ok smallest →
        (needed t feeBps s held (x.mm - x.lock) smallest).eval = .ok need →
        ∃ qty, (taken held asks need smallest).eval = .ok qty ∧ (qty = need ∨
          ∀ fee kept mm still : UInt64, (feeFor t feeBps size x.lock qty).eval = .ok fee →
            kept.toNat + qty.toNat * PARTS.toNat = partsNat s.factor (x.long + x.short) x.factor →
            mm.toNat = marginNat t.toTerms s kept s.factor t.mmBps →
            (needed t feeBps s (held - qty) (excess mm (x.lock - fee)) smallest).eval = .ok still →
            still ≤ need - qty))
    (fresh : q.sum = ⟨0, 0, 0, 0, false⟩) (full : q.locked = q.allMm)
    (sums : q.allMm.toNat ≤ q.allIm.toNat ∧ q.allIm.toNat ≤ 2 ^ 62)
    (afford : q.allIm.toNat + x.im.toNat ≤ q.free.toNat + q.locked.toNat)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64)
    (holders : ((count x.long).toNat ≤ m.holdersLong.toNat ∧ m.holdersLong.toNat < 2 ^ 63) ∧
      (count x.short).toNat ≤ m.holdersShort.toNat ∧ m.holdersShort.toNat < 2 ^ 63)
    (legs : 1 ≤ m.openLegs.toNat ∧ m.openLegs.toNat < 2 ^ 63) :
    ∃ r, (takeOver t feeBps asks gains true other m x ⟨0, 0, 0, k, 0, 0, 0, 0⟩ p q).eval = .ok r := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have oi : (sideAt m x).contracts.toNat ≤ 10 ^ 13 ∧ (sideAt m x).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    unfold sideAt
    split
    · exact limits.long
    · exact limits.short
  have side : (⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.factor m.short.factor⟩ : Side) =
      ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩ := by
    unfold sideAt
    simp only [pick_eq]
    by_cases c : x.long = 0 <;> simp [c]
  have written : Written (x.long + x.short) x.factor := fit.written
  obtain ⟨held, h2⟩ : ∃ held, (contractsDown (sideAt m x).factor (x.long + x.short) x.factor).eval = .ok held := by
    have le := parts_le fit
    have g := greatest_toNat x.factor 1
    have o : (1 : UInt64).toNat = 1 := rfl
    have e : partsNat (sideAt m x).factor (x.long + x.short) x.factor =
        (x.long + x.short).toNat * (sideAt m x).factor.toNat / (Impl.Settle.greatest x.factor 1).toNat := by
      unfold partsNat
      rw [g, o]
    have whole : (sideAt m x).contracts.toNat * PARTS.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ oi.1) (by decide)
    obtain ⟨r, hr⟩ := floor_works (a := x.long + x.short) (b := (sideAt m x).factor)
      (d := Impl.Settle.greatest x.factor 1) (by omega) (Nat.lt_of_le_of_lt (e ▸ le) whole)
    refine ⟨r / PARTS, ?_⟩
    simp only [contractsDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨r, hr, rfl⟩
  have w := contractsDown_ok written h2
  have few := move_few fit h2
  have h2' : (contractsDown (pick x.long m.long.factor m.short.factor) (x.long + x.short) x.factor).eval =
      .ok held := by
    have e : pick x.long m.long.factor m.short.factor = (sideAt m x).factor := congrArg Side.factor side
    rw [e]
    exact h2
  -- his margin is a small number
  have mmSmall : x.mm.toNat ≤ 2 ^ 57 := by
    obtain ⟨y, g, b, -⟩ := setMargins_works (t := t.toTerms) (s := sideAt m x)
      (x := ⟨0, x.long + x.short, x.factor, 0, 0, 0, 0⟩) ⟨limits.bps.1, limits.bps.2.1⟩ limits.minimum oi.1 oi.2
      written (by
        dsimp only
        unfold contractsNat
        rcases fit with u | ⟨pos, le⟩
        · rw [u, z, Nat.zero_mul]
          simp [Percolator.Core.Impl.ceilDiv]
        exact TakeoverHelps.ceil_le (Nat.mul_pos pos (by decide)) le)
    rw [hx.mm, ← (setMargins_ok written g).2.1]
    exact b
  have short : x.lock.toNat < x.mm.toNat := by
    simp only [Impl.Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at can
    obtain ⟨_, -, _, -, _, -, can⟩ := can
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at can
    exact can.1
  have lack := sub_toNat (Nat.le_of_lt short)
  obtain ⟨smallest, h3⟩ := smallestPiece_works (t := t) (feeBps := feeBps)
    (s := ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩) limits.mark
  obtain ⟨need, h4⟩ := needed_works (t := t) (feeBps := feeBps) (held := held) (short := x.mm - x.lock)
    (smallest := smallest) (s := ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩) limits.mark (by omega)
  have inside : (x.long + x.short).toNat * (sideAt m x).factor.toNat ≤
      (sideAt m x).contracts.toNat * (x.factor.toNat * PARTS.toNat) := by
    rcases fit with u | ⟨-, le⟩
    · rw [u, z, Nat.zero_mul]
      exact Nat.zero_le _
    · exact le
  obtain ⟨size, hz⟩ := size_works (s := ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩) written inside oi.1
  have hSize : held.toNat ≤ size.toNat := by
    rw [w, Settle.contractsOf_ok written hz]
    exact Takeover.floor_le_ceil _ _
  obtain ⟨qty, h5, still_⟩ := fair held size smallest need h2 hz h3 h4
  have heldPos : 0 < held := UInt64.lt_iff_toNat_lt.mpr (by rw [z, w]; exact contract)
  have needLe : need ≤ held := by
    rw [UInt64.le_iff_toNat_le]
    rcases needed_ok h4 with rfl | ⟨_, -, -, -, b⟩ <;> omega
  have needPos : 0 < need := by
    rcases needed_ok h4 with rfl | ⟨_, -, -, b, c⟩
    · exact heldPos
    · have := smallest_some h3
      rw [UInt64.lt_iff_toNat_lt, z]
      omega
  obtain ⟨most, which⟩ := taken_ok h5
  have most : qty.toNat ≤ need.toNat := most ▸ Nat.min_le_right _ _
  have le : qty ≤ held := UInt64.le_iff_toNat_le.mpr (Nat.le_trans most (UInt64.le_iff_toNat_le.mp needLe))
  have qtyPos : 0 < qty := by
    rcases which with rfl | ⟨b, -⟩
    · exact needPos
    · have := smallest_some h3
      rw [UInt64.lt_iff_toNat_lt, z]
      omega
  -- the fee
  have le' := UInt64.le_iff_toNat_le.mp le
  obtain ⟨fee, h6⟩ := feeFor_works (t := t) (feeBps := feeBps) (lock := x.lock) (held := size) (qty := qty) rate
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans le' few)) oi.2)
    (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp heldPos) hSize) (Nat.le_trans le' hSize)
  have both : partsNat (sideAt m x).factor (x.long + x.short) x.factor + partsNat (sideAt m x).factor 0 0 ≤
      (sideAt m x).contracts.toNat * PARTS.toNat := by
    have : partsNat (sideAt m x).factor 0 0 = 0 := by unfold partsNat; rw [z, Nat.zero_mul, Nat.zero_div]
    have := parts_le fit
    omega
  obtain ⟨s', kept, got, h7⟩ := hand_works (yQty := 0) (yFactor := 0) oi.1 fit both h2 le
  obtain ⟨-, fits, -⟩ := piece_ok (s := sideAt m x) written h2 few (Nat.le_trans few oi.1)
    ⟨UInt64.lt_iff_toNat_lt.mp mark, limits.mark⟩ limits.bps.1 hx.mm short h3 h4 h5 hSize h6 h7
  have paid := sub_toNat fits
  -- the hand-over
  obtain ⟨pl, pm, pi⟩ := px.parts
  obtain ⟨m', y', fy, x', fx, h8, sm, im, mm, empty, lock, rest⟩ := hand_over_works (t := { t with feeBps := 0 })
    (k := k)
    (x := { x with lock := x.lock - fee }) ⟨limits.bps, limits.order, limits.minimum, limits.mark, limits.long,
    limits.short⟩ rfl one fit ⟨hx.quiet.booked, hx.quiet.written, hx.quiet.owed, hx.quiet.waits⟩ h2 qtyPos le
    (by dsimp only; omega) holders legs
  dsimp only at lock im
  have im : y'.im.toNat ≤ x.im.toNat := by
    rw [hx.im]
    exact im
  -- what is still needed after the piece
  have xmm := sm.2.1
  obtain ⟨still, h12⟩ := needed_works (t := t) (feeBps := feeBps) (held := held - qty)
    (short := excess x'.mm (x.lock - fee)) (smallest := smallest)
    (s := ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩) limits.mark (by rw [excess_toNat]; omega)
  have less : (decide (qty = need) || decide (still ≤ need - qty)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    by_cases all : qty = need
    · exact .inl all
    have notHeld : qty ≠ held := fun e => all (UInt64.toNat_inj.mp (by
      have := UInt64.le_iff_toNat_le.mp needLe
      have e' := congrArg UInt64.toNat e
      omega))
    obtain ⟨kept', isKept, isMm⟩ := rest
    exact .inr ((still_.resolve_left all) fee kept' x'.mm still h6 (isKept notHeld) isMm h12)
  -- both purses
  obtain ⟨p1, p2, a1, a2, -⟩ := purse_free (p := p) (x := x) (y := x') (freed := fx) (gets := 0) (adds := false)
    px.fresh px.parts px.sums sm.2 (by rw [z]; omega)
  obtain ⟨q1, q2, b1, b2, f, l, am, ai⟩ := purse_free (p := q) (x := ⟨0, 0, 0, k, 0, 0, 0, 0⟩) (y := y') (freed := fy)
    (gets := fee) (adds := true) fresh ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ ⟨by omega, sums.2⟩ sm.1
    (by dsimp only; rw [z]; omega)
  dsimp only at l am ai
  rw [z] at l am ai
  have fullNat := congrArg UInt64.toNat full
  have h11 : ∃ credit, (Impl.Settle.credit t.toTerms m'.pool (topUp q2 y').2.unpaid).eval = .ok credit :=
    credit_runs h8 (by dsimp only; rw [z]; omega) _ (.inl rfl) written
  obtain ⟨credit, h11⟩ := h11
  have h9 : (canCarry (topUp q2 y').1 (Impl.Settle.plus other credit)).eval = .ok () := by
    have o1 := sub_toNat (a := y'.mm) (b := y'.lock) (by omega)
    have o2 := least_toNat (y'.mm - y'.lock) q2.free
    have o3 := sub_toNat (a := q2.free) (b := Impl.Settle.least (y'.mm - y'.lock) q2.free) (by omega)
    have o4 := add_toNat (a := q2.locked) (b := Impl.Settle.least (y'.mm - y'.lock) q2.free) (by omega)
    refine canCarry_iff.mpr ⟨by dsimp only [topUp]; omega, UInt64.toNat_inj.mp ?_, ?_⟩
    · dsimp only [topUp]
      omega
    · dsimp only [topUp]
      omega
  have h10 := add_works (a := 0) (b := fee) (by rw [z]; have := fee.toNat_lt; omega)
  rw [UInt64.zero_add] at h10
  simp only [takeOver, side, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  exact ⟨_, (), trivial, true, can, (), rfl, (), by simp, held, h2', (), decide_eq_true heldPos, smallest, h3, need,
    h4, qty,
    h5, size, hz, fee, h6, _, h8, still, h12, (), less, fee, h10 _, p1, a1, p2, a2, q1, b1, q2, b2, credit, h11, (), h9, rfl⟩

end Percolator.Core.Proofs.TakeoverRuns
