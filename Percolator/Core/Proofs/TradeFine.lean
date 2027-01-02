import Percolator.Core.Proofs.TradeSentence11
import Percolator.Core.Proofs.TradeAffordsParts

/-!
# A fill in a sane market leaves small margins

`small`: what `TradeAfter.MarketFine` asks of one fill, from the limits of the market before it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeFine

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf)
open Percolator.Core.Proofs.TradeEffects (Sound)
open Percolator.Core.Proofs.TradeSides (Moved partsNat)

/-- A margin of a position whose contracts are within the limits. -/
theorem margin_le {t : Impl.Settle.Terms} {s : Impl.Settle.Side} {qty factor bps : UInt64}
    (held : Proofs.Settle.contractsNat s qty factor ≤ s.contracts.toNat) (minimum : t.minMargin.toNat ≤ 10 ^ 17)
    (rate : bps.toNat ≤ 10000) (notional : s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (most : s.contracts.toNat ≤ 10 ^ 13) : Proofs.Settle.marginNat t s qty factor bps ≤ 2 ^ 57 := by
  have value : Proofs.Settle.contractsNat s qty factor * t.mark.toNat ≤ 10 ^ 23 :=
    Nat.le_trans (Nat.mul_le_mul_right _ held) notional
  have small : Proofs.Settle.contractsNat s qty factor ≤ 10 ^ 13 := Nat.le_trans held most
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have bpsDen : BPS_DEN.toNat = 10000 := by decide
  unfold Proofs.Settle.marginNat
  split
  · exact Nat.zero_le _
  generalize Proofs.Settle.contractsNat s qty factor = n at value small ⊢
  refine Nat.max_le.mpr ⟨by omega, ?_⟩
  have v : Proofs.Settle.ceilDiv (n * t.mark.toNat) POS_SCALE.toNat ≤ 10 ^ 17 := by
    rw [pos]
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have r : Proofs.Settle.ceilDiv (Proofs.Settle.ceilDiv (n * t.mark.toNat) POS_SCALE.toNat * bps.toNat)
      BPS_DEN.toNat ≤ 10 ^ 17 := by
    have := Nat.mul_le_mul v rate
    generalize Proofs.Settle.ceilDiv (n * t.mark.toNat) POS_SCALE.toNat * bps.toNat = w at this ⊢
    rw [bpsDen]
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  omega

/-- The two traders together are not more than their side. -/
def Pairs (m : Book) (a b : Position) : Prop :=
  partsNat m.long.factor a.long a.factor + partsNat m.long.factor b.long b.factor ≤
      m.long.contracts.toNat * PARTS.toNat ∧
    partsNat m.short.factor a.short a.factor + partsNat m.short.factor b.short b.factor ≤
      m.short.contracts.toNat * PARTS.toNat

/-- What a market's limits say of the numbers of a fill. -/
structure Within (t : Impl.TradeStep.Terms) (m : Book) : Prop where
  oi : m.long.contracts.toNat ≤ 10 ^ 13 ∧ m.short.contracts.toNat ≤ 10 ^ 13
  notional : max m.long.contracts.toNat m.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23
  minimum : t.minMargin.toNat ≤ 10 ^ 17
  rates : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000

theorem contracts_after {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (run : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (so : Sound m a b) (w : Within t m) :
    m'.long.contracts.toNat ≤ 10 ^ 13 ∧ m'.short.contracts.toNat ≤ 10 ^ 13 ∧
      max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
  have filled := Proofs.TradeFill.fill_ok run
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, long, short, hs, hl, -, -, -, -, -, -, -, -, -, -, cap,
    -, -, -, -, -, -, -, -, -, -, -, -, mL, mS⟩ := filled.parts
  obtain ⟨closes, opens, -, isCloses, isOpens, counted, -⟩ := Proofs.TradeEffects.moves run so
  by_cases nobody : m'.holdersLong = 0 ∧ m'.holdersShort = 0
  · rw [ite_eq_left nobody] at counted
    rw [counted.1, counted.2]
    simp
  rw [ite_eq_right nobody] at counted
  obtain ⟨longs, shorts⟩ := counted
  obtain ⟨sc, so_, whole⟩ := Proofs.TradeMoney.split_ok o.qty heldShort heldLong
  have eS : Proofs.TradeEffects.heldOf m.short a.short a.factor = heldShort.toNat :=
    (Proofs.TradeEffects.heldOf_ok so.within.2.1.written hs).symm
  have eL : Proofs.TradeEffects.heldOf m.long b.long b.factor = heldLong.toNat :=
    (Proofs.TradeEffects.heldOf_ok so.within.2.2.1.written hl).symm
  rw [eS, eL] at isCloses isOpens
  have opensIs : (Impl.TradeMoney.split o.qty heldShort heldLong).opens.toNat = opens := by omega
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have most : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := by decide
  rcases cap with none | ⟨-, -, c1, c2, value⟩
  · have z0 : opens = 0 := by
      rw [← opensIs, none]
      rfl
    refine ⟨by have := w.oi.1; omega, by have := w.oi.2; omega, Nat.le_trans (Nat.mul_le_mul_right _ ?_) w.notional⟩
    omega
  · have isL : m'.long.contracts = long.contracts := by
      rw [mL]
      exact ite_eq_right nobody
    have isS : m'.short.contracts = short.contracts := by
      rw [mS]
      exact ite_eq_right fun h => nobody ⟨h.2, h.1⟩
    rw [← isL] at c1 value
    rw [← isS] at c2 value
    have c1' := UInt64.le_iff_toNat_le.mp c1
    have c2' := UInt64.le_iff_toNat_le.mp c2
    refine ⟨by omega, by omega, ?_⟩
    generalize max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat = v at value ⊢
    simp only [Proofs.Settle.ceilDiv_eq] at value
    rw [pos, most] at value
    omega

/-- **A fill in a market within its limits leaves margins of at most 2^57.** -/
theorem small {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (run : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (so : Sound m a b) (pair : Pairs m a b)
    (w : Within t m) :
    (a'.mm.toNat ≤ 2 ^ 57 ∧ a'.im.toNat ≤ 2 ^ 57) ∧ b'.mm.toNat ≤ 2 ^ 57 ∧ b'.im.toNat ≤ 2 ^ 57 := by
  have filled := Proofs.TradeFill.fill_ok run
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, long, short, hs, hl, -, -, -, -, -, -, -, -, -, -,
    -, pa, pb, -, -, -, -, -, -, live, -⟩ := filled.parts
  obtain ⟨heldShort', heldLong', hs', hl', ⟨long', short', sold', bought', covered', shorted', movedL, movedS, rl, rs,
    ml, ms, ⟨al, as_, bl, bs⟩, -, -⟩, -, -⟩ := Proofs.TradeEffects.sides_moved run so
  obtain rfl : heldShort' = heldShort := Except.ok.inj (hs'.symm.trans hs)
  obtain rfl : heldLong' = heldLong := Except.ok.inj (hl'.symm.trans hl)
  have after := contracts_after run so w
  have splitS := Proofs.TradeEffects.split_parts o.qty heldShort' heldLong' true
  have splitL := Proofs.TradeEffects.split_parts o.qty heldShort' heldLong' false
  dsimp only at splitS splitL
  simp only [ite_true, Bool.false_eq_true, ite_false] at splitS splitL
  have isL : heldLong'.toNat = partsNat m.long.factor b.long b.factor / PARTS.toNat := by
    rw [Proofs.TradeEffects.heldOf_ok so.within.2.2.1.written hl,
      Proofs.TradeEffects.heldOf_parts m.long so.within.2.2.1.written]
  have isS : heldShort'.toNat = partsNat m.short.factor a.short a.factor / PARTS.toNat := by
    rw [Proofs.TradeEffects.heldOf_ok so.within.2.1.written hs,
      Proofs.TradeEffects.heldOf_parts m.short so.within.2.1.written]
  have z0 : (0 : UInt64).toNat = 0 := rfl
  -- nobody adds to a side that is put out
  have putOut {u off : UInt64} {f : UInt64} (add : u.toNat ≠ 0) (none_ : off.toNat = 0)
      (opened : u.toNat + (Impl.TradeMoney.split o.qty heldShort' heldLong').closes.toNat =
        off.toNat + (Impl.TradeMoney.split o.qty heldShort' heldLong').opens.toNat)
      (alive : (Impl.TradeMoney.split o.qty heldShort' heldLong').opens = 0 ∨ f ≠ 0) : f ≠ 0 := by
    refine alive.resolve_left fun n => ?_
    rw [n, z0] at opened
    omega
  have balance (buyer : Bool) : ((Impl.TradeMoney.split o.qty heldShort' heldLong').charged buyer).toNat +
        (Impl.TradeMoney.split o.qty heldShort' heldLong').closes.toNat =
      ((Impl.TradeMoney.split o.qty heldShort' heldLong').takenOff (!buyer)).toNat +
        (Impl.TradeMoney.split o.qty heldShort' heldLong').opens.toNat := by
    have c := Proofs.TradeMoney.split_ok o.qty heldShort' heldLong'
    dsimp only at c
    have := o.qty.toNat_lt
    have add : ((Impl.TradeMoney.split o.qty heldShort' heldLong').opens +
        (Impl.TradeMoney.split o.qty heldShort' heldLong').over).toNat =
          (Impl.TradeMoney.split o.qty heldShort' heldLong').opens.toNat +
            (Impl.TradeMoney.split o.qty heldShort' heldLong').over.toNat := Proofs.Settle.add_toNat (by omega)
    unfold Impl.TradeMoney.Split.charged Impl.TradeMoney.Split.takenOff
    cases buyer <;> cases (Impl.TradeMoney.split o.qty heldShort' heldLong').buyerTakes <;>
      simp [add] <;> omega
  have le {u v : UInt64} (h : u.toNat ≤ v.toNat) : u ≤ v := UInt64.le_iff_toNat_le.mpr h
  have onLong := Proofs.TradeAffords.after_move movedL isL (le splitL.2.1) (by have := pair.1; omega)
    (fun add none_ => putOut add none_ (balance true) (live.imp_right (·.1)))
  have onShort := Proofs.TradeAffords.after_move movedS isS (le splitS.2.1) pair.2
    (fun add none_ => putOut add none_ (balance false) (live.imp_right (·.2)))
  -- a side with a position on it has a holder
  have holder {n u v u' v' r : UInt64} (h : (recount n u v u' v').eval = .ok r) (some : u' ≠ 0 ∨ v' ≠ 0) :
      r ≠ 0 := by
    intro zero
    simp only [recount, Scalar.eval_ok_bind] at h
    obtain ⟨fewer, h1, h2⟩ := h
    have e := (checkedAdd_exact h2).2.2
    have c (q : UInt64) : (count q).toNat = if q = 0 then 0 else 1 := by unfold count; split <;> rfl
    have c1 := c u'
    have c2 := c v'
    have s1 : (count u' + count v').toNat = (count u').toNat + (count v').toNat :=
      Proofs.Settle.add_toNat (by split at c1 <;> split at c2 <;> omega)
    rw [zero, z0, s1] at e
    rcases some with h | h
    · rw [ite_eq_right h] at c1
      omega
    · rw [ite_eq_right h] at c2
      omega
  have size (u v : UInt64) (inL : u ≠ 0 → u.toNat ≤ long'.contracts.toNat * PARTS.toNat ∧ 0 < long'.factor.toNat)
      (inS : v ≠ 0 → v.toNat ≤ short'.contracts.toNat * PARTS.toNat ∧ 0 < short'.factor.toNat)
      (hl : u ≠ 0 → m'.holdersLong ≠ 0) (hs : v ≠ 0 → m'.holdersShort ≠ 0) (one : u = 0 ∨ v = 0) (bps : UInt64)
      (rate : bps.toNat ≤ 10000) :
      Proofs.Settle.Written (u + v) (Proofs.TradeFill.sideOf m' u v).factor ∧
        Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf m' u v) (u + v)
          (Proofs.TradeFill.sideOf m' u v).factor bps ≤ 2 ^ 57 := by
    have kept (side : Impl.Settle.Side) (mine other : UInt64) (some : mine ≠ 0) :
        (Proofs.TradeFill.closed side mine other).contracts = side.contracts ∧
          (Proofs.TradeFill.closed side mine other).factor = side.factor := by
      unfold Proofs.TradeFill.closed
      exact ⟨ite_eq_right fun h => some h.1, ite_eq_right some⟩
    have value (c : UInt64) (h : c.toNat ≤ max m'.long.contracts.toNat m'.short.contracts.toNat) :
        c.toNat * t.mark.toNat ≤ 10 ^ 23 := Nat.le_trans (Nat.mul_le_mul_right _ h) after.2.2
    have new := Proofs.TradeAffords.new_side (t := t) (m := m') (long := u) (short := v) one
      (fun h => by
        have k := kept long' _ m'.holdersShort (hl h)
        rw [ml, k.1, k.2]
        exact inL h)
      (fun h => by
        have k := kept short' _ m'.holdersLong (hs h)
        rw [ms, k.1, k.2]
        exact inS h)
      ⟨after.1, value _ (Nat.le_max_left ..)⟩ ⟨after.2.1, value _ (Nat.le_max_right ..)⟩
    exact ⟨new.2.2.1, margin_le new.2.2.2 w.minimum rate new.2.1 new.1⟩
  have one := Proofs.TradeEffects.one_side_after run so
  rw [al, as_, bl, bs] at one
  have bothL : bought' ≠ 0 ∨ sold' ≠ 0 → m'.holdersLong ≠ 0 := holder rl
  have bothS : covered' ≠ 0 ∨ shorted' ≠ 0 → m'.holdersShort ≠ 0 := holder rs
  have sizeA := size bought' covered' (fun h => ⟨by have := onLong.1; omega, onLong.2.2 h⟩)
    (fun h => ⟨by have := onShort.1; omega, onShort.2.1 h⟩) (fun h => bothL (.inl h)) (fun h => bothS (.inl h)) one.1
  have sizeB := size sold' shorted' (fun h => ⟨by have := onLong.1; omega, onLong.2.1 h⟩)
    (fun h => ⟨by have := onShort.1; omega, onShort.2.2 h⟩) (fun h => bothL (.inr h)) (fun h => bothS (.inr h)) one.2
  obtain rfl : bought = bought' := pa.size.1.symm.trans al
  obtain rfl : covered = covered' := pa.size.2.symm.trans as_
  obtain rfl : sold = sold' := pb.size.1.symm.trans bl
  obtain rfl : shorted = shorted' := pb.size.2.symm.trans bs
  have am := pa.mm (sizeA 0 (by decide)).1
  have ai := pa.im (sizeA 0 (by decide)).1
  have bm := pb.mm (sizeB 0 (by decide)).1
  have bi := pb.im (sizeB 0 (by decide)).1
  rw [am, ai, bm, bi]
  exact ⟨⟨(sizeA _ w.rates.1).2, (sizeA _ w.rates.2).2⟩, (sizeB _ w.rates.1).2, (sizeB _ w.rates.2).2⟩

end Percolator.Core.Proofs.TradeFine
