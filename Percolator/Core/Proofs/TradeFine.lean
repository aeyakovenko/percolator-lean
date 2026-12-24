import Percolator.Core.Proofs.TradeSentence11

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

/-- A margin of a position whose contracts are within the limits. -/
theorem margin_le {t : Impl.Settle.Terms} {s : Impl.Settle.Side} {units bps : UInt64}
    (_cut : s.contracts ≤ s.units) (within : units.toNat ≤ s.units.toNat) (minimum : t.minMargin.toNat ≤ 10 ^ 17)
    (rate : bps.toNat ≤ 10000) (notional : s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (most : s.contracts.toNat ≤ 10 ^ 13) : Proofs.Settle.marginNat t s units bps ≤ 2 ^ 57 := by
  have held : Proofs.Settle.contractsNat s units ≤ s.contracts.toNat := by
    unfold Proofs.Settle.contractsNat
    split
    · next uncut => exact Nat.le_trans within (UInt64.le_iff_toNat_le.mp uncut)
    · next cut_ =>
      have c : ¬ s.units.toNat ≤ s.contracts.toNat := mt UInt64.le_iff_toNat_le.mpr cut_
      have : units.toNat * s.contracts.toNat ≤ s.units.toNat * s.contracts.toNat := Nat.mul_le_mul_right _ within
      simp only [Proofs.Settle.ceilDiv_eq]
      refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
      rw [Nat.mul_succ]
      omega
  have value : Proofs.Settle.contractsNat s units * t.mark.toNat ≤ 10 ^ 23 :=
    Nat.le_trans (Nat.mul_le_mul_right _ held) notional
  have small : Proofs.Settle.contractsNat s units ≤ 10 ^ 13 := Nat.le_trans held most
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have bpsDen : BPS_DEN.toNat = 10000 := by decide
  unfold Proofs.Settle.marginNat
  dsimp only
  split
  · exact Nat.zero_le _
  generalize Proofs.Settle.contractsNat s units = n at value small ⊢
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
  have extra : (if s.units ≤ s.contracts then 0 else Proofs.Settle.ceilDiv n 2000000) ≤ 10 ^ 8 := by
    simp only [Proofs.Settle.ceilDiv_eq]
    split
    · omega
    · omega
  omega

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
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, -, -, -, -, -, cap,
    -, -, -, -, -, -, -, -⟩ := filled.parts
  obtain ⟨closes, opens, -, isCloses, isOpens, longs, shorts, -⟩ := Proofs.TradeEffects.moves run so
  obtain ⟨sc, so_, whole⟩ := Proofs.TradeMoney.split_ok o.qty heldShort heldLong
  have eS : Proofs.TradeEffects.heldOf m.short a.short = heldShort.toNat := hs.symm
  have eL : Proofs.TradeEffects.heldOf m.long b.long = heldLong.toNat := hl.symm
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
  · have c1' := UInt64.le_iff_toNat_le.mp c1
    have c2' := UInt64.le_iff_toNat_le.mp c2
    refine ⟨by omega, by omega, ?_⟩
    generalize max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat = v at value ⊢
    simp only [Proofs.Settle.ceilDiv_eq] at value
    rw [pos, most] at value
    omega

/-- **A fill in a market within its limits leaves margins of at most 2^57.** -/
theorem small {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (run : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (so : Sound m a b) (w : Within t m) :
    (a'.mm.toNat ≤ 2 ^ 57 ∧ a'.im.toNat ≤ 2 ^ 57) ∧ b'.mm.toNat ≤ 2 ^ 57 ∧ b'.im.toNat ≤ 2 ^ 57 := by
  have filled := Proofs.TradeFill.fill_ok run
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, -, -, -, -, -, -, -, -, -, -, -, -, -,
    pa, pb, -⟩ := filled.parts
  obtain ⟨⟨_, _, _, _, movedL⟩, _, _, _, _, movedS⟩ := Proofs.TradeEffects.sides_moved run so
  have counts := Proofs.TradeEffects.fill_counts run so
  have one := Proofs.TradeEffects.one_side_after run so
  have after := contracts_after run so w
  have within := so.within
  have sums : a'.long.toNat + b'.long.toNat ≤ m'.long.units.toNat ∧
      a'.short.toNat + b'.short.toNat ≤ m'.short.units.toNat := by
    have := counts.2.1
    have := counts.2.2
    omega
  have side (p : Position) (oneSide : p.long = 0 ∨ p.short = 0) (long : p.long.toNat ≤ m'.long.units.toNat)
      (short : p.short.toNat ≤ m'.short.units.toNat) (bps : UInt64) (rate : bps.toNat ≤ 10000) :
      Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf m' p.long p.short) (p.long + p.short) bps
        ≤ 2 ^ 57 := by
    have value (c : UInt64) (le : c.toNat ≤ max m'.long.contracts.toNat m'.short.contracts.toNat) :
        c.toNat * t.mark.toNat ≤ 10 ^ 23 := Nat.le_trans (Nat.mul_le_mul_right _ le) after.2.2
    by_cases zero : p.long = 0
    · have e : Proofs.TradeFill.sideOf m' p.long p.short =
          ⟨Impl.TradeFill.pick p.short m'.short.k 0, m'.short.contracts, m'.short.units⟩ := by
        unfold Proofs.TradeFill.sideOf
        simp only [zero, Proofs.TradeFill.pick_eq, ite_true]
      rw [e]
      refine margin_le movedS.less ?_ w.minimum rate (value _ (Nat.le_max_right ..)) after.2.1
      rw [zero, UInt64.zero_add]
      exact short
    · have z2 : p.short = 0 := oneSide.resolve_left zero
      have e : Proofs.TradeFill.sideOf m' p.long p.short = ⟨m'.long.k, m'.long.contracts, m'.long.units⟩ := by
        unfold Proofs.TradeFill.sideOf
        simp only [zero, Proofs.TradeFill.pick_eq, ite_false]
      rw [e]
      refine margin_le movedL.less ?_ w.minimum rate (value _ (Nat.le_max_left ..)) after.1
      rw [z2, UInt64.add_zero]
      exact long
  have ea := pa.units
  have eb := pb.units
  have am := pa.mm
  have ai := pa.im
  have bm := pb.mm
  have bi := pb.im
  rw [← ea.1, ← ea.2] at am ai
  rw [← eb.1, ← eb.2] at bm bi
  rw [am, ai, bm, bi]
  exact ⟨⟨side a' one.1 (by omega) (by omega) _ w.rates.1, side a' one.1 (by omega) (by omega) _ w.rates.2⟩,
    side b' one.2 (by omega) (by omega) _ w.rates.1, side b' one.2 (by omega) (by omega) _ w.rates.2⟩

end Percolator.Core.Proofs.TradeFine
