import Percolator.Core.Proofs.TakeoverDone
import Percolator.Core.Proofs.TradeSentences

/-! # From the records to the numbers of a takeover

What `Sane` and `UpToDate` say of the records is what the theorems about the calculation ask of its numbers. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf one_record)
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

theorem limits_of {m : Rec.Market} (ok : Limits m) : InLimits (termsOf m) (bookOf m) := by
  obtain ⟨-, oL, oS, -, -, -, -, -, -, -, value, ⟨-, order, -⟩, im, -, lend, minimum, -, price, -⟩ := ok
  simp only [UInt64.le_iff_toNat_le] at oL oS order im minimum price
  have e1 : MAX_OI.toNat = 10 ^ 13 := rfl
  have e2 : MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat = 10 ^ 23 := rfl
  have e3 : BPS_DEN.toNat = 10 ^ 4 := rfl
  have e4 : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  have e5 : MAX_PRICE.toNat = 10 ^ 12 := rfl
  have e6 : m.maxFrontBps.toUInt64.toNat = m.maxFrontBps.toNat := rfl
  have l := Nat.mul_le_mul_right m.markPrice.toNat (Nat.le_max_left m.oiLong.toNat m.oiShort.toNat)
  have s := Nat.mul_le_mul_right m.markPrice.toNat (Nat.le_max_right m.oiLong.toNat m.oiShort.toNat)
  rw [e2] at value
  refine ⟨⟨?_, ?_, ?_⟩, UInt64.le_iff_toNat_le.mpr order, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    dsimp only [termsOf, bookOf] <;> omega

/-- A position that is the only one of its portfolio in the market fits the contracts that the market counts. -/
private theorem fits_of {q f side oi : Nat} (pos : 0 < f)
    (left : (0 : Rat) ≤ (oi : Rat) - (q * side : Rat) / (f * Percolator.PARTS.toNat : Nat)) :
    q * side ≤ oi * (f * Percolator.PARTS.toNat) := by
  have parts : 0 < f * Percolator.PARTS.toNat := Nat.mul_pos pos (by decide)
  have le : (q * side : Rat) / (f * Percolator.PARTS.toNat : Nat) ≤ (oi : Rat) := by
    have := (Rat.le_iff_sub_nonneg _ _).mpr left
    exact this
  refine Nat.le_of_not_lt fun above => Rat.not_lt.mpr le ?_
  rw [Rat.lt_div_iff (Rat.natCast_pos.mpr parts), ← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_lt_natCast]
  exact above

/-- The numbers of one up to date position. -/
structure Numbers (t : Impl.TradeStep.Terms) (b : Book) (x : Position) : Prop where
  now : TakeoverPiece.UpToDate t b x
  oneSide : x.long = 0 ∨ x.short = 0
  fit : TradeWorks.Within (sideAt b x) (x.long + x.short) x.factor
  lock : x.lock ≤ x.mm

theorem numbers {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (isM : MarketOf c pid dex k) (up : UpToDate c p) :
    Numbers (termsOf (marketAt c k)) (bookOf (marketAt c k)) (read c p k) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have z : (0 : UInt64).toNat = 0 := rfl
  have nothing (s : Impl.Settle.Side) (t : Impl.Settle.Terms) (factor bps : UInt64) :
      Settle.marginNat t s 0 factor bps = 0 := by
    unfold Settle.marginNat
    rw [ite_eq_left rfl]
  unfold TradeDone.read
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, here⟩
  · rw [e]
    exact ⟨⟨⟨.inl rfl, .inl rfl, Nat.zero_le _, .inl rfl⟩, (nothing _ _ _ _).symm, (nothing _ _ _ _).symm⟩,
      .inl rfl, .inl rfl, UInt64.le_refl _⟩
  rw [e]
  dsimp only
  have sums := sane.1 [p] (by simp) (fun q hq => List.mem_singleton.mp hq ▸ is) k isM
  have mine : (positions c p).filter (·.market = k) = [l] := e
  simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, mine] at sums
  obtain ⟨-, -, wL, wS, owed, -⟩ := sums
  have rules := (sane.2.1 p is).2.2.2 l mem
  have flat := rules.2.2.2.1
  have empty := rules.2.2.2.2.1
  have factor := rules.2.2.2.2.2.1
  obtain ⟨gain, lock⟩ := up.2.1 l mem
  have settled := up.1 l mem
  rw [here] at gain settled
  have waits : l.posPnl = 0 ∨ Takeover.CannotPay (termsOf (marketAt c k)).toTerms (bookOf (marketAt c k)).pool := by
    refine Classical.or_iff_not_imp_left.mpr fun some => ?_
    unfold Takeover.CannotPay
    by_cases active : (marketAt c k).status = STATUS_ACTIVE
    · right
      rw [TradeBook.backing_toNat]
      refine Nat.lt_of_not_le fun enough => some (UInt64.toNat_inj.mp ?_)
      exact (ite_eq_right (fun c => c active) |>.trans (ite_eq_left enough)).symm.trans gain
    · exact .inl (beq_eq_false_iff_ne.mpr active)
  rcases flat with side | side | side
  · have raw := empty.mp side
    have zero := (sane.2.1 p is).1
    have x : (positionOf l).long = 0 ∧ (positionOf l).short = 0 := by
      unfold positionOf
      simp only [side, d.1, d.2.1, ite_false, and_self]
    have none_ : l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0 := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
      exact zero.2.2.2 j (List.mem_range.mp hj) (.inr side)
    have total : (positionOf l).long + (positionOf l).short = 0 := by
      rw [x.1, x.2]
      rfl
    refine ⟨⟨⟨.inl total, .inl total, owed, waits⟩, ?_, ?_⟩, .inl x.1, .inl total, lock⟩
    · rw [total]
      exact (congrArg UInt64.toNat none_.2.1).trans (nothing _ _ _ _).symm
    · rw [total]
      exact (congrArg UInt64.toNat none_.2.2).trans (nothing _ _ _ _).symm
  all_goals
    have some : l.qty ≠ 0 := fun h => by
      have := empty.mpr h
      rw [side] at this
      first | exact d.1 this.symm | exact d.2.1 this.symm
    have notFlat : l.side ≠ SIDE_FLAT := fun h => some (empty.mp h)
    obtain ⟨entry, hmm, him⟩ := settled notFlat
    have x : (positionOf l).long + (positionOf l).short = l.qty ∧
        ((positionOf l).long = 0 ∨ (positionOf l).short = 0) := by
      unfold positionOf
      simp only [side, d.2.2.1, d.2.2.2, ite_true, ite_false, UInt64.add_zero, UInt64.zero_add, true_and]
      first | exact .inr trivial | exact .inl trivial
    have at_ : sideAt (bookOf (marketAt c k)) (positionOf l) =
        ⟨index (marketAt c k) l.side, sideContracts l (marketAt c k), sideFactor l (marketAt c k)⟩ := by
      unfold sideAt positionOf bookOf index sideContracts sideFactor
      simp [side, d.2.2.1, some]
    obtain ⟨pos, -⟩ := factor notFlat
    have pos : 0 < l.factor.toNat := UInt64.lt_iff_toNat_lt.mp pos
    have fit : TradeWorks.Within (sideAt (bookOf (marketAt c k)) (positionOf l))
        ((positionOf l).long + (positionOf l).short) (positionOf l).factor := by
      refine .inr ⟨pos, ?_⟩
      rw [x.1, at_]
      dsimp only [positionOf]
      refine fits_of pos ?_
      unfold sideContracts sideFactor
      simp only [withoutHolder, mine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero,
        exactOn, sideFactor, side, d.2.2.1, d.2.2.2, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at wL wS
      simp only [side, d.2.2.1, beq_self_eq_true, ite_true, beq_iff_eq, ite_false]
      first | exact wL | exact wS
    have margin (bps : UInt64) : Settle.marginNat (termsOf (marketAt c k)).toTerms
        (sideAt (bookOf (marketAt c k)) (positionOf l)) ((positionOf l).long + (positionOf l).short)
        (positionOf l).factor bps = marginNeeded l (marketAt c k) bps := by
      rw [← PortfolioLegs.margin_same (slot := 0), x.1, at_]
      rfl
    refine ⟨⟨⟨.inr ?_, fit.written, owed, waits⟩, ?_, ?_⟩, x.2, fit, lock⟩
    · rw [at_]
      exact entry
    · rw [margin]
      exact hmm
    · rw [margin]
      exact him

end Percolator.Core.Proofs.TakeoverDone
