import Percolator.Core.Proofs.TradePositions

/-!
# A trader who stays on their side keeps the fraction of their position (on the calculation)

Positions move by the quantity in whole contracts (`TradePositions`). Here: what is written for someone who is long
before and after, or short before and after, is the exact size at the side's factor with the quantity added or taken
off. -/
namespace Percolator.Core.Proofs.TradeEffects

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeSides (Moved move_ok partsNat)
open Percolator.Core.Proofs.TradeFill (Filled Placed fill_ok closed sideOf pick_eq)
open Percolator.Core.Proofs.TradeWorks (Within move_few)

/-- A trader who stays on their side: what is written for them is their size at that side's factor, rounded down to a
    millionth, with the quantity added or taken off. -/
structure Stayed (side : Side) (x y : UInt64) (factor factor' : UInt64) (added removed : Nat) : Prop where
  size : y.toNat + removed * PARTS.toNat = partsNat side.factor x factor + added * PARTS.toNat
  factor : factor' = side.factor
  live : 0 < side.factor.toNat

theorem stays {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (0 < position m a → 0 < position m' a' → a.short = 0 ∧ a'.short = 0 ∧
      Stayed m.long a.long a'.long a.factor a'.factor o.qty.toNat 0) ∧
    (position m a < 0 → position m' a' < 0 → a.long = 0 ∧ a'.long = 0 ∧
      Stayed m.short a.short a'.short a.factor a'.factor 0 o.qty.toNat) ∧
    (0 < position m b → 0 < position m' b' → b.short = 0 ∧ b'.short = 0 ∧
      Stayed m.long b.long b'.long b.factor b'.factor 0 o.qty.toNat) ∧
    (position m b < 0 → position m' b' < 0 → b.long = 0 ∧ b'.long = 0 ∧
      Stayed m.short b.short b'.short b.factor b'.factor o.qty.toNat 0) := by
  obtain ⟨-, -, -, -, -, -, movesA, movesB⟩ := moves h sound
  have one := one_side_after h sound
  obtain ⟨heldShort, heldLong, -, -, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, rl, rs, mL, mS,
    ⟨as, ass, bs, bss⟩, fa, fb⟩, shortIs, longIs⟩ := sides_moved h sound
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have eP : PARTS.toNat = 1000000 := rfl
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have pos : 0 < o.qty.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, q, -⟩ := (fill_ok h).parts
    exact UInt64.lt_iff_toNat_lt.mp q
  have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
  have noParts (f g : UInt64) : partsNat f 0 g = 0 := by simp [partsNat]
  have factorPos {s : Side} {q f : UInt64} (p : 0 < heldOf s q f) : 0 < s.factor.toNat ∧ q ≠ 0 := by
    refine ⟨Nat.pos_of_ne_zero fun z => ?_, fun z => ?_⟩
    · simp [heldOf, z] at p
    · rw [z, heldOf_zero] at p
      exact Nat.lt_irrefl 0 p
  have keepL (some : bought ≠ 0 ∨ sold ≠ 0) : m'.long.factor = m.long.factor := by
    rw [mL]
    change (if m'.holdersLong = 0 then FACTOR_ONE else long.factor) = _
    rw [ite_eq_right (recount_some rl some), movedL.factor]
  have keepS (some : covered ≠ 0 ∨ shorted ≠ 0) : m'.short.factor = m.short.factor := by
    rw [mS]
    change (if m'.holdersShort = 0 then FACTOR_ONE else short.factor) = _
    rw [ite_eq_right (recount_some rs some), movedS.factor]
  have onLong (y : Position) (u v : UInt64) (f : y.factor = (sideOf m' u v).factor) (n : u ≠ 0) :
      y.factor = m'.long.factor := by
    rw [f]
    simp [sideOf, pick_eq, n]
  have onShort (y : Position) (u v : UInt64) (f : y.factor = (sideOf m' u v).factor) (z : u = 0) (n : v ≠ 0) :
      y.factor = m'.short.factor := by
    rw [f]
    simp [sideOf, pick_eq, z, n]
  refine ⟨fun before _ => ?_, fun before after => ?_, fun before after => ?_, fun before _ => ?_⟩
  · unfold position at before
    have held : 0 < heldOf m.long a.long a.factor := by omega
    obtain ⟨live, some⟩ := factorPos held
    have flat : a.short = 0 := sound.oneSide.1.resolve_left some
    rw [flat, heldOf_zero] at shortIs
    have off : (split o.qty heldShort heldLong).takenOff true = 0 := zero _ (by omega)
    have gone : covered = 0 := movedS.all (off.trans (zero _ shortIs).symm)
    have size : bought.toNat = partsNat m.long.factor a.long a.factor + o.qty.toNat * PARTS.toNat := by
      rw [movedL.added, show ((split o.qty heldShort heldLong).charged true).toNat = o.qty.toNat by
        rw [off, z0] at bt
        omega]
    have some' : bought ≠ 0 := fun z => by
      rw [z, z0] at size
      rw [eP] at size
      omega
    refine ⟨flat, ass.trans gone, ⟨by rw [as]; omega, ?_, live⟩⟩
    rw [onLong a' _ _ fa some', keepL (.inl some')]
  · rw [movesA] at after
    unfold position at before after
    have held : 0 < heldOf m.short a.short a.factor := by omega
    obtain ⟨live, some⟩ := factorPos held
    have flat : a.long = 0 := sound.oneSide.1.resolve_right some
    rw [flat, heldOf_zero] at before after
    have none : ((split o.qty heldShort heldLong).charged true).toNat = 0 := Classical.byContradiction fun c => by
      have := bt.2.2 (Nat.pos_of_ne_zero c)
      omega
    have off : ((split o.qty heldShort heldLong).takenOff true).toNat = o.qty.toNat := by omega
    have part : (split o.qty heldShort heldLong).takenOff true ≠ heldShort := fun c => by
      rw [c] at off
      omega
    have size := movedS.rest part
    rw [off] at size
    have some' : covered ≠ 0 := fun z => by
      have q := heldOf_parts m.short sound.within.2.1.written
      rw [z, z0] at size
      rw [← size, Nat.zero_add, eP, Nat.mul_div_cancel _ (by omega)] at q
      omega
    have gone : bought = 0 := zero _ (by simp [movedL.added, flat, noParts, none])
    refine ⟨flat, as.trans gone, ⟨by rw [ass]; omega, ?_, live⟩⟩
    rw [onShort a' _ _ fa gone some', keepS (.inl some')]
  · rw [movesB] at after
    unfold position at before after
    have held : 0 < heldOf m.long b.long b.factor := by omega
    obtain ⟨live, some⟩ := factorPos held
    have flat : b.short = 0 := sound.oneSide.2.resolve_left some
    rw [flat, heldOf_zero] at before after
    have none : ((split o.qty heldShort heldLong).charged false).toNat = 0 := Classical.byContradiction fun c => by
      have := bf.2.2 (Nat.pos_of_ne_zero c)
      omega
    have off : ((split o.qty heldShort heldLong).takenOff false).toNat = o.qty.toNat := by omega
    have part : (split o.qty heldShort heldLong).takenOff false ≠ heldLong := fun c => by
      rw [c] at off
      omega
    have size := movedL.rest part
    rw [off] at size
    have some' : sold ≠ 0 := fun z => by
      have q := heldOf_parts m.long sound.within.2.2.1.written
      rw [z, z0] at size
      rw [← size, Nat.zero_add, eP, Nat.mul_div_cancel _ (by omega)] at q
      omega
    have gone : shorted = 0 := zero _ (by simp [movedS.added, flat, noParts, none])
    refine ⟨flat, bss.trans gone, ⟨by rw [bs]; omega, ?_, live⟩⟩
    rw [onLong b' _ _ fb some', keepL (.inr some')]
  · unfold position at before
    have held : 0 < heldOf m.short b.short b.factor := by omega
    obtain ⟨live, some⟩ := factorPos held
    have flat : b.long = 0 := sound.oneSide.2.resolve_right some
    rw [flat, heldOf_zero] at longIs
    have off : (split o.qty heldShort heldLong).takenOff false = 0 := zero _ (by omega)
    have gone : sold = 0 := movedL.all (off.trans (zero _ longIs).symm)
    have size : shorted.toNat = partsNat m.short.factor b.short b.factor + o.qty.toNat * PARTS.toNat := by
      rw [movedS.added, show ((split o.qty heldShort heldLong).charged false).toNat = o.qty.toNat by
        rw [off, z0] at bf
        omega]
    have some' : shorted ≠ 0 := fun z => by
      rw [z, z0] at size
      rw [eP] at size
      omega
    refine ⟨flat, bs.trans gone, ⟨by rw [bss]; omega, ?_, live⟩⟩
    rw [onShort b' _ _ fb gone some', keepS (.inr some')]

end Percolator.Core.Proofs.TradeEffects
