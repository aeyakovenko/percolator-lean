import Percolator.Core.Proofs.TradePositions

/-!
# What a fill writes for a position: the old size at the side's factor, and whole contracts
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Millionth

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Proofs.TradeSides (partsNat)
open Percolator.Core.Proofs.TradeFill (sideOf pick_eq)
open Percolator.Core.Proofs.TradeEffects

/-- `new`, written with `factor`, is the size `old` at the side's factor `side`, and whole contracts more or less. -/
def Rewrites (side old was new factor : UInt64) : Prop :=
  new ≠ 0 → factor = side ∧ ∃ n : Int, (new.toNat : Int) = (partsNat side old was : Nat) + n * (PARTS.toNat : Int)

theorem fill_rewrites {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (Rewrites m.long.factor a.long a.factor a'.long a'.factor ∧
      Rewrites m.short.factor a.short a.factor a'.short a'.factor) ∧
    (Rewrites m.long.factor b.long b.factor b'.long b'.factor ∧
      Rewrites m.short.factor b.short b.factor b'.short b'.factor) := by
  have one := one_side_after h sound
  obtain ⟨heldShort, heldLong, -, -, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, rl, rs, mL, mS,
    ⟨as, ass, bs, bss⟩, fa, fb⟩, -, -⟩ := sides_moved h sound
  have keepL : bought ≠ 0 ∨ sold ≠ 0 → m'.long.factor = m.long.factor := fun some => by
    rw [mL]
    change (if m'.holdersLong = 0 then FACTOR_ONE else long.factor) = _
    rw [ite_eq_right (recount_some rl some), movedL.factor]
  have keepS : covered ≠ 0 ∨ shorted ≠ 0 → m'.short.factor = m.short.factor := fun some => by
    rw [mS]
    change (if m'.holdersShort = 0 then FACTOR_ONE else short.factor) = _
    rw [ite_eq_right (recount_some rs some), movedS.factor]
  have factorOf (x : Position) (u v : UInt64) (size : x.long = u ∧ x.short = v) (f : x.factor = (sideOf m' u v).factor)
      (one : x.long = 0 ∨ x.short = 0) :
      (u ≠ 0 → x.factor = m'.long.factor) ∧ (v ≠ 0 → x.factor = m'.short.factor) := by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [f]
      simp [sideOf, pick_eq, n]
    · have z : u = 0 := size.1 ▸ one.resolve_right (size.2.symm ▸ n)
      rw [f]
      simp [sideOf, pick_eq, z, n]
  have fA := factorOf a' bought covered ⟨as, ass⟩ fa one.1
  have fB := factorOf b' sold shorted ⟨bs, bss⟩ fb one.2
  -- whoever adds
  have on {side old was new adds : UInt64} (added : new.toNat = partsNat side old was + adds.toNat * PARTS.toNat) :
      ∃ n : Int, (new.toNat : Int) = (partsNat side old was : Nat) + n * (PARTS.toNat : Int) :=
    ⟨adds.toNat, by rw [added, Int.natCast_add, Int.natCast_mul]⟩
  -- whoever takes off
  have off {side old was new held removes : UInt64} (all : removes = held → new = 0)
      (rest : removes ≠ held → new.toNat + removes.toNat * PARTS.toNat = partsNat side old was) (some : new ≠ 0) :
      ∃ n : Int, (new.toNat : Int) = (partsNat side old was : Nat) + n * (PARTS.toNat : Int) := by
    refine ⟨-(removes.toNat : Int), ?_⟩
    rw [← rest fun whole => some (all whole), Int.natCast_add, Int.natCast_mul, Int.neg_mul]
    omega
  rw [as, ass, bs, bss]
  refine ⟨⟨fun some => ?_, fun some => ?_⟩, fun some => ?_, fun some => ?_⟩
  · exact ⟨(fA.1 some).trans (keepL (.inl some)), on movedL.added⟩
  · exact ⟨(fA.2 some).trans (keepS (.inl some)), off movedS.all movedS.rest some⟩
  · exact ⟨(fB.1 some).trans (keepL (.inr some)), off movedL.all movedL.rest some⟩
  · exact ⟨(fB.2 some).trans (keepS (.inr some)), on movedS.added⟩

end Percolator.Core.Proofs.Millionth

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Millionth.fill_rewrites"
