import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.Share

/-! # A side without contracts

When the closing of a broke position takes all contracts, the holders on the OTHER side keep units that are worth
nothing. It stays such a side, and the market active, also when one of them is broke and closed. `clearDeadLeg`
closes them, for anybody (`ClearPosition.OnlyDeadOrWindingDown`, `ItWorks`: proved in `ClearPositionWorks`). While one
unit is left, a fill cannot add on that side (`dead_side_takes_nothing`), so the market takes no new position: every
new contract has two sides. When the units are gone, adding works again (`empty_side_opens`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSide
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.ClearPosition
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeSides (move)

theorem dead_side_takes_nothing (s s' : Side) (had held removes adds taken added : UInt64)
    (none : s.contracts = 0) (dead : s.units ≠ 0) (some : adds ≠ 0) :
    (move s had held removes adds).eval ≠ .ok (s', taken, added) := by
  intro h
  simp only [move, Scalar.eval_ok_bind] at h
  obtain ⟨d, plus, -⟩ := h
  rw [Scalar.eval_ite] at plus
  have no : ¬ (adds = 0 ∨ s.units = s.contracts) := fun c => c.elim some fun e => dead (e.trans none)
  simp only [no, decide_false, Bool.false_eq_true, ↓reduceIte] at plus
  have pos := (mulDivFloor_exact plus).1
  rw [none] at pos
  exact Nat.lt_irrefl 0 pos

theorem empty_side_opens (s : Side) (adds : UInt64) (none : s.contracts = 0) (empty : s.units = 0)
    (fits : adds ≤ MAX_RAW) :
    (move s 0 0 0 adds).eval = .ok ({ s with contracts := adds, units := adds }, 0, adds) := by
  have zero : (checkedAdd 0 adds).eval = .ok adds :=
    (checkedAdd_eval_ok_iff _ _ _ _).mpr ⟨by simpa using adds.toNat_lt, (UInt64.zero_add _).symm, by simp⟩
  simp only [move, none, empty, or_true, decide_true, Scalar.eval_ite, ↓reduceIte, Scalar.eval_ok_bind,
    Scalar.eval_ok_pure, Scalar.eval_ok_require, UInt64.sub_self]
  exact ⟨adds, rfl, 0, rfl, adds, zero, adds, zero, (), decide_eq_true fits, rfl⟩

/-- **Each clearing takes its units off the dead side, and the last one empties it.** -/
theorem clearing_the_dead_side (r : Clear) (l : Rec.Leg) (kept : OthersKeepTheirs r l)
    (active : r.m.status = STATUS_ACTIVE) :
    let long := l.side = SIDE_LONG
    let units (m : Rec.Market) := if long then m.rawBasisLong else m.rawBasisShort
    let contracts (m : Rec.Market) := if long then m.oiLong else m.oiShort
    contracts r.m = 0 →
      contracts r.m' = 0 ∧ (units r.m').toNat + l.rawBasis.toNat = (units r.m).toNat ∧
        (l.rawBasis = units r.m → units r.m' = 0) := by
  intro long units contracts none
  have apart : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
  have gone : (if r.m.status = STATUS_WINDDOWN then Audit.Positions.contracts l r.m else 0) = 0 :=
    ite_eq_right fun w => apart (active.symm.trans w)
  obtain ⟨-, -, sides⟩ := kept
  rw [gone] at sides
  have last (a b : UInt64) (h : a.toNat + l.rawBasis.toNat = b.toNat) : l.rawBasis = b → a = 0 := fun e => by
    rw [e] at h
    exact UInt64.toNat_inj.mp (by simp; omega)
  by_cases s : l.side = SIDE_LONG
  · simp only [units, contracts, long, s, ↓reduceIte, Nat.add_zero] at sides none ⊢
    exact ⟨(UInt64.toNat_inj.mp sides.1).trans none, sides.2.1, last _ _ sides.2.1⟩
  · simp only [units, contracts, long, s, ↓reduceIte, Nat.add_zero] at sides none ⊢
    exact ⟨(UInt64.toNat_inj.mp sides.1).trans none, sides.2.1, last _ _ sides.2.1⟩

end Percolator.Core.Proofs.DeadSide
