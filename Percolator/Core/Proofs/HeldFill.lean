import Percolator.Core.Proofs.TradePositions

/-!
# A fill on an uncut market keeps whole contracts

Where neither side was cut and both traders hold whole contracts, a fill leaves them whole contracts at factor one, and
on each side the market counts no more than before, less what the two held and plus what they hold now.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeEffects

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Proofs.TradeSides (Moved partsNat)
open Percolator.Core.Proofs.TradeFill (closed sideOf pick_eq)

/-- A position in whole contracts, written at factor one. -/
def Whole (x : Position) : Prop :=
  (x.long ≠ 0 ∨ x.short ≠ 0 → x.factor = FACTOR_ONE) ∧ PARTS.toNat ∣ x.long.toNat ∧ PARTS.toNat ∣ x.short.toNat

private theorem parts_same {qty factor : UInt64} (same : qty ≠ 0 → factor = FACTOR_ONE) :
    partsNat FACTOR_ONE qty factor = qty.toNat := by
  unfold partsNat
  by_cases z : qty = 0
  · subst z
    simp
  · rw [same z, Nat.max_eq_left (by decide), Nat.mul_div_cancel _ (by decide)]

private theorem off_whole {s : Side} {xQty xFactor held removes x : UInt64} (one : s.factor = FACTOR_ONE)
    (all : removes = held → x = 0)
    (rest : removes ≠ held → x.toNat + removes.toNat * PARTS.toNat = partsNat s.factor xQty xFactor)
    (is : held.toNat = heldOf s xQty xFactor) (same : xQty ≠ 0 → xFactor = FACTOR_ONE)
    (whole : PARTS.toNat ∣ xQty.toNat) : x.toNat + removes.toNat * PARTS.toNat = xQty.toNat := by
  have parts : partsNat s.factor xQty xFactor = xQty.toNat := by rw [one, parts_same same]
  by_cases e : removes = held
  · have : held.toNat * PARTS.toNat = xQty.toNat := by
      have h : heldOf s xQty xFactor = xQty.toNat / PARTS.toNat := by
        rw [← heldOf_parts s (qty := xQty) (factor := xFactor) (by
          by_cases z : xQty = 0
          · exact .inl z
          · exact .inr (by rw [same z]; decide)), parts]
      rw [is, h, Nat.div_mul_cancel whole]
    rw [all e, e, ← this]
    exact Nat.zero_add _
  · rw [rest e, parts]

/-- The two traders after a fill on an uncut market, and what the market counts. -/
theorem fill_whole {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b)
    (long : m.long.factor = FACTOR_ONE) (short : m.short.factor = FACTOR_ONE) (wa : Whole a) (wb : Whole b) :
    Whole a' ∧ Whole b' ∧
    m'.long.contracts.toNat * PARTS.toNat + a.long.toNat + b.long.toNat ≤
      m.long.contracts.toNat * PARTS.toNat + a'.long.toNat + b'.long.toNat ∧
    m'.short.contracts.toNat * PARTS.toNat + a.short.toNat + b.short.toNat ≤
      m.short.contracts.toNat * PARTS.toNat + a'.short.toNat + b'.short.toNat := by
  obtain ⟨heldShort, heldLong, -, -, ⟨l, s, sold, bought, covered, shorted, movedL, movedS, -, -, mL, mS,
    ⟨as, ass, bs, bss⟩, fa, fb⟩, shortIs, longIs⟩ := sides_moved h sound
  have own (x : Position) (w : Whole x) (q : UInt64) (is : q = x.long ∨ q = x.short) :
      (q ≠ 0 → x.factor = FACTOR_ONE) ∧ PARTS.toNat ∣ q.toNat := by
    rcases is with rfl | rfl
    · exact ⟨fun n => w.1 (.inl n), w.2.1⟩
    · exact ⟨fun n => w.1 (.inr n), w.2.2⟩
  have al := own a wa _ (.inl rfl)
  have ash := own a wa _ (.inr rfl)
  have bl := own b wb _ (.inl rfl)
  have bsh := own b wb _ (.inr rfl)
  have sold_ := off_whole long movedL.all movedL.rest longIs bl.1 bl.2
  have covered_ := off_whole short movedS.all movedS.rest shortIs ash.1 ash.2
  have bought_ := movedL.added
  rw [long, parts_same al.1] at bought_
  have shorted_ := movedS.added
  rw [short, parts_same bsh.1] at shorted_
  have dvdOff {x n q : Nat} (e : x + n * PARTS.toNat = q) (d : PARTS.toNat ∣ q) : PARTS.toNat ∣ x :=
    (Nat.dvd_add_left (Nat.dvd_mul_left ..)).mp (e ▸ d)
  have dvdOn {x n q : Nat} (e : x = q + n * PARTS.toNat) (d : PARTS.toNat ∣ q) : PARTS.toNat ∣ x :=
    e ▸ Nat.dvd_add d (Nat.dvd_mul_left ..)
  have factor (x y : UInt64) (some : x ≠ 0 ∨ y ≠ 0) : (sideOf m' x y).factor = FACTOR_ONE := by
    have f1 : m'.long.factor = FACTOR_ONE := by
      rw [mL]
      change (if m'.holdersLong = 0 then FACTOR_ONE else l.factor) = _
      split
      · rfl
      · rw [movedL.factor, long]
    have f2 : m'.short.factor = FACTOR_ONE := by
      rw [mS]
      change (if m'.holdersShort = 0 then FACTOR_ONE else s.factor) = _
      split
      · rfl
      · rw [movedS.factor, short]
    unfold sideOf
    dsimp only
    rw [pick_eq, pick_eq, f1, f2]
    split
    next z =>
      split
      next z' => exact absurd some (by simp [z, z'])
      next => rfl
    next => rfl
  have whole (x : Position) (p q : UInt64) (e1 : x.long = p) (e2 : x.short = q) (f : x.factor = (sideOf m' p q).factor)
      (dp : PARTS.toNat ∣ p.toNat) (dq : PARTS.toNat ∣ q.toNat) : Whole x :=
    ⟨fun some => f.trans (factor p q (e1 ▸ e2 ▸ some)), e1 ▸ dp, e2 ▸ dq⟩
  refine ⟨whole a' _ _ as ass fa (dvdOn bought_ al.2) (dvdOff covered_ ash.2),
    whole b' _ _ bs bss fb (dvdOff sold_ bl.2) (dvdOn shorted_ bsh.2), ?_, ?_⟩
  · have count : m'.long.contracts.toNat ≤ l.contracts.toNat := by
      rw [mL]
      change (if m'.holdersLong = 0 ∧ m'.holdersShort = 0 then 0 else l.contracts).toNat ≤ _
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    have c := movedL.contracts
    have := Nat.mul_le_mul_right PARTS.toNat count
    have e := congrArg (· * PARTS.toNat) c
    simp only [Nat.add_mul] at e
    rw [as, bs]
    omega
  · have count : m'.short.contracts.toNat ≤ s.contracts.toNat := by
      rw [mS]
      change (if m'.holdersShort = 0 ∧ m'.holdersLong = 0 then 0 else s.contracts).toNat ≤ _
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    have c := movedS.contracts
    have := Nat.mul_le_mul_right PARTS.toNat count
    have e := congrArg (· * PARTS.toNat) c
    simp only [Nat.add_mul] at e
    rw [ass, bss]
    omega

end Percolator.Core.Proofs.TradeEffects
