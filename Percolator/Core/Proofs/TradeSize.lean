import Percolator.Core.Proofs.TradeEffects

/-! # The size of a position after a fill

`move_runs`: a side moves, also when contracts are added to it. `fill_margins`: the margins of the new positions are at
most those of the new size as it can be told before the trade (`sizeA`, `sizeB`): a position that stays on its side
keeps its fraction of a contract, and one that the trade takes all whole contracts of drops it. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSize

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle hiding Terms
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks
open Percolator.Core.Proofs.TradeEffects (heldOf position Sound)
open Percolator.Core.Proofs.TradeSides (Moved partsNat)

/-! ## The sides -/

/-- What `partsAt` gives for a position within the side's count: at most the count, in millionths. -/
private theorem parts_fit {s : Side} {qty factor : UInt64} (oi : s.contracts.toNat ≤ 10 ^ 13)
    (fit : Within s qty factor) :
    ∃ parts, (partsAt s.factor qty factor).eval = .ok parts ∧ parts.toNat ≤ s.contracts.toNat * PARTS.toNat ∧
      parts.toNat = partsNat s.factor qty factor := by
  have eP : PARTS.toNat = 1000000 := rfl
  have g := greatest_toNat factor 1
  have o : (1 : UInt64).toNat = 1 := rfl
  have le : qty.toNat * s.factor.toNat / (greatest factor 1).toNat ≤ s.contracts.toNat * PARTS.toNat := by
    rcases fit with rfl | ⟨pos, fit⟩
    · simp
    · rw [g, o, show max factor.toNat 1 = factor.toNat by omega]
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_left_comm]
      exact fit
  obtain ⟨parts, h⟩ := floor_works (a := qty) (b := s.factor) (d := greatest factor 1) (by omega)
    (Nat.lt_of_le_of_lt le (by rw [eP]; omega))
  have e := (mulDivFloor_exact h).2.2.1
  refine ⟨parts, h, by rw [e]; exact le, ?_⟩
  rw [e, g, o]
  rfl

/-- **A side moves**, if the count that it has afterwards is within the limit. The two positions are two different
    traders' (`pair`: together they are not more than the side). -/
theorem move_runs {s : Side} {xQty xFactor held removes yQty yFactor adds : UInt64} (oi : s.contracts.toNat ≤ 10 ^ 13)
    (hx : Within s xQty xFactor) (hy : Within s yQty yFactor)
    (hHeld : (contractsDown s.factor xQty xFactor).eval = .ok held) (hr : removes ≤ held)
    (pair : partsNat s.factor xQty xFactor + partsNat s.factor yQty yFactor ≤ s.contracts.toNat * PARTS.toNat)
    (small : s.contracts.toNat - removes.toNat + adds.toNat ≤ 10 ^ 13) :
    ∃ s' x y, (move s xQty xFactor held removes yQty yFactor adds).eval = .ok (s', x, y) := by
  have eP : PARTS.toNat = 1000000 := rfl
  have few := move_few hx hHeld
  rw [UInt64.le_iff_toNat_le] at hr
  obtain ⟨xParts, h1, -, ex⟩ := parts_fit oi hx
  obtain ⟨yParts, h2, -, ey⟩ := parts_fit oi hy
  have eHeld : held.toNat = xParts.toNat / PARTS.toNat := by
    simp only [contractsDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at hHeld
    obtain ⟨parts, h, rfl⟩ := hHeld
    rw [show parts = xParts from Except.ok.inj (h.symm.trans h1), UInt64.toNat_div]
  have bc := s.contracts.toNat_lt
  have fitsOff : removes.toNat * PARTS.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show removes.toNat ≤ 10 ^ 13 by omega) (Nat.le_of_eq eP)) (by decide)
  have fitsOn : adds.toNat * PARTS.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show adds.toNat ≤ 10 ^ 13 by omega) (Nat.le_of_eq eP)) (by decide)
  obtain ⟨off, h3⟩ : ∃ off, (checkedMul removes PARTS).eval = .ok off :=
    ⟨_, (checkedMul_eval_ok_iff ..).mpr ⟨fitsOff, rfl, ofNat_toNat fitsOff⟩⟩
  have eOff := (checkedMul_exact h3).2.2
  obtain ⟨x, h4⟩ : ∃ x, (Scalar.ite (removes = held) (Scalar.pure 0) (checkedSub xParts off)).eval = .ok x := by
    rw [Scalar.eval_ite]
    split
    · exact ⟨0, rfl⟩
    · refine ⟨_, sub_works ?_ _⟩
      have := Nat.div_mul_le_self xParts.toNat PARTS.toNat
      have := Nat.mul_le_mul_right PARTS.toNat hr
      rw [eHeld] at this
      omega
  obtain ⟨on, h5⟩ : ∃ on, (checkedMul adds PARTS).eval = .ok on :=
    ⟨_, (checkedMul_eval_ok_iff ..).mpr ⟨fitsOn, rfl, ofNat_toNat fitsOn⟩⟩
  have eOn := (checkedMul_exact h5).2.2
  have room : yParts.toNat + on.toNat < 2 ^ 64 := by
    have off_ : removes.toNat * 1000000 ≤ xParts.toNat := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ hr) ?_
      rw [eHeld, eP]
      exact Nat.div_mul_le_self ..
    rw [← ex, ← ey, eP] at pair
    rw [eOn, eP]
    omega
  have h6 := fun err => add_works (a := yParts) (b := on) room err
  have s1 := sub_toNat (a := s.contracts) (b := removes) (by omega)
  have h7 := fun err => add_works (a := s.contracts - removes) (b := adds) (by omega) err
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, _, xParts, h1, off, h3, x, h4, yParts, h2, on, h5, _, h6 _, _, h7 _, rfl⟩

/-! ## The margins -/

/-- The margin that is asked before the trade for a position of `size` contracts (`TradeText.marginOf`). -/
def askedMargin (t : Terms) (size : Nat) (bps : UInt64) : Nat :=
  if size = 0 then 0 else
    max (ceilDiv (ceilDiv (size * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat) t.minMargin.toNat

theorem ceil_mono {a b : Nat} (d : Nat) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d := by
  simp only [Proofs.Settle.ceilDiv_eq]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

/-- A position written at the side's factor has the size of what is written. -/
theorem same_factor {q f : Nat} (pos : 0 < f) : ceilDiv (q * f) (f * 1000000) = ceilDiv q 1000000 := by
  have a : q * f * 1000000 = q * (f * 1000000) := Nat.mul_assoc ..
  exact Nat.le_antisymm (ceilDiv_le (Nat.mul_pos pos (by decide)) (by decide) (Nat.le_of_eq a))
    (ceilDiv_le (by decide) (Nat.mul_pos pos (by decide)) (Nat.le_of_eq a.symm))

theorem ceil_whole (a k : Nat) : ceilDiv (a + k * 1000000) 1000000 = ceilDiv a 1000000 + k := by
  simp only [Proofs.Settle.ceilDiv_eq]
  omega

/-- Rounding down to a millionth first never makes the size rounded up larger. -/
theorem parts_up (s : Side) {q f : UInt64} (written : Written q f) :
    ceilDiv (partsNat s.factor q f) 1000000 ≤ contractsNat s q f := by
  unfold contractsNat partsNat
  rcases written with z | pos
  · have z' : q.toNat = 0 := by rw [z]; rfl
    rw [z', Nat.zero_mul, Nat.zero_div, show ceilDiv 0 1000000 = 0 by decide]
    exact Nat.zero_le _
  rw [Nat.max_eq_left pos, show PARTS.toNat = 1000000 from rfl]
  refine ceilDiv_le (by decide) (Nat.mul_pos pos (by decide)) ?_
  have := Nat.mul_le_mul_right 1000000 (Nat.div_mul_le_self (q.toNat * s.factor.toNat) f.toNat)
  rw [Nat.mul_assoc] at this
  exact this

/-- The contracts that a trader holds after a fill, on either side: `q` on the side that the trade adds to (`own`), `r`
    on the other one, both written at the factor `f`. -/
def newSize (qty : Nat) (own other : Side) (q r f : UInt64) : Nat :=
  if q ≠ 0 then contractsNat own q f + qty else
  if qty < heldOf other r f then contractsNat other r f - qty else qty - heldOf other r f

def sizeA (o : Order) (m : Book) (a : Position) : Nat := newSize o.qty.toNat m.long m.short a.long a.short a.factor
def sizeB (o : Order) (m : Book) (b : Position) : Nat := newSize o.qty.toNat m.short m.long b.short b.long b.factor

/-- What a trader has after the fill, on the side that the trade adds to (`y`) and on the other one (`x`), is at most
    `newSize`. -/
theorem sized {own own' other other' : Side} {qty charged takenOff held q r f x y u uf hu removes v vf adds x' y' : UInt64}
    (grows : Moved own own' u uf hu removes q f charged x' y)
    (takes : Moved other other' r f held takenOff v vf adds x y')
    (hq : Written q f) (hr : Written r f) (isHeld : held.toNat = heldOf other r f)
    (sum : charged.toNat + takenOff.toNat = qty.toNat) (le : takenOff.toNat ≤ held.toNat)
    (all : 0 < charged.toNat → takenOff.toNat = held.toNat) (one : q = 0 ∨ r = 0) :
    (y ≠ 0 → ceilDiv y.toNat 1000000 ≤ newSize qty.toNat own other q r f) ∧
    (x ≠ 0 → ceilDiv x.toNat 1000000 ≤ newSize qty.toNat own other q r f) := by
  have eP : PARTS.toNat = 1000000 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have none (s : Side) : heldOf s 0 f = 0 := Proofs.TradeEffects.heldOf_zero s f
  constructor
  · intro some
    rw [grows.added, eP, ceil_whole]
    have up := parts_up own hq
    unfold newSize
    by_cases z : q = 0
    · rw [ite_eq_right (fun n => n z)]
      have p : partsNat own.factor q f = 0 := by
        rw [z]
        simp [partsNat]
      rw [p, show ceilDiv 0 1000000 = 0 by decide, Nat.zero_add]
      have c : 0 < charged.toNat := Nat.pos_of_ne_zero fun n => some (UInt64.toNat_inj.mp (by
        rw [grows.added, p, n, zero, Nat.zero_mul]))
      have t := all c
      rw [ite_eq_right (by omega)]
      omega
    · rw [ite_eq_left z]
      omega
  · intro some
    have part : takenOff ≠ held := fun e => some (takes.all e)
    have lt : takenOff.toNat < held.toNat := Nat.lt_of_le_of_ne le fun e => part (UInt64.toNat_inj.mp e)
    have noCharge : charged.toNat = 0 := Nat.eq_zero_of_not_pos fun c => Nat.ne_of_lt lt (all c)
    have qz : q = 0 := by
      refine one.resolve_right fun z => ?_
      rw [z, none] at isHeld
      omega
    have rest := takes.rest part
    rw [eP] at rest
    have up := parts_up other hr
    rw [← rest, ceil_whole] at up
    unfold newSize
    rw [ite_eq_right (fun n => n qz), ite_eq_left (show qty.toNat < heldOf other r f by omega)]
    omega

/-- **What the margins are at most after a fill, told before it.** -/
theorem fill_margins {t : Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (a'.mm.toNat ≤ askedMargin t (sizeA o m a) t.mmBps ∧ a'.im.toNat ≤ askedMargin t (sizeA o m a) t.imBps) ∧
    (b'.mm.toNat ≤ askedMargin t (sizeB o m b) t.mmBps ∧ b'.im.toNat ≤ askedMargin t (sizeB o m b) t.imBps) := by
  have one := Proofs.TradeEffects.one_side_after h sound
  have placed := Proofs.TradeEffects.fill_placed h sound
  obtain ⟨heldShort, heldLong, hs, hl, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, -, -, -, -,
    ⟨as, ass, bs, bss⟩, -, -⟩, -, -⟩ := Proofs.TradeEffects.sides_moved h sound
  have bt := Proofs.TradeEffects.split_parts o.qty heldShort heldLong true
  have bf := Proofs.TradeEffects.split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have w := sound.within
  have eS := Proofs.TradeEffects.heldOf_ok w.2.1.written hs
  have eL := Proofs.TradeEffects.heldOf_ok w.2.2.1.written hl
  have buyer := sized movedL movedS w.1.written w.2.1.written eS bt.1 bt.2.1 bt.2.2 sound.oneSide.1
  have seller := sized movedS movedL w.2.2.2.written w.2.2.1.written eL bf.1 bf.2.1 bf.2.2 sound.oneSide.2.symm
  have trader (y : Position) (mem : y ∈ [a', b']) (size : Nat) (oneY : y.long = 0 ∨ y.short = 0)
      (long_ : y.long ≠ 0 → ceilDiv y.long.toNat 1000000 ≤ size)
      (short_ : y.short ≠ 0 → ceilDiv y.short.toNat 1000000 ≤ size) :
      y.mm.toNat ≤ askedMargin t size t.mmBps ∧ y.im.toNat ≤ askedMargin t size t.imBps := by
    obtain ⟨-, factor, written, mm_, im_⟩ := placed y mem
    have bound (bps : UInt64) : marginNat t.toTerms (Proofs.TradeFill.sideOf m' y.long y.short)
        (y.long + y.short) y.factor bps ≤ askedMargin t size bps := by
      unfold marginNat
      by_cases gone : y.long + y.short = 0
      · rw [ite_eq_left gone]
        exact Nat.zero_le _
      have pos : 0 < y.factor.toNat := written.resolve_left gone
      have count : contractsNat (Proofs.TradeFill.sideOf m' y.long y.short) (y.long + y.short) y.factor =
          ceilDiv (y.long + y.short).toNat 1000000 := by
        unfold contractsNat
        rw [← factor, show PARTS.toNat = 1000000 from rfl]
        exact same_factor pos
      have le : ceilDiv (y.long + y.short).toNat 1000000 ≤ size := by
        rcases oneY with z | z
        · rw [z, UInt64.zero_add] at gone ⊢
          exact short_ gone
        · rw [z, UInt64.add_zero] at gone ⊢
          exact long_ gone
      have some : 0 < ceilDiv (y.long + y.short).toNat 1000000 := by
        have p : (y.long + y.short).toNat ≠ 0 := fun z => gone (UInt64.toNat_inj.mp z)
        simp only [Proofs.Settle.ceilDiv_eq]
        omega
      rw [ite_eq_right gone, count]
      unfold askedMargin
      rw [ite_eq_right (show ¬ size = 0 by omega), Nat.max_comm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (ceil_mono _ (Nat.mul_le_mul_right _ (ceil_mono _
        (Nat.mul_le_mul_right _ le)))) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    rw [mm_, im_]
    exact ⟨bound _, bound _⟩
  refine ⟨trader a' List.mem_cons_self _ one.1 ?_ ?_, trader b' (List.mem_cons_of_mem _ List.mem_cons_self) _ one.2 ?_ ?_⟩
  · rw [as]
    exact buyer.1
  · rw [ass]
    exact buyer.2
  · rw [bs]
    exact seller.2
  · rw [bss]
    exact seller.1

end Percolator.Core.Proofs.TradeSize
