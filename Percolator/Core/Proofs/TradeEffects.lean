import Percolator.Core.Proofs.TradeCredit
import Percolator.Core.Proofs.TradeMoney
import Percolator.Core.Proofs.TradeSides

/-!
# What an accepted fill did (on the calculation)

Each theorem starts from `fill` succeeding and speaks of its results only. Whoever relates the program to the
calculation supplies that the accounts after the call hold these results, and gets the sentences.
-/
namespace Percolator.Core.Proofs.TradeEffects

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff Money)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeBook (bookBoth_ok payGains_iff pays)
open Percolator.Core.Proofs.TradeStep (feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeSides (Moved move_ok)
open Percolator.Core.Proofs.TradeSides renaming worth → shareOf
open Percolator.Core.Proofs.TradeFill (Filled Placed fill_ok)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeCredit (gainOf book_trader booked_owed)
open Percolator.Core.Proofs.CreditSafe

/-! ### Positions and open interest (2, 7) -/

/-- The contracts that `units` of a side are worth. -/
def heldOf (s : Side) (units : UInt64) : Nat := shareOf s.units.toNat s.contracts.toNat units.toNat

/-- A position in contracts: positive is long, negative is short. -/
def position (m : Book) (a : Position) : Int := (heldOf m.long a.long : Int) - heldOf m.short a.short

/-- What a sound market says of its sides and of two positions in them. -/
structure Sound (m : Book) (a b : Position) : Prop where
  cut : m.long.contracts ≤ m.long.units ∧ m.short.contracts ≤ m.short.units
  oneSide : (a.long = 0 ∨ a.short = 0) ∧ (b.long = 0 ∨ b.short = 0)
  within : a.long.toNat + b.long.toNat ≤ m.long.units.toNat ∧ a.short.toNat + b.short.toNat ≤ m.short.units.toNat

/-- No liquidation has cut a side. -/
def Uncut (m : Book) : Prop := m.long.contracts = m.long.units ∧ m.short.contracts = m.short.units

private theorem heldOf_zero (s : Side) : heldOf s 0 = 0 := by
  unfold heldOf shareOf
  split
  · rfl
  · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]

private theorem adds_nothing {s s' : Side} {had held removes taken added : UInt64}
    (h : (move s had held removes 0).eval = .ok (s', taken, added)) : added = 0 := by
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨added', h1, _, -, _, -, _, -, _, -, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  rw [Scalar.eval_ite, decide_eq_true (Or.inl trivial)] at h1
  exact (Except.ok.inj h1).symm

/-- One trader `u` adds on the side `s` while the other, who has `had` there, takes off. -/
private structure Side2 (s s' : Side) (u had removes adds taken added : UInt64) : Prop where
  moved : Moved s s' had removes adds taken added
  room : u.toNat + had.toNat ≤ s.units.toNat
  none : adds = 0 → added = 0

private theorem Side2.sum {s s' : Side} {u had removes adds taken added : UInt64}
    (h : Side2 s s' u had removes adds taken added) :
    (u + added).toNat = u.toNat + added.toNat ∧ (had - taken).toNat = had.toNat - taken.toNat := by
  have e := h.moved.units
  have t := h.moved.enough
  have small := h.moved.small
  have r := h.room
  have top : MAX_RAW.toNat < 2 ^ 63 := by decide
  rw [UInt64.le_iff_toNat_le] at small
  exact ⟨add_toNat (by omega), sub_toNat t⟩

/-- One trader's change: what they add on one side and take off the other, each rounded at most once. -/
private theorem change {t s t' s' : Side} {u had mine held : UInt64} {removesT addsT takenT addedT : UInt64}
    {removesS addsS takenS addedS : UInt64}
    -- the trader adds on side `t` (where the other trader has `had`) and takes off side `s` (where they have `held`)
    (add : Side2 t t' u had removesT addsT takenT addedT)
    (off : Side2 s s' mine held removesS addsS takenS addedS)
    (one : u = 0 ∨ held = 0) (most : removesS.toNat ≤ shareOf s.units.toNat s.contracts.toNat held.toNat)
    (turn : 0 < addsT.toNat → removesS.toNat = shareOf s.units.toNat s.contracts.toNat held.toNat) :
    ∃ e : Int, (heldOf t' (u + addedT) : Int) - heldOf s' (held - takenS) =
        (heldOf t u : Int) - heldOf s held + addsT.toNat + removesS.toNat + e ∧ -1 ≤ e ∧ e ≤ 1 ∧
      (t.contracts = t.units → s.contracts = s.units → e = 0) := by
  have su := add.sum.1
  have ss := off.sum.2
  have a := add.moved.adder u.toNat add.room
  have r := off.moved.remover
  dsimp only at a r
  unfold heldOf
  rw [su, ss]
  refine ⟨((shareOf t'.units.toNat t'.contracts.toNat (u.toNat + addedT.toNat) : Int) -
        shareOf t.units.toNat t.contracts.toNat u.toNat - addsT.toNat) +
      (shareOf s.units.toNat s.contracts.toNat held.toNat - shareOf s'.units.toNat s'.contracts.toNat
        (held.toNat - takenS.toNat) - removesS.toNat), by omega, ?_⟩
  have zero (x : Side) : shareOf x.units.toNat x.contracts.toNat 0 = 0 := by
    have := heldOf_zero x
    exact this
  have z : (0 : UInt64).toNat = 0 := rfl
  have both : -1 ≤ (((shareOf t'.units.toNat t'.contracts.toNat (u.toNat + addedT.toNat) : Int) -
          shareOf t.units.toNat t.contracts.toNat u.toNat - addsT.toNat) +
        (shareOf s.units.toNat s.contracts.toNat held.toNat - shareOf s'.units.toNat s'.contracts.toNat
          (held.toNat - takenS.toNat) - removesS.toNat)) ∧
      (((shareOf t'.units.toNat t'.contracts.toNat (u.toNat + addedT.toNat) : Int) -
          shareOf t.units.toNat t.contracts.toNat u.toNat - addsT.toNat) +
        (shareOf s.units.toNat s.contracts.toNat held.toNat - shareOf s'.units.toNat s'.contracts.toNat
          (held.toNat - takenS.toNat) - removesS.toNat)) ≤ 1 := by
    rcases one with rfl | rfl
    · by_cases adds : addsT = 0
      · have none := add.none adds
        subst none adds
        simp only [z, Nat.add_zero, zero] at a r ⊢
        omega
      have whole := turn (Nat.pos_of_ne_zero fun e => adds (UInt64.toNat_inj.mp e))
      have gone := off.moved.all whole
      have left : held.toNat - takenS.toNat = 0 := by
        rw [gone]
        exact Nat.sub_self _
      simp only [z, left, Nat.zero_add, zero] at a r ⊢
      omega
    · have r0 : removesS.toNat = 0 := by
        rw [z, zero] at most
        omega
      simp only [z, Nat.zero_sub, Nat.zero_add, zero, r0] at a r ⊢
      omega
  refine ⟨both.1, both.2, fun ut us => ?_⟩
  obtain ⟨t1, -, t3⟩ := add.moved.uncut ut
  obtain ⟨s1, s2, -⟩ := off.moved.uncut us
  have te := add.moved.units
  have se := off.moved.units
  have exact_ (U C x : Nat) (h : U ≤ C) : shareOf U C x = x := ite_eq_left h
  have utn := congrArg UInt64.toNat ut
  have usn := congrArg UInt64.toNat us
  have t1n := congrArg UInt64.toNat t1
  have s1n := congrArg UInt64.toNat s1
  have added := congrArg UInt64.toNat t3
  have taken := congrArg UInt64.toNat s2
  rw [exact_ _ _ _ (by omega), exact_ _ _ _ (by omega), exact_ _ _ _ (by omega), exact_ _ _ _ (by omega), added, taken]
  have := off.moved.enough
  have : takenS.toNat ≤ held.toNat := this
  have : removesS.toNat ≤ held.toNat := by omega
  omega

/-- The parts of the split, for both traders. -/
private theorem split_parts (qty short long : UInt64) (buyer : Bool) : let s := split qty short long
    (s.charged buyer).toNat + (s.takenOff buyer).toNat = qty.toNat ∧
    (s.takenOff buyer).toNat ≤ (if buyer then short else long).toNat ∧
    (0 < (s.charged buyer).toNat → (s.takenOff buyer).toNat = (if buyer then short else long).toNat) := by
  intro s
  obtain ⟨c, o, sum⟩ := split_ok qty short long
  have takes : s.buyerTakes = decide (s.closes < long) := rfl
  have opens : s.opens = qty - s.closes - s.over := rfl
  replace c : s.closes.toNat = min qty.toNat (min short.toNat long.toNat) := c
  replace o : s.over.toNat = min (qty.toNat - s.closes.toNat) (max short.toNat long.toNat - s.closes.toNat) := o
  replace sum : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat := sum
  have q := qty.toNat_lt
  have charged : (s.charged buyer).toNat = s.opens.toNat + if buyer = s.buyerTakes then s.over.toNat else 0 := by
    unfold Split.charged
    split
    · rw [add_toNat (by omega)]
    · rw [UInt64.add_zero, Nat.add_zero]
  have off : (s.takenOff buyer).toNat = s.closes.toNat + if buyer = s.buyerTakes then 0 else s.over.toNat := by
    unfold Split.takenOff
    split
    · rw [UInt64.add_zero, Nat.add_zero]
    · rw [add_toNat (by omega)]
  rw [charged, off, takes]
  by_cases lt : s.closes < long
  · have l := UInt64.lt_iff_toNat_lt.mp lt
    rw [decide_eq_true lt]
    cases buyer <;> simp only [reduceCtorEq, ite_false, ite_true] <;> omega
  · have l : long.toNat ≤ s.closes.toNat := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr lt)
    rw [decide_eq_false lt]
    cases buyer <;> simp only [reduceCtorEq, ite_false, ite_true] <;> omega

/-- What one trader takes off and what the other adds differ by what both closed and what was opened (7). -/
private theorem split_cross (qty short long : UInt64) (buyer : Bool) : let s := split qty short long
    (s.takenOff (!buyer)).toNat + s.opens.toNat = s.closes.toNat + (s.charged buyer).toNat := by
  intro s
  obtain ⟨-, -, sum⟩ := split_ok qty short long
  replace sum : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat := sum
  have q := qty.toNat_lt
  unfold Split.charged Split.takenOff
  cases buyer <;> cases s.buyerTakes <;>
    simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ite_false, ite_true, UInt64.add_zero] <;>
    (try rw [add_toNat (a := s.closes) (b := s.over) (by omega)]) <;>
    (try rw [add_toNat (a := s.opens) (b := s.over) (by omega)]) <;> omega

/-- **Positions move by the quantity** (2), at most 1 off in a cut market, and **open interest** changes by what was
    opened minus what both sides closed (7). -/
theorem moves {t : Impl.TradeStep.Terms} {o : Order} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ closes opens : Nat, closes + opens ≤ o.qty.toNat ∧
      closes = min o.qty.toNat (min (heldOf m.short a.short) (heldOf m.long b.long)) ∧
      m'.long.contracts.toNat + closes = m.long.contracts.toNat + opens ∧
      m'.short.contracts.toNat + closes = m.short.contracts.toNat + opens ∧
      ∃ e f : Int, position m' a' = position m a + o.qty.toNat + e ∧ position m' b' = position m b - o.qty.toNat + f ∧
        -1 ≤ e ∧ e ≤ 1 ∧ -1 ≤ f ∧ f ≤ 1 ∧ (Uncut m → e = 0 ∧ f = 0) := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, -, mvL, mvS, -, -, -, -,
    pa, pb, -⟩ := (fill_ok h).parts
  obtain ⟨c, ov, sum⟩ := split_ok o.qty heldShort heldLong
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf c ov sum
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL : Moved m.long m'.long b.long ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true) sold bought :=
    move_ok sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
      (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL
  have movedS : Moved m.short m'.short a.short ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false) covered shorted :=
    move_ok sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
      (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS
  have none (s s' : Side) (had held removes adds taken added : UInt64)
      (h : (move s had held removes adds).eval = .ok (s', taken, added)) (z : adds = 0) : added = 0 := by
    subst z
    exact adds_nothing h
  -- the buyer adds long and takes off short; the seller the other way round
  have buyerL : Side2 m.long m'.long a.long b.long _ _ sold bought :=
    ⟨movedL, sound.within.1, none _ _ _ _ _ _ _ _ mvL⟩
  have buyerS : Side2 m.short m'.short b.short a.short _ _ covered shorted :=
    ⟨movedS, by have := sound.within.2; omega, none _ _ _ _ _ _ _ _ mvS⟩
  obtain ⟨e, buyer, e1, e2, eu⟩ := change (held := a.short) buyerL buyerS
    (sound.oneSide.1.symm.imp_right id |>.symm) (by rw [← hs]; exact bt.2.1)
    (fun x => by
      rw [← hs]
      exact bt.2.2 x)
  obtain ⟨f, seller, f1, f2, fu⟩ := change (t := m.short) (s := m.long) (u := b.short) (held := b.long)
    (t' := m'.short) (s' := m'.long) (had := a.short) (mine := a.long)
    (addsT := (split o.qty heldShort heldLong).charged false) (addedT := shorted) (takenT := covered)
    (removesT := (split o.qty heldShort heldLong).takenOff true)
    (removesS := (split o.qty heldShort heldLong).takenOff false) (takenS := sold) (addedS := bought)
    (addsS := (split o.qty heldShort heldLong).charged true)
    ⟨movedS, by have := sound.within.2; omega, none _ _ _ _ _ _ _ _ mvS⟩
    ⟨movedL, by have := sound.within.1; omega, none _ _ _ _ _ _ _ _ mvL⟩
    sound.oneSide.2.symm (by rw [← hl]; exact bf.2.1)
    (fun x => by
      rw [← hl]
      exact bf.2.2 x)
  have longs := movedL.contracts
  have shorts := movedS.contracts
  refine ⟨(split o.qty heldShort heldLong).closes.toNat, (split o.qty heldShort heldLong).opens.toNat, by omega,
    by rw [c, hs, hl]; rfl, ?_, ?_, e, -f, ?_, ?_, e1, e2, by omega, by omega, fun u => ?_⟩
  · have := split_cross o.qty heldShort heldLong true
    simp only [Bool.not_true] at this
    omega
  · have := split_cross o.qty heldShort heldLong false
    simp only [Bool.not_false] at this
    omega
  · have := bt.1
    unfold position
    rw [pa.units.1, pa.units.2]
    omega
  · have := bf.1
    unfold position
    rw [pb.units.1, pb.units.2]
    omega
  · exact ⟨eu u.1 u.2, by rw [fu u.2 u.1]; rfl⟩

end Percolator.Core.Proofs.TradeEffects
