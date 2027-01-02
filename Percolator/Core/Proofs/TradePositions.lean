import Percolator.Core.Proofs.TradeFill
import Percolator.Core.Proofs.TradeMoney
import Percolator.Core.Proofs.TradeSides
import Percolator.Core.Proofs.TradeWorks

/-!
# What an accepted fill did to the positions and the open interest (on the calculation)

Each theorem starts from `fill` succeeding and speaks of its results only. Positions move exactly: a side's factor does
not change in a trade, and what is written for the two is their whole contracts at that factor, moved. -/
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

/-! ### Positions and open interest (2, 7) -/

/-- The contracts of a position of `qty` that was written at `factor`, on the side `s`. -/
def heldOf (s : Side) (qty factor : UInt64) : Nat := qty.toNat * s.factor.toNat / (factor.toNat * PARTS.toNat)

/-- A position in contracts: positive is long, negative is short. -/
def position (m : Book) (a : Position) : Int :=
  (heldOf m.long a.long a.factor : Int) - heldOf m.short a.short a.factor

/-- What a sound market says of its sides and of two positions in them. -/
structure Sound (m : Book) (a b : Position) : Prop where
  oneSide : (a.long = 0 ∨ a.short = 0) ∧ (b.long = 0 ∨ b.short = 0)
  within : Within m.long a.long a.factor ∧ Within m.short a.short a.factor ∧
    Within m.long b.long b.factor ∧ Within m.short b.short b.factor

theorem Sound.written {m : Book} {a b : Position} (so : Sound m a b) :
    Written (a.long + a.short) a.factor ∧ Written (b.long + b.short) b.factor := by
  have each {x : Position} (one : x.long = 0 ∨ x.short = 0) (l : Within m.long x.long x.factor)
      (s : Within m.short x.short x.factor) : Written (x.long + x.short) x.factor := by
    rcases one with z | z
    · rw [z, UInt64.zero_add]
      exact s.written
    · rw [z, UInt64.add_zero]
      exact l.written
  exact ⟨each so.oneSide.1 so.within.1 so.within.2.1, each so.oneSide.2 so.within.2.2.1 so.within.2.2.2⟩

theorem heldOf_zero (s : Side) (factor : UInt64) : heldOf s 0 factor = 0 := by
  unfold heldOf
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]

theorem heldOf_parts (s : Side) {qty factor : UInt64} (written : Written qty factor) :
    partsNat s.factor qty factor / PARTS.toNat = heldOf s qty factor := by
  unfold partsNat heldOf
  rcases written with rfl | pos
  · simp
  · rw [Nat.max_eq_left (by omega), Nat.div_div_eq_div_mul]

theorem heldOf_ok {s : Side} {qty factor held : UInt64} (written : Written qty factor)
    (h : (contractsDown s.factor qty factor).eval = .ok held) : held.toNat = heldOf s qty factor :=
  contractsDown_ok written h

/-- Nobody holds more whole contracts than their side has. -/
theorem heldOf_le {s : Side} {qty factor : UInt64} (within : Within s qty factor) :
    heldOf s qty factor ≤ s.contracts.toNat := by
  rcases within with z | ⟨-, fit⟩
  · rw [z, heldOf_zero]
    exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (factor.toNat * PARTS.toNat)]; exact fit)

theorem adds_nothing {s s' : Side} {xQty xFactor held removes yFactor x y : UInt64}
    (hr : removes.toNat ≤ s.contracts.toNat)
    (h : (move s xQty xFactor held removes 0 yFactor 0).eval = .ok (s', x, y)) : y = 0 := by
  refine UInt64.toNat_inj.mp (show _ = 0 from ?_)
  rw [(move_ok hr h).added]
  simp [partsNat]

/-- A position written at the side's own factor is its size in contracts. -/
private theorem held_written {s : Side} {qty factor : UInt64} (same : qty ≠ 0 → factor = s.factor)
    (live : qty ≠ 0 → 0 < s.factor.toNat) : heldOf s qty factor = qty.toNat / PARTS.toNat := by
  by_cases z : qty = 0
  · subst z
    rw [heldOf_zero]
    rfl
  · unfold heldOf
    rw [same z, Nat.mul_comm qty.toNat, Nat.mul_div_mul_left _ _ (live z)]

private theorem written_live {s : Side} {qty factor : UInt64} (same : qty ≠ 0 → factor = s.factor)
    (live : qty ≠ 0 → 0 < s.factor.toNat) : Written qty factor := by
  by_cases z : qty = 0
  · exact .inl z
  · exact .inr (by rw [same z]; exact live z)

/-- The one who takes contracts off a side keeps the others. -/
private theorem held_off {s after : Side} {xQty xFactor held removes x f : UInt64}
    (all : removes = held → x = 0)
    (rest : removes ≠ held → x.toNat + removes.toNat * PARTS.toNat = partsNat s.factor xQty xFactor)
    (is : held.toNat = heldOf s xQty xFactor) (written : Written xQty xFactor) (le : removes.toNat ≤ held.toNat)
    (same : x ≠ 0 → after.factor = s.factor) (mine : x ≠ 0 → f = after.factor) :
    heldOf after x f = heldOf s xQty xFactor - removes.toNat ∧ Written x f := by
  have eP : PARTS.toNat = 1000000 := rfl
  have q := heldOf_parts s written
  by_cases whole : removes = held
  · rw [all whole, heldOf_zero, whole, is]
    exact ⟨by omega, .inl rfl⟩
  have e := rest whole
  have lt : removes.toNat ≠ held.toNat := fun c => whole (UInt64.toNat_inj.mp c)
  have whole_ : partsNat s.factor xQty xFactor / PARTS.toNat = x.toNat / PARTS.toNat + removes.toNat := by
    rw [← e, Nat.add_mul_div_right _ _ (by omega)]
  have live : x ≠ 0 → 0 < after.factor.toNat := fun n => by
    rw [same n]
    refine Nat.pos_of_ne_zero fun z => ?_
    have : partsNat s.factor xQty xFactor = 0 := by simp [partsNat, z]
    exact n (UInt64.toNat_inj.mp (show _ = 0 by omega))
  refine ⟨by rw [held_written mine live]; omega, written_live mine live⟩

/-- The one who adds contracts on a side has them on top. -/
private theorem held_on {s after : Side} {yQty yFactor adds y f : UInt64}
    (added : y.toNat = partsNat s.factor yQty yFactor + adds.toNat * PARTS.toNat) (written : Written yQty yFactor)
    (alive : adds.toNat ≠ 0 → 0 < s.factor.toNat) (same : y ≠ 0 → after.factor = s.factor)
    (mine : y ≠ 0 → f = after.factor) : heldOf after y f = heldOf s yQty yFactor + adds.toNat ∧ Written y f := by
  have eP : PARTS.toNat = 1000000 := rfl
  have q := heldOf_parts s written
  have live : y ≠ 0 → 0 < after.factor.toNat := fun n => by
    rw [same n]
    refine Nat.pos_of_ne_zero fun z => ?_
    have none : adds.toNat = 0 := Classical.byContradiction fun c => by
      have := alive c
      omega
    have : partsNat s.factor yQty yFactor = 0 := by simp [partsNat, z]
    refine n (UInt64.toNat_inj.mp (show _ = 0 from ?_))
    simp [added, this, none]
  exact ⟨by rw [held_written mine live, added, Nat.add_mul_div_right _ _ (by omega), q], written_live mine live⟩

/-- The parts of the split, for both traders. -/
theorem split_parts (qty short long : UInt64) (buyer : Bool) : let s := split qty short long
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

theorem recount_some {n a b a' b' r : UInt64} (h : (recount n a b a' b').eval = .ok r)
    (some : a' ≠ 0 ∨ b' ≠ 0) : r ≠ 0 := by
  simp only [recount, Scalar.eval_ok_bind] at h
  obtain ⟨fewer, -, h⟩ := h
  have e := (checkedAdd_exact h).2.2
  have two : 1 ≤ (count a' + count b').toNat := by
    unfold count
    by_cases x : a' = 0 <;> by_cases y : b' = 0
    · exact absurd some (by simp [x, y])
    all_goals simp [x, y]
  intro z
  subst z
  rw [show (0 : UInt64).toNat = 0 from rfl] at e
  omega

/-- The two moves of a fill, and what both traders hold before it. -/
structure Sides (m m' : Book) (a b a' b' : Position) (heldShort heldLong qty : UInt64) : Prop where
  run : ∃ long short : Side, ∃ sold bought covered shorted : UInt64,
    Moved m.long long b.long b.factor heldLong ((split qty heldShort heldLong).takenOff false) a.long a.factor
      ((split qty heldShort heldLong).charged true) sold bought ∧
    Moved m.short short a.short a.factor heldShort ((split qty heldShort heldLong).takenOff true) b.short b.factor
      ((split qty heldShort heldLong).charged false) covered shorted ∧
    (recount m.holdersLong a.long b.long bought sold).eval = .ok m'.holdersLong ∧
    (recount m.holdersShort a.short b.short covered shorted).eval = .ok m'.holdersShort ∧
    m'.long = closed long m'.holdersLong m'.holdersShort ∧ m'.short = closed short m'.holdersShort m'.holdersLong ∧
    (a'.long = bought ∧ a'.short = covered ∧ b'.long = sold ∧ b'.short = shorted) ∧
    a'.factor = (sideOf m' bought covered).factor ∧ b'.factor = (sideOf m' sold shorted).factor
  shortIs : heldShort.toNat = heldOf m.short a.short a.factor
  longIs : heldLong.toNat = heldOf m.long b.long b.factor

/-- The two sides of the market each had one of the two take off and the other add. -/
theorem sides_moved {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ heldShort heldLong : UInt64, (contractsDown m.short.factor a.short a.factor).eval = .ok heldShort ∧
      (contractsDown m.long.factor b.long b.factor).eval = .ok heldLong ∧
      Sides m m' a b a' b' heldShort heldLong o.qty := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, long, short, hs, hl, -, -, -, -, -, mvL, mvS,
    -, -, -, -, pa, pb, -, -, -, -, -, -, -, rl, rs, -, mL, mS⟩ := (fill_ok h).parts
  have shortIs := heldOf_ok sound.within.2.1.written hs
  have longIs := heldOf_ok sound.within.2.2.1.written hl
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL := move_ok (by
    have := move_few sound.within.2.2.1 hl
    omega) mvL
  have movedS := move_ok (by
    have := move_few sound.within.2.1 hs
    omega) mvS
  exact ⟨heldShort, heldLong, hs, hl, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, rl, rs, mL, mS,
    ⟨pa.size.1, pa.size.2, pb.size.1, pb.size.2⟩, pa.factor, pb.factor⟩, shortIs, longIs⟩

/-- Each of the two stands on at most one side afterwards. -/
theorem one_side_after {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (a'.long = 0 ∨ a'.short = 0) ∧ (b'.long = 0 ∨ b'.short = 0) := by
  obtain ⟨heldShort, heldLong, -, -, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, -, -, -, -,
    ⟨as, ass, bs, bss⟩, -, -⟩, shortIs, longIs⟩ := sides_moved h sound
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
  have nothing (s : Side) (factor held removes : UInt64) (is : held.toNat = heldOf s 0 factor)
      (le : removes.toNat ≤ held.toNat) : removes = held := by
    rw [heldOf_zero] at is
    exact UInt64.toNat_inj.mp (by omega)
  have noParts (f g : UInt64) : partsNat f 0 g = 0 := by simp [partsNat]
  rw [as, ass, bs, bss]
  constructor
  · rcases sound.oneSide.1 with l | s
    · by_cases adds : ((split o.qty heldShort heldLong).charged true).toNat = 0
      · refine .inl (zero _ ?_)
        simp [movedL.added, l, noParts, adds]
      · have whole := bt.2.2 (Nat.pos_of_ne_zero adds)
        exact .inr (movedS.all (UInt64.toNat_inj.mp whole))
    · rw [s] at shortIs
      exact .inr (movedS.all (nothing _ _ _ _ shortIs bt.2.1))
  · rcases sound.oneSide.2 with l | s
    · rw [l] at longIs
      exact .inl (movedL.all (nothing _ _ _ _ longIs bf.2.1))
    · by_cases adds : ((split o.qty heldShort heldLong).charged false).toNat = 0
      · refine .inr (zero _ ?_)
        simp [movedS.added, s, noParts, adds]
      · have whole := bf.2.2 (Nat.pos_of_ne_zero adds)
        exact .inl (movedL.all (UInt64.toNat_inj.mp whole))

/-- What the four hold after the fill, in contracts, and that what is written for them is on a side that is there. -/
theorem held_after {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) {heldShort heldLong : UInt64}
    (hs : (contractsDown m.short.factor a.short a.factor).eval = .ok heldShort)
    (hl : (contractsDown m.long.factor b.long b.factor).eval = .ok heldLong) :
    let s := split o.qty heldShort heldLong
    heldOf m'.long a'.long a'.factor = heldOf m.long a.long a.factor + (s.charged true).toNat ∧
    heldOf m'.short a'.short a'.factor = heldOf m.short a.short a.factor - (s.takenOff true).toNat ∧
    heldOf m'.long b'.long b'.factor = heldOf m.long b.long b.factor - (s.takenOff false).toNat ∧
    heldOf m'.short b'.short b'.factor = heldOf m.short b.short b.factor + (s.charged false).toNat ∧
    (Written a'.long a'.factor ∧ Written a'.short a'.factor) ∧
    (Written b'.long b'.factor ∧ Written b'.short b'.factor) := by
  intro s
  have one := one_side_after h sound
  obtain ⟨heldShort', heldLong', hs', hl', ⟨long, short, sold, bought, covered, shorted, movedL, movedS, rl, rs, mL,
    mS, ⟨as, ass, bs, bss⟩, fa, fb⟩, shortIs, longIs⟩ := sides_moved h sound
  obtain rfl : heldShort' = heldShort := Except.ok.inj (hs'.symm.trans hs)
  obtain rfl : heldLong' = heldLong := Except.ok.inj (hl'.symm.trans hl)
  have bt := split_parts o.qty heldShort' heldLong' true
  have bf := split_parts o.qty heldShort' heldLong' false
  have ct := split_cross o.qty heldShort' heldLong' true
  have cf := split_cross o.qty heldShort' heldLong' false
  have opensLive := (fill_ok h).parts
  obtain ⟨hs2, hl2, -, -, -, -, -, -, -, -, -, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, live, -⟩ :=
    opensLive
  obtain rfl : hs2 = heldShort' := Except.ok.inj (e1.symm.trans hs)
  obtain rfl : hl2 = heldLong' := Except.ok.inj (e2.symm.trans hl)
  dsimp only at bt bf ct cf live
  simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] at bt bf ct cf
  have keepL : bought ≠ 0 ∨ sold ≠ 0 → m'.long.factor = m.long.factor := fun some => by
    rw [mL]
    change (if m'.holdersLong = 0 then FACTOR_ONE else long.factor) = _
    rw [ite_eq_right (recount_some rl some), movedL.factor]
  have keepS : covered ≠ 0 ∨ shorted ≠ 0 → m'.short.factor = m.short.factor := fun some => by
    rw [mS]
    change (if m'.holdersShort = 0 then FACTOR_ONE else short.factor) = _
    rw [ite_eq_right (recount_some rs some), movedS.factor]
  -- who adds, adds on a side that is not put out
  have aliveL : (s.charged true).toNat ≠ 0 → 0 < m.long.factor.toNat := fun n => by
    refine Nat.pos_of_ne_zero fun z => ?_
    have f0 : m.long.factor = 0 := UInt64.toNat_inj.mp z
    have held : (split o.qty hs2 hl2).opens = 0 := live.resolve_right fun c => c.1 f0
    have none : hl2.toNat = 0 := by
      rw [longIs]
      simp [heldOf, z]
    rw [held] at ct
    rw [show (0 : UInt64).toNat = 0 from rfl] at ct
    exact n (show ((split o.qty hs2 hl2).charged true).toNat = 0 by omega)
  have aliveS : (s.charged false).toNat ≠ 0 → 0 < m.short.factor.toNat := fun n => by
    refine Nat.pos_of_ne_zero fun z => ?_
    have f0 : m.short.factor = 0 := UInt64.toNat_inj.mp z
    have held : (split o.qty hs2 hl2).opens = 0 := live.resolve_right fun c => c.2 f0
    have none : hs2.toNat = 0 := by
      rw [shortIs]
      simp [heldOf, z]
    rw [held] at cf
    rw [show (0 : UInt64).toNat = 0 from rfl] at cf
    exact n (show ((split o.qty hs2 hl2).charged false).toNat = 0 by omega)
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
  rw [as, ass, bs, bss]
  have al := held_on movedL.added sound.within.1.written aliveL (fun n => keepL (.inl n)) fA.1
  have as_ := held_off movedS.all movedS.rest shortIs sound.within.2.1.written bt.2.1 (fun n => keepS (.inl n)) fA.2
  have bl := held_off movedL.all movedL.rest longIs sound.within.2.2.1.written bf.2.1 (fun n => keepL (.inr n)) fB.1
  have bs_ := held_on movedS.added sound.within.2.2.2.written aliveS (fun n => keepS (.inr n)) fB.2
  exact ⟨al.1, as_.1, bl.1, bs_.1, ⟨al.2, as_.2⟩, bl.2, bs_.2⟩

/-- What is written for the two after the fill is on a side that is there. -/
theorem written_after {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    Written (a'.long + a'.short) a'.factor ∧ Written (b'.long + b'.short) b'.factor := by
  obtain ⟨heldShort, heldLong, hs, hl, -⟩ := sides_moved h sound
  obtain ⟨-, -, -, -, wa, wb⟩ := held_after h sound hs hl
  have one := one_side_after h sound
  have each {x : Position} (one : x.long = 0 ∨ x.short = 0) (w : Written x.long x.factor ∧ Written x.short x.factor) :
      Written (x.long + x.short) x.factor := by
    rcases one with z | z
    · rw [z, UInt64.zero_add]
      exact w.2
    · rw [z, UInt64.add_zero]
      exact w.1
  exact ⟨each one.1 wa, each one.2 wb⟩

/-- Whoever adds contracts is counted as a holder afterwards. -/
theorem holders_left {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) {heldShort heldLong : UInt64}
    (hs : (contractsDown m.short.factor a.short a.factor).eval = .ok heldShort)
    (hl : (contractsDown m.long.factor b.long b.factor).eval = .ok heldLong)
    (some : ((split o.qty heldShort heldLong).charged true).toNat ≠ 0 ∨
      ((split o.qty heldShort heldLong).charged false).toNat ≠ 0) :
    ¬(m'.holdersLong = 0 ∧ m'.holdersShort = 0) := by
  obtain ⟨heldShort', heldLong', hs', hl', ⟨long, short, sold, bought, covered, shorted, movedL, movedS, rl, rs, -, -,
    -, -, -⟩, -, -⟩ := sides_moved h sound
  obtain rfl : heldShort' = heldShort := Except.ok.inj (hs'.symm.trans hs)
  obtain rfl : heldLong' = heldLong := Except.ok.inj (hl'.symm.trans hl)
  have eP : PARTS.toNat = 1000000 := rfl
  have added {y : UInt64} {n adds : Nat} (e : y.toNat = n + adds * PARTS.toNat) (c : adds ≠ 0) : y ≠ 0 := fun z => by
    rw [z, show (0 : UInt64).toNat = 0 from rfl, eP] at e
    omega
  intro none
  rcases some with c | c
  · exact recount_some rl (.inl (added movedL.added c)) none.1
  · exact recount_some rs (.inr (added movedS.added c)) none.2

/-- **Positions move by the quantity** (2), exactly, and **open interest** changes by what was opened minus what both
    sides closed (7). When nobody is left, no contract is counted. -/
theorem moves {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ closes opens : Nat, closes + opens ≤ o.qty.toNat ∧
      closes = min o.qty.toNat (min (heldOf m.short a.short a.factor) (heldOf m.long b.long b.factor)) ∧
      opens = o.qty.toNat - closes - min (o.qty.toNat - closes)
        (max (heldOf m.short a.short a.factor) (heldOf m.long b.long b.factor) - closes) ∧
      (if m'.holdersLong = 0 ∧ m'.holdersShort = 0 then m'.long.contracts = 0 ∧ m'.short.contracts = 0 else
        m'.long.contracts.toNat + closes = m.long.contracts.toNat + opens ∧
        m'.short.contracts.toNat + closes = m.short.contracts.toNat + opens) ∧
      position m' a' = position m a + o.qty.toNat ∧ position m' b' = position m b - o.qty.toNat := by
  obtain ⟨heldShort, heldLong, hs, hl, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, -, -, mL, mS, -,
    -, -⟩, shortIs, longIs⟩ := sides_moved h sound
  obtain ⟨c, ov, sum⟩ := split_ok o.qty heldShort heldLong
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  have ct := split_cross o.qty heldShort heldLong true
  have cf := split_cross o.qty heldShort heldLong false
  obtain ⟨g1, g2, g3, g4, -⟩ := held_after h sound hs hl
  dsimp only at bt bf c ov sum ct cf
  simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] at bt bf ct cf
  refine ⟨(split o.qty heldShort heldLong).closes.toNat, (split o.qty heldShort heldLong).opens.toNat, by omega,
    by rw [c, shortIs, longIs], ?_, ?_, ?_, ?_⟩
  · rw [← shortIs, ← longIs]
    omega
  · split
    · next none =>
      rw [mL, mS]
      exact ⟨ite_eq_left none, ite_eq_left none.symm⟩
    · next some =>
      have eL : m'.long.contracts = long.contracts := by
        rw [mL]
        exact ite_eq_right some
      have eS : m'.short.contracts = short.contracts := by
        rw [mS]
        exact ite_eq_right fun c => some c.symm
      have longs := movedL.contracts
      have shorts := movedS.contracts
      rw [eL, eS]
      omega
  · unfold position
    rw [g1, g2, ← shortIs]
    omega
  · unfold position
    rw [g3, g4, ← longIs]
    omega

/-- **Only reduce** (1): a buyer who is short at least the quantity ends without a long, and a seller who is long at
    least the quantity ends without a short. -/
theorem only_reduce {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (o.qty.toNat ≤ heldOf m.short a.short a.factor → a'.long = 0) ∧
      (o.qty.toNat ≤ heldOf m.long b.long b.factor → b'.short = 0) := by
  obtain ⟨heldShort, heldLong, -, -, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, -, -, -, -,
    ⟨as, -, -, bss⟩, -, -⟩, shortIs, longIs⟩ := sides_moved h sound
  have bt := split_parts o.qty heldShort heldLong true
  have bf := split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have noParts (f g : UInt64) : partsNat f 0 g = 0 := by simp [partsNat]
  have pos : 0 < o.qty.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, q, -⟩ := (fill_ok h).parts
    exact UInt64.lt_iff_toNat_lt.mp q
  constructor
  · intro some
    rw [← shortIs] at some
    have z : ((split o.qty heldShort heldLong).charged true).toNat = 0 := by omega
    have flat : a.long = 0 := sound.oneSide.1.resolve_right fun e => by
      rw [e, heldOf_zero] at shortIs
      omega
    rw [as]
    refine UInt64.toNat_inj.mp (show _ = 0 from ?_)
    simp [movedL.added, flat, noParts, z]
  · intro some
    rw [← longIs] at some
    have z : ((split o.qty heldShort heldLong).charged false).toNat = 0 := by omega
    have flat : b.short = 0 := sound.oneSide.2.resolve_left fun e => by
      rw [e, heldOf_zero] at longIs
      omega
    rw [bss]
    refine UInt64.toNat_inj.mp (show _ = 0 from ?_)
    simp [movedS.added, flat, noParts, z]

/-! ### The market's counts (11) -/

/-- 1 for a size that is not 0. A position's size on one side counts among that side's holders; the sum of its two sizes
    counts among the market's open positions. -/
def counted (qty : UInt64) : Nat := if qty = 0 then 0 else 1

private theorem recount_counts {n a b a' b' r : UInt64} (h : (recount n a b a' b').eval = .ok r) :
    r.toNat + counted a + counted b = n.toNat + counted a' + counted b' := by
  simp only [recount, Scalar.eval_ok_bind] at h
  obtain ⟨fewer, h1, h2⟩ := h
  have one (u : UInt64) : (count u).toNat = counted u := by
    unfold count counted
    split <;> rfl
  have small (u : UInt64) : counted u ≤ 1 := by
    unfold counted
    split <;> omega
  have two (u v : UInt64) : (count u + count v).toNat = counted u + counted v := by
    have := small u
    have := small v
    rw [add_toNat (by rw [one, one]; omega), one, one]
  obtain ⟨le, -, e1⟩ := checkedSub_exact h1
  have e2 := (checkedAdd_exact h2).2.2
  rw [two] at e1 e2
  have le' := UInt64.le_iff_toNat_le.mp le
  rw [two] at le'
  omega

/-- **The market's counts follow the two positions** (11): the count of open positions and the holders of both sides
    change by exactly what the two traders' positions change. A flat position is not counted. -/
theorem fill_counts {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    m'.openLegs.toNat + counted (a.long + a.short) + counted (b.long + b.short) =
      m.openLegs.toNat + counted (a'.long + a'.short) + counted (b'.long + b'.short) ∧
    m'.holdersLong.toNat + counted a.long + counted b.long =
      m.holdersLong.toNat + counted a'.long + counted b'.long ∧
    m'.holdersShort.toNat + counted a.short + counted b.short =
      m.holdersShort.toNat + counted a'.short + counted b'.short := by
  obtain ⟨_, _, _, _, _, sold, bought, covered, shorted, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, pa, pb, -, -, -, -,
    -, -, -, rl, rs, legs, -⟩ := (fill_ok h).parts
  rw [pa.size.1, pa.size.2, pb.size.1, pb.size.2]
  have l := recount_counts rl
  have s := recount_counts rs
  have n := recount_counts legs
  exact ⟨n, by omega, by omega⟩

end Percolator.Core.Proofs.TradeEffects
