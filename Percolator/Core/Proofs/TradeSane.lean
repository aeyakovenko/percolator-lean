import Percolator.Core.Proofs.ExactSums
import Percolator.Core.Proofs.TradeKinds

/-!
# After a fill, no contract is without a holder, and nobody else's factor moved (for `Sane`)

A position that a fill writes has at most the exact size that it had, with what it adds and without what it takes off.
So the exact sizes of all positions on a side stay within the contracts that the market counts there. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.ExactSums (own held)

/-! ### One side of a fill, exactly -/

theorem floor_le {n d : Nat} (pos : 0 < d) : ((n / d : Nat) : Rat) ≤ (n : Rat) / (d : Rat) := by
  have dr : (0 : Rat) < d := Rat.natCast_pos.mpr pos
  have le : ((n / d : Nat) : Rat) * (d : Rat) ≤ n := by
    rw [← Rat.natCast_mul, Rat.natCast_le_natCast]
    exact Nat.div_mul_le_self _ _
  exact Rat.not_lt.mp fun above => Rat.not_lt.mpr le ((Rat.div_lt_iff dr).mp above)

/-- The exact size, in contracts, of `qty` written at `factor` on a side with factor `sideFactor`. -/
def size (sideFactor qty factor : UInt64) : Rat :=
  ((qty.toNat * sideFactor.toNat : Nat) : Rat) / ((factor.toNat * Audit.PARTS : Nat) : Rat)

theorem parts_le (sideFactor qty factor : UInt64) (written : Proofs.Settle.Written qty factor) :
    (Proofs.TradeSides.partsNat sideFactor qty factor : Rat) ≤ size sideFactor qty factor * (Audit.PARTS : Rat) := by
  unfold Proofs.TradeSides.partsNat size
  rcases written with z | pos
  · have z' : qty.toNat = 0 := by rw [z]; rfl
    rw [z', Nat.zero_mul, Nat.zero_div, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul, Rat.zero_mul]
    exact Rat.le_refl
  · rw [Nat.max_eq_left pos]
    have f : (factor.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
    have p : (Audit.PARTS : Rat) ≠ 0 := by decide +kernel
    have same : ((qty.toNat * sideFactor.toNat : Nat) : Rat) / (factor.toNat : Rat) =
        ((qty.toNat * sideFactor.toNat : Nat) : Rat) / ((factor.toNat * Audit.PARTS : Nat) : Rat) *
          (Audit.PARTS : Rat) := by
      rw [Rat.natCast_mul factor.toNat]
      grind
    rw [← same]
    exact floor_le pos

/-- What the two have on a side afterwards, in contracts: at most what they had, and what the side's count gained. -/
theorem moved_exact {s s' : Impl.Settle.Side} {xQty xFactor held removes yQty yFactor adds x y : UInt64}
    (mv : Proofs.TradeSides.Moved s s' xQty xFactor held removes yQty yFactor adds x y)
    (hx : held.toNat = Proofs.TradeEffects.heldOf s xQty xFactor) (wx : Proofs.Settle.Written xQty xFactor)
    (wy : Proofs.Settle.Written yQty yFactor) :
    (x.toNat : Rat) / (Audit.PARTS : Rat) + (y.toNat : Rat) / (Audit.PARTS : Rat) + (s.contracts.toNat : Rat) ≤
      size s.factor xQty xFactor + size s.factor yQty yFactor + (s'.contracts.toNat : Rat) := by
  have pp : (0 : Rat) < (Audit.PARTS : Rat) := by decide +kernel
  have million : Percolator.PARTS.toNat = Audit.PARTS := rfl
  have count : (s'.contracts.toNat : Rat) + removes.toNat = s.contracts.toNat + adds.toNat := by
    rw [← Rat.natCast_add, ← Rat.natCast_add, mv.contracts]
  have ys : (y.toNat : Rat) ≤ (size s.factor yQty yFactor + adds.toNat) * (Audit.PARTS : Rat) := by
    have := parts_le s.factor yQty yFactor wy
    rw [mv.added, million, Rat.natCast_add, Rat.natCast_mul]
    grind
  have xs : (x.toNat : Rat) + removes.toNat * (Audit.PARTS : Rat) ≤
      size s.factor xQty xFactor * (Audit.PARTS : Rat) := by
    have whole := parts_le s.factor xQty xFactor wx
    by_cases all : removes = held
    · have z : x.toNat = 0 := by rw [mv.all all]; rfl
      have h : removes.toNat * Audit.PARTS ≤ Proofs.TradeSides.partsNat s.factor xQty xFactor := by
        rw [all, hx, ← Proofs.TradeEffects.heldOf_parts s wx, million]
        exact Nat.div_mul_le_self _ _
      have h' : (removes.toNat : Rat) * (Audit.PARTS : Rat) ≤
          (Proofs.TradeSides.partsNat s.factor xQty xFactor : Rat) := by
        rw [← Rat.natCast_mul, Rat.natCast_le_natCast]
        exact h
      rw [z, show ((0 : Nat) : Rat) = 0 from rfl]
      grind
    · have e := mv.rest all
      rw [million] at e
      rw [← Rat.natCast_mul, ← Rat.natCast_add, e]
      exact whole
  have xr : (x.toNat : Rat) / (Audit.PARTS : Rat) ≤ size s.factor xQty xFactor - removes.toNat := by
    refine Rat.not_lt.mp fun above => ?_
    have := (Rat.lt_div_iff pp).mp above
    grind
  have yr : (y.toNat : Rat) / (Audit.PARTS : Rat) ≤ size s.factor yQty yFactor + adds.toNat := by
    refine Rat.not_lt.mp fun above => ?_
    have := (Rat.lt_div_iff pp).mp above
    grind
  grind

/-! ### What a record holds, exactly -/

theorem record_exact (m : Rec.Market) (l : Rec.Leg) :
    exactOn SIDE_LONG m l = size m.factorLong (positionOf l).long (positionOf l).factor ∧
      exactOn SIDE_SHORT m l = size m.factorShort (positionOf l).short (positionOf l).factor := by
  have nothing (s f : UInt64) : size s 0 f = 0 := by
    unfold size
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def,
      Rat.zero_mul]
  have ne : (SIDE_SHORT == SIDE_LONG) = false := by decide
  have d : SIDE_SHORT ≠ SIDE_LONG := by decide
  unfold exactOn positionOf
  dsimp only
  constructor
  · by_cases h : l.side = SIDE_LONG
    · rw [ite_eq_left h, ite_eq_left h]
      unfold size sideFactor
      simp only [h, beq_self_eq_true, ite_true, Rat.natCast_mul]
    · rw [ite_eq_right h, ite_eq_right h, nothing]
  · by_cases h : l.side = SIDE_SHORT
    · rw [ite_eq_left h, ite_eq_left h]
      unfold size sideFactor
      simp only [h, ne, Bool.false_eq_true, ite_false, Rat.natCast_mul]
    · rw [ite_eq_right h, ite_eq_right h, nothing]

theorem exact_read {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (m : Rec.Market) :
    own c p k (exactOn SIDE_LONG m) = size m.factorLong (read c p k).long (read c p k).factor ∧
      own c p k (exactOn SIDE_SHORT m) = size m.factorShort (read c p k).short (read c p k).factor := by
  change ((legsIn c p k).map (exactOn SIDE_LONG m)).sum = _ ∧ ((legsIn c p k).map (exactOn SIDE_SHORT m)).sum = _
  have nothing (s f : UInt64) : size s 0 f = 0 := by
    unfold size
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def,
      Rat.zero_mul]
  unfold read
  rcases one_record (k := k) sane is with e | ⟨l, e, -, -⟩
  · simp only [e, List.map_nil, List.sum_nil, nothing, and_self]
  · simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    exact record_exact m l

/-- The same after a call has written a position, from what is stored. -/
theorem exact_stored {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (oneSide : y.long = 0 ∨ y.short = 0) (m : Rec.Market) :
    own c p k (exactOn SIDE_LONG m) = size m.factorLong y.long y.factor ∧
      own c p k (exactOn SIDE_SHORT m) = size m.factorShort y.short y.factor := by
  change ((legsIn c p k).map (exactOn SIDE_LONG m)).sum = _ ∧ ((legsIn c p k).map (exactOn SIDE_SHORT m)).sum = _
  have nothing (s f : UInt64) : size s 0 f = 0 := by
    unfold size
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def,
      Rat.zero_mul]
  unfold Stored at stored
  split at stored
  · rename_i gone
    have e : legsIn c p k = [] := stored
    simp only [e, List.map_nil, List.sum_nil, gone.1, gone.2.1, nothing, and_self]
  · obtain ⟨l, e, holds⟩ := stored
    have e' : legsIn c p k = [l] := e
    obtain ⟨-, long, short, factor⟩ := stored_record holds oneSide
    simp only [e', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    rw [← long, ← short, ← factor]
    exact record_exact m l

/-- A size at the side's own factor, written at that factor, is the quantity. -/
theorem size_same {s q f : UInt64} (h : q = 0 ∨ f = s ∧ 0 < f.toNat) :
    size s q f = (q.toNat : Rat) / (Audit.PARTS : Rat) := by
  unfold size
  rcases h with z | ⟨rfl, live⟩
  · have z' : q.toNat = 0 := by rw [z]; rfl
    rw [z', Nat.zero_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.div_def, Rat.zero_mul,
      Rat.zero_mul]
  · have a : (f.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr live)
    have p : (Audit.PARTS : Rat) ≠ 0 := by decide +kernel
    rw [Rat.natCast_mul, Rat.natCast_mul]
    grind

/-! ### The market of a fill -/

/-- What a fill did to the counts and factors, and to the exact sizes of the two. -/
structure Room (d : Deal) (f : Fill) : Prop where
  long : (marketAt d.after f.market).holdersLong ≠ 0 →
    (marketAt d.after f.market).factorLong = (marketAt d.before f.market).factorLong ∧
    own d.after d.a f.market (exactOn SIDE_LONG (marketAt d.after f.market)) +
      own d.after d.b f.market (exactOn SIDE_LONG (marketAt d.after f.market)) +
      ((marketAt d.before f.market).oiLong.toNat : Rat) ≤
    ((marketAt d.after f.market).oiLong.toNat : Rat) +
      own d.before d.a f.market (exactOn SIDE_LONG (marketAt d.before f.market)) +
      own d.before d.b f.market (exactOn SIDE_LONG (marketAt d.before f.market))
  short : (marketAt d.after f.market).holdersShort ≠ 0 →
    (marketAt d.after f.market).factorShort = (marketAt d.before f.market).factorShort ∧
    own d.after d.a f.market (exactOn SIDE_SHORT (marketAt d.after f.market)) +
      own d.after d.b f.market (exactOn SIDE_SHORT (marketAt d.after f.market)) +
      ((marketAt d.before f.market).oiShort.toNat : Rat) ≤
    ((marketAt d.after f.market).oiShort.toNat : Rat) +
      own d.before d.a f.market (exactOn SIDE_SHORT (marketAt d.before f.market)) +
      own d.before d.b f.market (exactOn SIDE_SHORT (marketAt d.before f.market))

theorem room {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) : Room d f := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have after := Proofs.TradeEffects.one_side_after fd.run so
  have placed := Proofs.TradeEffects.fill_placed fd.run so
  obtain ⟨heldShort, heldLong, hs, hl, ⟨long, short, sold, bought, covered, shorted, movedL, movedS, -, -, mL, mS,
    ⟨as, ass, bs, bss⟩, -, -⟩, -, -⟩ := Proofs.TradeEffects.sides_moved fd.run so
  have w1 := so.within
  have eS := Proofs.TradeEffects.heldOf_ok w1.2.1.written hs
  have eL := Proofs.TradeEffects.heldOf_ok w1.2.2.1.written hl
  have market : marketAt d.after f.market = marketWith (f.m d.before) m' := fd.market
  have old : marketAt d.before f.market = f.m d.before := rfl
  have eb (m : Rec.Market) := exact_read (k := f.market) sane isB.1 m
  have es (m : Rec.Market) := exact_read (k := f.market) sane isB.2 m
  have nb (m : Rec.Market) := exact_stored (y := { a' with lock := lockB }) fd.buyer after.1 m
  have ns (m : Rec.Market) := exact_stored (y := { b' with lock := lockS }) fd.seller after.2 m
  have swap (g g' : Rec.Leg → Rat) (r : Rat) (x : Rat)
      (h : own d.after f.buyer f.market g + own d.after f.seller f.market g + r ≤
        x + own d.before f.buyer f.market g' + own d.before f.seller f.market g') :
      own d.after d.a f.market g + own d.after d.b f.market g + r ≤
        x + own d.before d.a f.market g' + own d.before d.b f.market g' := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h <;> grind
  constructor
  · intro held
    rw [market] at held ⊢
    change m'.holdersLong ≠ 0 at held
    have factor : m'.long.factor = (bookOf (f.m d.before)).long.factor := by
      rw [mL]
      change (if m'.holdersLong = 0 then Percolator.FACTOR_ONE else long.factor) = _
      rw [ite_eq_right held, movedL.factor]
    have count : m'.long.contracts = long.contracts := by
      rw [mL]
      change (if m'.holdersLong = 0 ∧ m'.holdersShort = 0 then 0 else long.contracts) = _
      rw [ite_eq_right fun z => held z.1]
    refine ⟨factor, swap _ _ _ _ ?_⟩
    rw [(nb _).1, (ns _).1, old, (eb _).1, (es _).1]
    change size m'.long.factor a'.long a'.factor + size m'.long.factor b'.long b'.factor +
        ((bookOf (f.m d.before)).long.contracts.toNat : Rat) ≤ (m'.long.contracts.toNat : Rat) +
      size (bookOf (f.m d.before)).long.factor (read d.before f.buyer f.market).long
        (read d.before f.buyer f.market).factor +
      size (bookOf (f.m d.before)).long.factor (read d.before f.seller f.market).long
        (read d.before f.seller f.market).factor
    have mv := moved_exact movedL eL
      w1.2.2.1.written w1.1.written
    rw [count, factor]
    have same (y : Position) (mem_ : y ∈ [a', b']) (one : y.long = 0 ∨ y.short = 0) :
        size (bookOf (f.m d.before)).long.factor y.long y.factor = (y.long.toNat : Rat) / (Audit.PARTS : Rat) := by
      refine size_same ?_
      by_cases z : y.long = 0
      · exact .inl z
      have z' := one.resolve_left z
      have e := (placed y mem_).2
      unfold Proofs.TradeFill.sideOf at e
      dsimp only at e
      simp only [Proofs.TradeFill.pick_eq, ite_eq_right z] at e
      refine .inr ⟨e.1.trans factor, ?_⟩
      rcases e.2.1 with none | pos
      · rw [z', UInt64.add_zero] at none
        exact absurd none z
      · exact pos
    rw [same a' List.mem_cons_self after.1, same b' (by simp) after.2, as, bs]
    grind
  · intro held
    rw [market] at held ⊢
    change m'.holdersShort ≠ 0 at held
    have factor : m'.short.factor = (bookOf (f.m d.before)).short.factor := by
      rw [mS]
      change (if m'.holdersShort = 0 then Percolator.FACTOR_ONE else short.factor) = _
      rw [ite_eq_right held, movedS.factor]
    have count : m'.short.contracts = short.contracts := by
      rw [mS]
      change (if m'.holdersShort = 0 ∧ m'.holdersLong = 0 then 0 else short.contracts) = _
      rw [ite_eq_right fun z => held z.1]
    refine ⟨factor, swap _ _ _ _ ?_⟩
    rw [(nb _).2, (ns _).2, old, (eb _).2, (es _).2]
    change size m'.short.factor a'.short a'.factor + size m'.short.factor b'.short b'.factor +
        ((bookOf (f.m d.before)).short.contracts.toNat : Rat) ≤ (m'.short.contracts.toNat : Rat) +
      size (bookOf (f.m d.before)).short.factor (read d.before f.buyer f.market).short
        (read d.before f.buyer f.market).factor +
      size (bookOf (f.m d.before)).short.factor (read d.before f.seller f.market).short
        (read d.before f.seller f.market).factor
    have mv := moved_exact movedS eS w1.2.1.written w1.2.2.2.written
    rw [count, factor]
    have same (y : Position) (mem_ : y ∈ [a', b']) (one : y.long = 0 ∨ y.short = 0) :
        size (bookOf (f.m d.before)).short.factor y.short y.factor = (y.short.toNat : Rat) / (Audit.PARTS : Rat) := by
      refine size_same ?_
      by_cases z : y.short = 0
      · exact .inl z
      have z' := one.resolve_right z
      have e := (placed y mem_).2
      unfold Proofs.TradeFill.sideOf at e
      dsimp only at e
      simp only [Proofs.TradeFill.pick_eq, ite_eq_left z', ite_eq_right z] at e
      refine .inr ⟨e.1.trans factor, ?_⟩
      rcases e.2.1 with none | pos
      · rw [z', UInt64.zero_add] at none
        exact absurd none z
      · exact pos
    rw [same a' List.mem_cons_self after.1, same b' (by simp) after.2, ass, bss]
    grind

end Percolator.Core.Proofs.TradeDone
