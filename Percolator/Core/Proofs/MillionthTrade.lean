import Percolator.Core.Proofs.MillionthArith
import Percolator.Core.Proofs.MillionthFill
import Percolator.Core.Proofs.TradeShows
import Percolator.Core.Proofs.TradeSentences
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TradeSignedDone

/-!
# A trade costs a position at most a millionth of a contract

For every portfolio, the two traders' included: a position that stays on its side, at the same side factor, keeps its
fraction of a contract up to a millionth.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Millionth

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeDone

/-- A portfolio holds each market at most once. -/
theorem one_leg {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l l' : Rec.Leg} (here : l ∈ positions c p) (there : l' ∈ positions c p) (same : l'.market = l.market) :
    l' = l := by
  have rules := sane.2.1 p is
  refine TradeSignedDone.same_entry rules.2.2.1 there here ?_
  rw [(rules.2.2.2 l' there).2.1, (rules.2.2.2 l here).2.1, same]

theorem trade_rewritten {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p)
    {l l' : Rec.Leg} (here : l ∈ sided d.before p) (there : l' ∈ sided d.after p) (market : l'.market = l.market)
    (side : l'.side = l.side) :
    (l'.qty = l.qty ∧ l'.factor = l.factor) ∨ (l'.factor = sideFactor l (marketAt d.before l.market) ∧
      ∃ n : Int, (l'.qty.toNat : Int) =
        (l.qty.toNat * (sideFactor l (marketAt d.before l.market)).toNat / l.factor.toNat : Nat)
          + n * (Audit.PARTS : Int)) := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp here
  have live : l.side ≠ SIDE_FLAT := of_decide_eq_true live
  have mem' : l' ∈ positions d.after p := (List.mem_filter.mp there).1
  have untouched : l' ∈ positions d.before p → (l'.qty = l.qty ∧ l'.factor = l.factor) := fun was => by
    rw [one_leg sane is mem was market]
    exact ⟨rfl, rfl⟩
  by_cases one : p = d.a ∨ p = d.b
  rotate_left
  · have out : p ∉ d.fills.map (·.market) := fun traded => by
      obtain ⟨f, fm, rfl⟩ := List.mem_map.mp traded
      have long := (done.markets f fm).1.2.1
      rw [is.2.1] at long
      exact absurd long (by decide)
    have same : d.after.acctOrEmpty p = d.before.acctOrEmpty p :=
      TradeDone.kept done (.inl is.1) (fun e => one (.inl e)) (fun e => one (.inr e)) out
    refine .inl (untouched ?_)
    unfold positions at mem' ⊢
    rwa [same] at mem'
  have inLegs : l' ∈ legsIn d.after p l'.market := List.mem_filter.mpr ⟨mem', decide_eq_true rfl⟩
  by_cases traded : l.market ∈ d.fills.map (·.market)
  rotate_left
  · have others : legsIn d.after p l.market = legsIn d.before p l.market := by
      obtain ⟨oA, oB, rs, x, y, -, -, -, written⟩ := done.calculation
      rcases one with rfl | rfl
      · exact written.first.others _ traded
      · exact written.second.others _ traded
    rw [market, others] at inLegs
    exact .inl (untouched (List.mem_filter.mp inLegs).1)
  obtain ⟨f, fm, at_⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done fm
  have so := TradeDone.sound done sane fm
  have both := fill_rewrites fd.run so
  have sides := Proofs.TradeEffects.one_side_after fd.run so
  have who : p = f.buyer ∨ p = f.seller := by
    rcases (done.markets f fm).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases one with h | h
    · exact .inl (h.trans h1.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inl (h.trans h1.symm)
  -- the fill read this position
  have was : TradeDone.read d.before p f.market = positionOf l := by
    have listed : l ∈ legsIn d.before p f.market :=
      List.mem_filter.mpr ⟨mem, decide_eq_true at_.symm⟩
    unfold TradeDone.read
    split
    · rename_i first rest eq
      have head : first ∈ legsIn d.before p f.market := eq ▸ List.mem_cons_self
      obtain ⟨m1, m2⟩ := List.mem_filter.mp head
      rw [one_leg sane is mem m1 ((of_decide_eq_true m2).trans at_)]
    · rename_i eq
      rw [eq] at listed
      exact absurd listed List.not_mem_nil
  have finish : ∀ (y : Impl.TradeFill.Position) (lock : UInt64),
      Stored d.after p f.market (f.m d.before).marketId { y with lock } → (y.long = 0 ∨ y.short = 0) →
      Rewrites (bookOf (f.m d.before)).long.factor (positionOf l).long l.factor y.long y.factor →
      Rewrites (bookOf (f.m d.before)).short.factor (positionOf l).short l.factor y.short y.factor →
      (l'.qty = l.qty ∧ l'.factor = l.factor) ∨ (l'.factor = sideFactor l (marketAt d.before l.market) ∧
        ∃ n : Int, (l'.qty.toNat : Int) =
          (l.qty.toNat * (sideFactor l (marketAt d.before l.market)).toNat / l.factor.toNat : Nat)
            + n * (Audit.PARTS : Int)) := by
    intro y lock stored oneSide long short
    rw [market, ← at_] at inLegs
    unfold Stored at stored
    split at stored
    · rw [stored] at inLegs
      exact absurd inLegs List.not_mem_nil
    obtain ⟨r, r_is, holds⟩ := stored
    rw [r_is, List.mem_singleton] at inLegs
    subst inLegs
    have factor : l'.factor = y.factor := holds.numbers.2.1
    have qty : l'.qty = y.long + y.short := holds.numbers.1
    have written : l'.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT :=
      holds.side
    have positive : 0 < l.factor.toNat := by
      have := ((sane.2.1 p is).2.2.2 l mem).2.2.2.2.2.1 live
      exact UInt64.lt_iff_toNat_lt.mp this.1
    have old : f.m d.before = marketAt d.before l.market := by rw [← at_]; rfl
    have parts : ∀ s q : UInt64, Proofs.TradeSides.partsNat s q l.factor = q.toNat * s.toNat / l.factor.toNat :=
      fun s q => by
        unfold Proofs.TradeSides.partsNat
        rw [Nat.max_eq_left (by omega)]
    have scale : Percolator.PARTS.toNat = Audit.PARTS := rfl
    have shortLong : SIDE_SHORT ≠ SIDE_LONG := by decide
    refine .inr ?_
    by_cases has : y.long = 0
    · by_cases none : y.short = 0
      · rw [ite_eq_right (fun h => h has), ite_eq_right (fun h => h none), side] at written
        exact absurd written live
      rw [ite_eq_right (fun h => h has), ite_eq_left none, side] at written
      have was_ : (positionOf l).short = l.qty := ite_eq_left written
      have sf : sideFactor l (marketAt d.before l.market) = (bookOf (f.m d.before)).short.factor := by
        unfold sideFactor
        rw [written, show (SIDE_SHORT == SIDE_LONG) = false from beq_eq_false_iff_ne.mpr shortLong, old]
        rfl
      obtain ⟨same, n, value⟩ := short none
      rw [was_, parts, scale, ← sf] at value
      refine ⟨by rw [factor, same, sf], n, ?_⟩
      rw [qty, has, UInt64.zero_add]
      exact value
    · rw [ite_eq_left has, side] at written
      have none : y.short = 0 := oneSide.resolve_left has
      have was_ : (positionOf l).long = l.qty := ite_eq_left written
      have sf : sideFactor l (marketAt d.before l.market) = (bookOf (f.m d.before)).long.factor := by
        unfold sideFactor
        rw [written, old]
        rfl
      obtain ⟨same, n, value⟩ := long has
      rw [was_, parts, scale, ← sf] at value
      refine ⟨by rw [factor, same, sf], n, ?_⟩
      rw [qty, none, UInt64.add_zero]
      exact value
  rcases who with buyer | seller
  · rw [← buyer] at both
    rw [was] at both
    exact finish a' lockB (buyer ▸ fd.buyer) sides.1 both.1.1 both.1.2
  · rw [← seller] at both
    rw [was] at both
    exact finish b' lockS (seller ▸ fd.seller) sides.2 both.2.1 both.2.2

/-- **A trade**, Op 11 or Op 23. -/
theorem trade_costs {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p)
    {l l' : Rec.Leg} (here : l ∈ sided d.before p) (there : l' ∈ sided d.after p) (market : l'.market = l.market)
    (side : l'.side = l.side)
    (factor : sideFactor l' (marketAt d.after l'.market) = sideFactor l (marketAt d.before l.market)) :
    fraction d.before l - 1 / (Audit.PARTS : Rat) ≤ fraction d.after l' := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp here
  have positive := ((sane.2.1 p is).2.2.2 l mem).2.2.2.2.2.1 (of_decide_eq_true live)
  exact fraction_rewritten (UInt64.lt_iff_toNat_lt.mp positive.1) factor
    (trade_rewritten done sane is here there market side)

end Percolator.Core.Proofs.Millionth

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Millionth.trade_costs"
