import Percolator.Core.Proofs.TradeSane

/-!
# What the two traders' records count in a traded market, before and after (for sentence 11)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool Settle.Trader TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)
open Percolator.Core.Proofs.TradeEffects (counted)

/-! ### What the two hold in one market -/

/-- A sum over the records of `p` in market `k`. -/
def own (c : Chain) (p k : Pubkey) (g : Rec.Leg → Nat) : Nat := ((legsIn c p k).map g).sum

/-- 1 for a record with units. -/
def open1 (l : Rec.Leg) : Nat := if l.side = SIDE_FLAT then 0 else 1

theorem openIn_own (c : Chain) (p k : Pubkey) : openIn c p k = own c p k open1 := by
  unfold openIn own open1
  induction legsIn c p k with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
    by_cases h : l.side = SIDE_FLAT
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false, List.length_cons]
      omega

/-- The four counts of the records are those of the position `y`. -/
structure Counts (c : Chain) (p k : Pubkey) (y : Position) : Prop where
  long : own c p k (holds SIDE_LONG) = counted y.long
  short : own c p k (holds SIDE_SHORT) = counted y.short
  unpaid : own c p k (·.posPnl.toNat) = y.unpaid.toNat
  openLegs : own c p k open1 = counted (y.long + y.short)

theorem counts_of {c : Chain} {p k : Pubkey} {y : Position} (oneSide : y.long = 0 ∨ y.short = 0)
    (h : (legsIn c p k = [] ∧ y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0) ∨ ∃ l, legsIn c p k = [l] ∧
      l.side = (if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT) ∧
      l.qty = y.long + y.short ∧ l.posPnl = y.unpaid) : Counts c p k y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT ∧
      SIDE_LONG ≠ SIDE_FLAT ∧ SIDE_SHORT ≠ SIDE_FLAT := by decide
  have z : ∀ x : UInt64, x = 0 → x.toNat = 0 := fun x h => by rw [h]; rfl
  rcases h with ⟨e, a, b, u⟩ | ⟨l, e, side, raw, pnl⟩
  · constructor <;> unfold own <;> rw [e] <;> simp only [List.map_nil, List.sum_nil]
    · rw [a]
      rfl
    · rw [b]
      rfl
    · exact (z _ u).symm
    · rw [a, b]
      rfl
  have one (g : Rec.Leg → Nat) : own c p k g = g l := by
    unfold own
    rw [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have cases_ : (y.long ≠ 0 ∧ y.short = 0 ∧ l.side = SIDE_LONG ∧ l.qty = y.long) ∨
      (y.long = 0 ∧ y.short ≠ 0 ∧ l.side = SIDE_SHORT ∧ l.qty = y.short) ∨
      (y.long = 0 ∧ y.short = 0 ∧ l.side = SIDE_FLAT ∧ l.qty = 0) := by
    by_cases a : y.long = 0
    · by_cases b : y.short = 0
      · refine .inr (.inr ⟨a, b, ?_, ?_⟩)
        · rw [side, ite_eq_right (fun h => h a), ite_eq_right (fun h => h b)]
        · rw [raw, a, b]
          rfl
      · refine .inr (.inl ⟨a, b, ?_, ?_⟩)
        · rw [side, ite_eq_right (fun h => h a), ite_eq_left b]
        · rw [raw, a, UInt64.zero_add]
    · have b := oneSide.resolve_left a
      refine .inl ⟨a, b, ?_, ?_⟩
      · rw [side, ite_eq_left a]
      · rw [raw, b, UInt64.add_zero]
  have count0 : counted 0 = 0 := rfl
  have count1 (x : UInt64) (h : x ≠ 0) : counted x = 1 := ite_eq_right h
  refine ⟨?_, ?_, by rw [one, pnl], ?_⟩
  · rw [one]
    unfold holds
    rcases cases_ with ⟨a, -, s, -⟩ | ⟨a, -, s, -⟩ | ⟨a, -, s, -⟩
    · rw [ite_eq_left s, count1 _ a]
    · rw [s, ite_eq_right d.2.2.1, a, count0]
    · rw [s, ite_eq_right d.1, a, count0]
  · rw [one]
    unfold holds
    rcases cases_ with ⟨-, b, s, -⟩ | ⟨-, b, s, -⟩ | ⟨-, b, s, -⟩
    · rw [s, ite_eq_right d.2.2.2.1, b, count0]
    · rw [ite_eq_left s, count1 _ b]
    · rw [s, ite_eq_right d.2.1, b, count0]
  · rw [one]
    unfold open1 TradeEffects.counted
    have sum : (y.long + y.short).toNat = 0 ↔ y.long = 0 ∧ y.short = 0 := by
      constructor
      · intro h
        rcases oneSide with a | b
        · rw [a, UInt64.zero_add] at h
          exact ⟨a, UInt64.toNat_inj.mp h⟩
        · rw [b, UInt64.add_zero] at h
          exact ⟨UInt64.toNat_inj.mp h, b⟩
      · rintro ⟨a, b⟩
        rw [a, b]
        rfl
    rcases cases_ with ⟨a, -, s, -⟩ | ⟨-, b, s, -⟩ | ⟨a, b, s, -⟩
    · have no : ¬ y.long + y.short = 0 := fun h => a (sum.mp (by rw [h]; rfl)).1
      rw [s, ite_eq_right d.2.2.2.2.1, ite_eq_right no]
    · have no : ¬ y.long + y.short = 0 := fun h => b (sum.mp (by rw [h]; rfl)).2
      rw [s, ite_eq_right d.2.2.2.2.2, ite_eq_right no]
    · have yes : y.long + y.short = 0 := by rw [a, b]; rfl
      rw [s, ite_eq_left rfl, ite_eq_left yes]

theorem counts_after {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (oneSide : y.long = 0 ∨ y.short = 0) : Counts c p k y := by
  refine counts_of oneSide ?_
  unfold Stored at stored
  split at stored
  · rename_i gone
    exact .inl ⟨stored, gone⟩
  · obtain ⟨l, e, holds⟩ := stored
    exact .inr ⟨l, e, holds.side, holds.numbers.1, holds.numbers.2.2.2.1⟩

theorem counts_before {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    Counts c p k (read c p k) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · have r : read c p k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by unfold read; rw [e]
    rw [r]
    exact counts_of (.inl rfl) (.inl ⟨e, rfl, rfl, rfl⟩)
  have r : read c p k = positionOf l := by unfold read; rw [e]
  have shape := (sane.2.1 p is).2.2.2 l mem
  have flat := shape.2.2.2.1
  have empty := shape.2.2.2.2.1
  rw [r]
  rcases flat with side | side | side
  · have raw := empty.mp side
    have y : (positionOf l).long = 0 ∧ (positionOf l).short = 0 := by
      unfold positionOf
      dsimp only
      rw [side, ite_eq_right d.1, ite_eq_right d.2.1]
      exact ⟨rfl, rfl⟩
    refine counts_of (.inl y.1) (.inr ⟨l, e, ?_, ?_, rfl⟩)
    · rw [y.1, y.2, side]
      rfl
    · rw [y.1, y.2, raw]
      rfl
  · have raw : l.qty ≠ 0 := fun h => d.1 (side.symm.trans (empty.mpr h)).symm
    have y : (positionOf l).long = l.qty ∧ (positionOf l).short = 0 := by
      unfold positionOf
      dsimp only
      rw [ite_eq_left side, side, ite_eq_right d.2.2.2]
      exact ⟨rfl, rfl⟩
    refine counts_of (.inr y.2) (.inr ⟨l, e, ?_, ?_, rfl⟩)
    · rw [y.1, ite_eq_left raw, side]
    · rw [y.1, y.2, UInt64.add_zero]
  · have raw : l.qty ≠ 0 := fun h => d.2.1 (side.symm.trans (empty.mpr h)).symm
    have y : (positionOf l).long = 0 ∧ (positionOf l).short = l.qty := by
      unfold positionOf
      dsimp only
      rw [ite_eq_left side, side, ite_eq_right d.2.2.1]
      exact ⟨rfl, rfl⟩
    refine counts_of (.inl y.1) (.inr ⟨l, e, ?_, ?_, rfl⟩)
    · rw [y.1, y.2, ite_eq_right (fun h => h rfl), ite_eq_left raw, side]
    · rw [y.1, y.2, UInt64.zero_add]

/-- A market's total changes by what the two traders' records change. -/
structure Follows (d : Deal) (k : Pubkey) (g : Rec.Leg → Nat) (old new : Nat) : Prop where
  eq : new + own d.before d.a k g + own d.before d.b k g = old + own d.after d.a k g + own d.after d.b k g

/-- The four totals of a traded market. -/
theorem traded_counts {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) :
    Follows d f.market (holds SIDE_LONG) (f.m d.before).holdersLong.toNat (f.m d.after).holdersLong.toNat ∧
    Follows d f.market (holds SIDE_SHORT) (f.m d.before).holdersShort.toNat (f.m d.after).holdersShort.toNat ∧
    Follows d f.market (·.posPnl.toNat) (f.m d.before).totalPosPnl.toNat (f.m d.after).totalPosPnl.toNat ∧
    Follows d f.market open1 (f.m d.before).activeLegs.toNat (f.m d.after).activeLegs.toNat := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have after := Proofs.TradeEffects.one_side_after fd.run so
  have pb := counts_before (k := f.market) sane isB.1
  have ps := counts_before (k := f.market) sane isB.2
  have nb : Counts d.after f.buyer f.market _ := counts_after fd.buyer after.1
  have ns : Counts d.after f.seller f.market _ := counts_after fd.seller after.2
  have n := Proofs.TradeEffects.fill_counts fd.run
  have owed := (Proofs.TradeEffects.fill_gains fd.run so).choose_spec.choose_spec.choose_spec.2.2
  have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
  rw [now]
  have o1 : (f.m d.before).holdersLong.toNat = (bookOf (f.m d.before)).holdersLong.toNat := rfl
  have o2 : (f.m d.before).holdersShort.toNat = (bookOf (f.m d.before)).holdersShort.toNat := rfl
  have o3 : (f.m d.before).totalPosPnl.toNat = (bookOf (f.m d.before)).pool.owed.toNat := rfl
  have o4 : (f.m d.before).activeLegs.toNat = (bookOf (f.m d.before)).openLegs.toNat := rfl
  have h1 := pb.long
  have h2 := pb.short
  have h3 := pb.unpaid
  have h4 := pb.openLegs
  have s1 := ps.long
  have s2 := ps.short
  have s3 := ps.unpaid
  have s4 := ps.openLegs
  have i1 := nb.long
  have i2 := nb.short
  have i3 := nb.unpaid
  have i4 := nb.openLegs
  have j1 := ns.long
  have j2 := ns.short
  have j3 := ns.unpaid
  have j4 := ns.openLegs
  change _ = counted a'.long at i1
  change _ = counted a'.short at i2
  change _ = a'.unpaid.toNat at i3
  change _ = counted (a'.long + a'.short) at i4
  change _ = counted b'.long at j1
  change _ = counted b'.short at j2
  change _ = b'.unpaid.toNat at j3
  change _ = counted (b'.long + b'.short) at j4
  dsimp only [marketWith]
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩ <;> rcases who with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] <;> omega

end Percolator.Core.Proofs.TradeDone
