import Percolator.Core.Proofs.MarginBound
import Percolator.Core.Proofs.TradeSane

/-!
# Sentence 11 of the trade, from `Done`: nothing else changes, and `Sane` is true again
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
    unfold open1 counted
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

/-! ### Sentence 11 -/

private theorem without {l : List Pubkey} (once : l.Nodup) (a : Pubkey) (w : Pubkey → Nat) :
    (l.map w).sum ≤ ((l.filter (· != a)).map w).sum + w a := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : x = a
    · have keep : l.filter (· != a) = l :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => once.1 (by rw [h, ← e]; exact hy)
      rw [ite_eq_right (by rw [h, bne_self_eq_false]; exact Bool.false_ne_true), keep, h]
      omega
    · rw [ite_eq_left (bne_iff_ne.mpr h), List.map_cons, List.sum_cons]
      have := ih once.2
      omega

/-- A sum over any portfolios stays at most the market's total. -/
theorem sum_stays {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey} {g : Rec.Leg → Nat}
    {old new : Nat}
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) →
      heldIn d.before ps k g ≤ old)
    (change : new + own d.before d.a k g + own d.before d.b k g =
      old + own d.after d.a k g + own d.after d.b k g)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) :
    heldIn d.after ps k g ≤ new := by
  have held (c : Chain) (l : List Pubkey) : heldIn c l k g = (l.map fun p => own c p k g).sum := rfl
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != d.a)).filter (· != d.b) := ⟨_, rfl⟩
  have mem : ∀ q ∈ qs, q ∈ ps ∧ q ≠ d.a ∧ q ≠ d.b := fun q h => by
    rw [hqs, List.mem_filter, List.mem_filter] at h
    exact ⟨h.1.1, bne_iff_ne.mp h.1.2, bne_iff_ne.mp h.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have big := before (d.a :: d.b :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun h => h.elim done.two fun h => (mem _ h).2.1 rfl, fun h => (mem _ h).2.2 rfl, nodup⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.2
      exact (kinds_after done p).2.1.mp (all p (mem p hp).1))
  rw [held, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at big
  have same : (qs.map fun p => own d.after p k g) = qs.map fun p => own d.before p k g := by
    refine List.map_congr_left fun q hq => ?_
    have isQ := (kinds_after done q).2.1.mp (all q (mem q hq).1)
    have acct : d.after.acctOrEmpty q = d.before.acctOrEmpty q := by
      have notM : q ∉ d.fills.map (·.market) := fun h => by
        obtain ⟨f, hf, e⟩ := List.mem_map.mp h
        have isM := (done.markets f hf).1
        rw [e] at isM
        have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
        exact sizes (isQ.2.1.symm.trans isM.2.1)
      rcases stranger_of done (mem q hq).2.1 (mem q hq).2.2 notM with h | ⟨h, -⟩
      · exact h
      · exact absurd isQ.1 h
    unfold own legsIn positions
    rw [acct]
  have a := without once d.a (fun p => own d.after p k g)
  have b := without (once.filter (· != d.a)) d.b (fun p => own d.after p k g)
  rw [← hqs, same] at b
  rw [held]
  omega

theorem drop_one {l : List Pubkey} (once : l.Nodup) (a : Pubkey) (w : Pubkey → Rat) (pos : ∀ x, 0 ≤ w x) :
    (l.map w).sum ≤ ((l.filter (· != a)).map w).sum + w a := by
  induction l with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, Rat.zero_add]
    exact pos a
  | cons x l ih =>
    rw [List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : x = a
    · have keep : l.filter (· != a) = l :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => once.1 (by rw [h, ← e]; exact hy)
      rw [ite_eq_right (by rw [h, bne_self_eq_false]; exact Bool.false_ne_true), keep, h]
      grind
    · rw [ite_eq_left (bne_iff_ne.mpr h), List.map_cons, List.sum_cons]
      have := ih once.2
      grind

/-- A sum of exact sizes over any portfolios stays at most what the market counts. -/
theorem held_stays {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey} {f g : Rec.Leg → Rat}
    {old new : Rat} (pos : ∀ p, 0 ≤ Proofs.ExactSums.own d.after p k g)
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) →
      Proofs.ExactSums.held d.before ps k f ≤ old)
    (others : ∀ q, PortfolioOf d.before d.pid d.dex q → q ≠ d.a → q ≠ d.b → d.after.acctOrEmpty q =
      d.before.acctOrEmpty q → Proofs.ExactSums.own d.after q k g = Proofs.ExactSums.own d.before q k f)
    (change : Proofs.ExactSums.own d.after d.a k g + Proofs.ExactSums.own d.after d.b k g + old ≤
      new + Proofs.ExactSums.own d.before d.a k f + Proofs.ExactSums.own d.before d.b k f)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) :
    Proofs.ExactSums.held d.after ps k g ≤ new := by
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != d.a)).filter (· != d.b) := ⟨_, rfl⟩
  have mem : ∀ q ∈ qs, q ∈ ps ∧ q ≠ d.a ∧ q ≠ d.b := fun q h => by
    rw [hqs, List.mem_filter, List.mem_filter] at h
    exact ⟨h.1.1, bne_iff_ne.mp h.1.2, bne_iff_ne.mp h.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have big := before (d.a :: d.b :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun h => h.elim done.two fun h => (mem _ h).2.1 rfl, fun h => (mem _ h).2.2 rfl, nodup⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.2
      exact (kinds_after done p).2.1.mp (all p (mem p hp).1))
  unfold Proofs.ExactSums.held at big ⊢
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at big
  have same : (qs.map fun p => Proofs.ExactSums.own d.after p k g) =
      qs.map fun p => Proofs.ExactSums.own d.before p k f := by
    refine List.map_congr_left fun q hq => ?_
    have isQ := (kinds_after done q).2.1.mp (all q (mem q hq).1)
    have acct : d.after.acctOrEmpty q = d.before.acctOrEmpty q := by
      have notM : q ∉ d.fills.map (·.market) := fun h => by
        obtain ⟨f, hf, e⟩ := List.mem_map.mp h
        have isM := (done.markets f hf).1
        rw [e] at isM
        have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
        exact sizes (isQ.2.1.symm.trans isM.2.1)
      rcases stranger_of done (mem q hq).2.1 (mem q hq).2.2 notM with h | ⟨h, -⟩
      · exact h
      · exact absurd isQ.1 h
    exact others q isQ (mem q hq).2.1 (mem q hq).2.2 acct
  have a := drop_one once d.a (fun p => Proofs.ExactSums.own d.after p k g) pos
  have b := drop_one (once.filter (· != d.a)) d.b (fun p => Proofs.ExactSums.own d.after p k g) pos
  rw [← hqs, same] at b
  grind

/-- No contract is without a holder after the call. -/
theorem room_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) {k : Pubkey}
    (isM : MarketOf d.before d.pid d.dex k)
    (holdersL : heldIn d.after ps k (holds SIDE_LONG) ≤ (marketAt d.after k).holdersLong.toNat)
    (holdersS : heldIn d.after ps k (holds SIDE_SHORT) ≤ (marketAt d.after k).holdersShort.toNat) :
    0 ≤ withoutHolder d.after ps k SIDE_LONG ∧ 0 ≤ withoutHolder d.after ps k SIDE_SHORT := by
  have short_long : SIDE_SHORT ≠ SIDE_LONG := by decide
  have before (side : UInt8) (which : side = SIDE_LONG ∨ side = SIDE_SHORT) (qs : List Pubkey) (n : qs.Nodup)
      (a : ∀ p ∈ qs, PortfolioOf d.before d.pid d.dex p) :
      Proofs.ExactSums.held d.before qs k (exactOn side (marketAt d.before k)) ≤
        ((if side = SIDE_LONG then (marketAt d.before k).oiLong else (marketAt d.before k).oiShort).toNat : Rat) := by
    have s := sane.1 qs n a k isM
    have room : 0 ≤ withoutHolder d.before qs k side := by
      rcases which with rfl | rfl
      · exact s.2.2.1
      · exact s.2.2.2.1
    rw [Proofs.ExactSums.withoutHolder_eq] at room
    grind
  have goal (side : UInt8) (which : side = SIDE_LONG ∨ side = SIDE_SHORT)
      (le : Proofs.ExactSums.held d.after ps k (exactOn side (marketAt d.after k)) ≤
        ((if side = SIDE_LONG then (marketAt d.after k).oiLong else (marketAt d.after k).oiShort).toNat : Rat)) :
      0 ≤ withoutHolder d.after ps k side := by
    rw [Proofs.ExactSums.withoutHolder_eq]
    grind
  have nobody (side : UInt8) (which : side = SIDE_LONG ∨ side = SIDE_SHORT)
      (none : heldIn d.after ps k (holds side) = 0) : 0 ≤ withoutHolder d.after ps k side := by
    refine goal side which ?_
    rw [Proofs.ExactSums.held_none none]
    exact Rat.natCast_nonneg
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have r := room done sane mem
    constructor
    · by_cases z : (marketAt d.after f.market).holdersLong = 0
      · refine nobody _ (.inl rfl) ?_
        rw [z] at holdersL
        exact Nat.le_zero.mp holdersL
      obtain ⟨factor, change⟩ := r.long z
      refine goal _ (.inl rfl) ?_
      rw [ite_eq_left rfl]
      have same : exactOn SIDE_LONG (marketAt d.after f.market) = exactOn SIDE_LONG (marketAt d.before f.market) := by
        funext l
        unfold exactOn
        by_cases h : l.side = SIDE_LONG
        · simp only [h, ite_true, sideFactor, beq_self_eq_true, factor]
        · rw [ite_eq_right h, ite_eq_right h]
      refine held_stays done (f := exactOn SIDE_LONG (marketAt d.before f.market))
        (fun p => Proofs.ExactSums.own_nonneg _ _ _ _ _) (fun qs n a => ?_) (fun q _ _ _ acct => ?_) change ps once all
      · have := before _ (.inl rfl) qs n a
        rwa [ite_eq_left rfl] at this
      · rw [same]
        unfold Proofs.ExactSums.own positions
        rw [acct]
    · by_cases z : (marketAt d.after f.market).holdersShort = 0
      · refine nobody _ (.inr rfl) ?_
        rw [z] at holdersS
        exact Nat.le_zero.mp holdersS
      obtain ⟨factor, change⟩ := r.short z
      refine goal _ (.inr rfl) ?_
      rw [ite_eq_right short_long]
      have same : exactOn SIDE_SHORT (marketAt d.after f.market) =
          exactOn SIDE_SHORT (marketAt d.before f.market) := by
        funext l
        unfold exactOn
        by_cases h : l.side = SIDE_SHORT
        · have no : (SIDE_SHORT == SIDE_LONG) = false := by decide
          simp only [h, ite_true, sideFactor, no, Bool.false_eq_true, ite_false, factor]
        · rw [ite_eq_right h, ite_eq_right h]
      refine held_stays done (f := exactOn SIDE_SHORT (marketAt d.before f.market))
        (fun p => Proofs.ExactSums.own_nonneg _ _ _ _ _) (fun qs n a => ?_) (fun q _ _ _ acct => ?_) change ps once all
      · have := before _ (.inr rfl) qs n a
        rwa [ite_eq_right short_long] at this
      · rw [same]
        unfold Proofs.ExactSums.own positions
        rw [acct]
  have two : ¬ (k = d.a ∨ k = d.b) := fun h => by
    have isP := (trader_of done h).2.2.2.2.2
    have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    exact sizes (isP.2.1.symm.trans isM.2.1)
  have acct : marketAt d.after k = marketAt d.before k := by
    rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) traded with h | ⟨h, -⟩
    · unfold marketAt
      rw [h]
    · exact absurd isM.1 h
  have same (g : Rec.Leg → Rat) (p : Pubkey) (is : p = d.a ∨ p = d.b) :
      Proofs.ExactSums.own d.after p k g = Proofs.ExactSums.own d.before p k g := by
    change ((legsIn d.after p k).map g).sum = ((legsIn d.before p k).map g).sum
    rw [(trader_of done is).2.2.1 k traded]
  have kept (side : UInt8) (which : side = SIDE_LONG ∨ side = SIDE_SHORT) : 0 ≤ withoutHolder d.after ps k side := by
    refine goal side which ?_
    rw [acct]
    refine held_stays done (f := exactOn side (marketAt d.before k))
      (fun p => Proofs.ExactSums.own_nonneg _ _ _ _ _) (before side which) (fun q _ _ _ a => ?_) ?_ ps once all
    · unfold Proofs.ExactSums.own positions
      rw [a]
    · rw [same _ d.a (.inl rfl), same _ d.b (.inr rfl)]
      grind
  exact ⟨kept _ (.inl rfl), kept _ (.inr rfl)⟩

/-- `Sane` is true again. -/
theorem sane_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    Sane d.after d.pid d.dex := by
  have counted_ : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) →
      ∀ k, MarketOf d.after d.pid d.dex k → let m := marketAt d.after k
        heldIn d.after ps k (holds SIDE_LONG) ≤ m.holdersLong.toNat ∧
        heldIn d.after ps k (holds SIDE_SHORT) ≤ m.holdersShort.toNat ∧
        heldIn d.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
        heldIn d.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
    intro ps nodup all k isM
    have isM0 := (kinds_after done k).1.mp isM
    have before (ps : List Pubkey) (nodup : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) :=
      sane.1 ps nodup all k isM0
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨c1, c2, c3, c4⟩ := traded_counts done sane mem
      exact ⟨sum_stays done (fun ps n a => (before ps n a).1) c1.eq ps nodup all,
        sum_stays done (fun ps n a => (before ps n a).2.1) c2.eq ps nodup all,
        sum_stays done (fun ps n a => (before ps n a).2.2.2.2.1) c3.eq ps nodup all,
        sum_stays done (fun ps n a => (before ps n a).2.2.2.2.2) c4.eq ps nodup all⟩
    have two : ¬ (k = d.a ∨ k = d.b) := fun h => by
      have isP := (trader_of done h).2.2.2.2.2
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isP.2.1.symm.trans isM0.2.1)
    have acct : marketAt d.after k = marketAt d.before k := by
      rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) traded with h | ⟨h, -⟩
      · unfold marketAt
        rw [h]
      · exact absurd isM0.1 h
    have same (g : Rec.Leg → Nat) (p : Pubkey) (is : p = d.a ∨ p = d.b) : own d.after p k g = own d.before p k g := by
      unfold own
      rw [(trader_of done is).2.2.1 k traded]
    have keep (g : Rec.Leg → Nat) (old : Nat)
        (b : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) →
          heldIn d.before ps k g ≤ old) : heldIn d.after ps k g ≤ old :=
      sum_stays done b (by rw [same g d.a (.inl rfl), same g d.b (.inr rfl)]) ps nodup all
    dsimp only
    rw [acct]
    exact ⟨keep _ _ fun ps n a => (before ps n a).1, keep _ _ fun ps n a => (before ps n a).2.1,
      keep _ _ fun ps n a => (before ps n a).2.2.2.2.1, keep _ _ fun ps n a => (before ps n a).2.2.2.2.2⟩
  have summed : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) →
      ∀ k, MarketOf d.after d.pid d.dex k → let m := marketAt d.after k
        heldIn d.after ps k (holds SIDE_LONG) ≤ m.holdersLong.toNat ∧
        heldIn d.after ps k (holds SIDE_SHORT) ≤ m.holdersShort.toNat ∧
        0 ≤ withoutHolder d.after ps k SIDE_LONG ∧ 0 ≤ withoutHolder d.after ps k SIDE_SHORT ∧
        heldIn d.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
        heldIn d.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
    intro ps nodup all k isM
    obtain ⟨h1, h2, h3, h4⟩ := counted_ ps nodup all k isM
    have r := room_after done sane ps nodup all ((kinds_after done k).1.mp isM) h1 h2
    exact ⟨h1, h2, r.1, r.2, h3, h4⟩
  -- a side that somebody else holds keeps its factor
  have stands (p : Pubkey) (isP : PortfolioOf d.after d.pid d.dex p) (l : Rec.Leg) (hl : l ∈ positions d.after p)
      (some : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) {f : Fill} (mem : f ∈ d.fills) (here : l.market = f.market) :
      sideFactor l (marketAt d.after f.market) = sideFactor l (marketAt d.before f.market) := by
    have isM := (kinds_after done _).1.mpr (done.markets f mem).1
    have held := counted_ [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) f.market isM
    have mine (side : UInt8) (h : l.side = side) : 1 ≤ heldIn d.after [p] f.market (holds side) := by
      have inLegs : l ∈ (positions d.after p).filter (·.market = f.market) :=
        List.mem_filter.mpr ⟨hl, decide_eq_true here⟩
      have one : holds side l = 1 := ite_eq_left h
      have le := Percolator.Core.Proofs.SaneStep.le_sum (holds side) inLegs
      rw [one] at le
      simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact le
    have r := room done sane mem
    unfold sideFactor
    rcases some with h | h
    · have n : (marketAt d.after f.market).holdersLong ≠ 0 := fun z => by
        have a := Nat.le_trans (mine _ h) held.1
        rw [z] at a
        exact Nat.not_succ_le_zero 0 a
      simp only [h, beq_self_eq_true, ite_true, (r.long n).1]
    · have n : (marketAt d.after f.market).holdersShort ≠ 0 := fun z => by
        have a := Nat.le_trans (mine _ h) held.2.1
        rw [z] at a
        exact Nat.not_succ_le_zero 0 a
      have no : (SIDE_SHORT == SIDE_LONG) = false := by decide
      simp only [h, no, Bool.false_eq_true, ite_false, (r.short n).1]
  have limited : ∀ k, MarketOf d.after d.pid d.dex k →
      Limits (marketAt d.after k) ∧ (marketAt d.after k).premiumSlot.toNat ≤ d.after.slot.toNat := by
    intro k isM
    rw [done.slot]
    have isM0 := (kinds_after done k).1.mp isM
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
      rw [fd.market]
      exact (limits_after done sane mem fd.run).1
    have two : ¬ (k = d.a ∨ k = d.b) := fun h => by
      have isP := (trader_of done h).2.2.2.2.2
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isP.2.1.symm.trans isM0.2.1)
    have acct : marketAt d.after k = marketAt d.before k := by
      rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) traded with h | ⟨h, -⟩
      · unfold marketAt
        rw [h]
      · exact absurd isM0.1 h
    rw [acct]
    exact ⟨sane.limits k isM0, sane.premiumPast k isM0⟩
  refine ⟨summed, fun p isP => ?_, limited, fun k is => ?_⟩
  · have isP0 := (kinds_after done p).2.1.mp isP
    have shape := sane.2.1 p isP0
    -- a market of a position keeps its number and status
    have stays (k : Pubkey) (isM : MarketOf d.before d.pid d.dex k) := (kinds_after done k).2.2.2 isM
    by_cases two : p = d.a ∨ p = d.b
    case neg =>
      have acct : d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
        have notM : p ∉ d.fills.map (·.market) := fun h => by
          obtain ⟨f, hf, e⟩ := List.mem_map.mp h
          have isM := (done.markets f hf).1
          rw [e] at isM
          have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
          exact sizes (isP0.2.1.symm.trans isM.2.1)
        rcases stranger_of done (fun h => two (.inl h)) (fun h => two (.inr h)) notM with h | ⟨h, -⟩
        · exact h
        · exact absurd isP0.1 h
      have pos : positions d.after p = positions d.before p := by unfold positions; rw [acct]
      refine ⟨by rw [acct]; exact shape.1, by rw [acct]; exact shape.2.1, by rw [pos]; exact shape.2.2.1,
        fun l hl => ?_⟩
      have hl' := hl
      rw [pos] at hl
      obtain ⟨m, id, rest⟩ := shape.2.2.2 l hl
      refine ⟨(kinds_after done _).1.mpr m, by rw [(stays _ m).1]; exact id, rest.1, rest.2.1, rest.2.2.1,
        fun h => ?_, fun h => by rw [(stays _ m).2]; exact rest.2.2.2.2.1 h, rest.2.2.2.2.2⟩
      refine ⟨(rest.2.2.2.1 h).1, ?_⟩
      have same : sideFactor l (marketAt d.after l.market) = sideFactor l (marketAt d.before l.market) := by
        by_cases traded : l.market ∈ d.fills.map (·.market)
        · obtain ⟨f, mem, isF⟩ := List.mem_map.mp traded
          rw [← isF]
          exact stands p isP l hl' (rest.2.1.resolve_left h) mem isF.symm
        have two' : ¬ (l.market = d.a ∨ l.market = d.b) := fun x => by
          have isQ := (trader_of done x).2.2.2.2.2
          have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
          exact sizes (isQ.2.1.symm.trans m.2.1)
        have keep : marketAt d.after l.market = marketAt d.before l.market := by
          rcases stranger_of done (fun x => two' (.inl x)) (fun x => two' (.inr x)) traded with x | ⟨x, -⟩
          · unfold marketAt
            rw [x]
          · exact absurd m.1 x
        rw [keep]
      rw [same]
      exact (rest.2.2.2.1 h).2
    case pos =>
      obtain ⟨-, -, others, free, sums, -⟩ := trader_of done two
      refine ⟨sums, free, done.once p (by simpa using two), fun l hl => ?_⟩
      have inLegs : l ∈ legsIn d.after p l.market := by
        unfold legsIn
        exact List.mem_filter.mpr ⟨hl, decide_eq_true rfl⟩
      by_cases traded : l.market ∈ d.fills.map (·.market)
      case neg =>
        rw [others _ traded] at inLegs
        unfold legsIn at inLegs
        obtain ⟨m, id, rest⟩ := shape.2.2.2 l (List.mem_filter.mp inLegs).1
        refine ⟨(kinds_after done _).1.mpr m, by rw [(stays _ m).1]; exact id, rest.1, rest.2.1, rest.2.2.1,
          fun h => ?_, fun h => by rw [(stays _ m).2]; exact rest.2.2.2.2.1 h, rest.2.2.2.2.2⟩
        have two' : ¬ (l.market = d.a ∨ l.market = d.b) := fun x => by
          have isQ := (trader_of done x).2.2.2.2.2
          have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
          exact sizes (isQ.2.1.symm.trans m.2.1)
        have keep : marketAt d.after l.market = marketAt d.before l.market := by
          rcases stranger_of done (fun x => two' (.inl x)) (fun x => two' (.inr x)) traded with x | ⟨x, -⟩
          · unfold marketAt
            rw [x]
          · exact absurd m.1 x
        rw [keep]
        exact rest.2.2.2.1 h
      case pos =>
        obtain ⟨f, mem, isF⟩ := List.mem_map.mp traded
        have isM := (done.markets f mem).1
        obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
        have so := sound done sane mem
        have placed := Proofs.TradeEffects.fill_placed fd.run so
        have header := done.header f mem
        have who := (done.markets f mem).2
        have after := Proofs.TradeEffects.one_side_after fd.run so
        have mine : ∃ y : Position, (y.long = 0 ∨ y.short = 0) ∧
            Stored d.after p f.market (f.m d.before).marketId y ∧
            (y.long ≠ 0 ∨ y.short ≠ 0 → 0 < y.factor ∧
              y.factor = (Proofs.TradeFill.sideOf m' y.long y.short).factor) := by
          have side : p = f.buyer ∨ p = f.seller := by
            rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact two
            · exact two.symm
          have facts (y : Position) (mem_ : y ∈ [a', b']) (one : y.long = 0 ∨ y.short = 0)
              (some : y.long ≠ 0 ∨ y.short ≠ 0) :
              0 < y.factor ∧ y.factor = (Proofs.TradeFill.sideOf m' y.long y.short).factor := by
            obtain ⟨-, factor, written, -⟩ := placed y mem_
            refine ⟨UInt64.lt_iff_toNat_lt.mpr (written.resolve_left fun z => ?_), factor⟩
            rcases one with a | b
            · rw [a, UInt64.zero_add] at z
              exact some.elim (fun x => x a) (fun x => x z)
            · rw [b, UInt64.add_zero] at z
              exact some.elim (fun x => x z) (fun x => x b)
          rcases side with rfl | rfl
          · exact ⟨{ a' with lock := lockB }, after.1, fd.buyer, facts a' List.mem_cons_self after.1⟩
          · exact ⟨{ b' with lock := lockS }, after.2, fd.seller, facts b' (by simp) after.2⟩
        obtain ⟨y, oneSide, stored, factorOf⟩ := mine
        rw [← isF] at inLegs ⊢
        unfold Stored at stored
        split at stored
        · rw [stored] at inLegs
          cases inLegs
        rename_i kept
        obtain ⟨l0, e, holds⟩ := stored
        rw [e, List.mem_singleton] at inLegs
        subst inLegs
        have counts := counts_of (c := d.after) (p := p) (k := f.market) oneSide
          (.inr ⟨l, e, holds.side, holds.numbers.1, holds.numbers.2.2.2.1⟩)
        have now := stays _ isM
        have d_ : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT := by decide
        have side3 : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT := by
          rw [holds.side]
          split
          · exact .inr (.inl rfl)
          split
          · exact .inr (.inr rfl)
          · exact .inl rfl
        have flatIff : l.side = SIDE_FLAT ↔ l.qty = 0 := by
          rw [holds.numbers.1, holds.side]
          by_cases a : y.long = 0
          · by_cases b : y.short = 0
            · rw [ite_eq_right (fun h => h a), ite_eq_right (fun h => h b), a, b]
              exact ⟨fun _ => rfl, fun _ => rfl⟩
            · rw [ite_eq_right (fun h => h a), ite_eq_left b, a, UInt64.zero_add]
              exact ⟨fun h => absurd h.symm d_.2, fun h => absurd h b⟩
          · rw [ite_eq_left a, oneSide.resolve_left a, UInt64.add_zero]
            exact ⟨fun h => absurd h.symm d_.1, fun h => absurd h a⟩
        have factorFine : l.side ≠ SIDE_FLAT → 0 < l.factor ∧ sideFactor l (marketAt d.after f.market) ≤ l.factor := by
          intro some
          have nonzero : y.long ≠ 0 ∨ y.short ≠ 0 := by
            refine Decidable.byContradiction fun no => some ?_
            have a : y.long = 0 := Decidable.byContradiction fun x => no (.inl x)
            have b : y.short = 0 := Decidable.byContradiction fun x => no (.inr x)
            rw [holds.side, ite_eq_right (fun x => x a), ite_eq_right (fun x => x b)]
          obtain ⟨pos, factor⟩ := factorOf nonzero
          have written : l.factor = y.factor := holds.numbers.2.1
          rw [written]
          refine ⟨pos, UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq ?_)⟩
          rw [factor, fd.market]
          unfold sideFactor Proofs.TradeFill.sideOf
          dsimp only
          rw [holds.side]
          by_cases a : y.long = 0
          · have b : y.short ≠ 0 := nonzero.resolve_left fun x => x a
            have no : (SIDE_SHORT == SIDE_LONG) = false := by decide
            simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, no, Bool.false_eq_true,
              Proofs.TradeFill.pick_eq]
            rfl
          · simp only [a, ne_eq, not_false_eq_true, ite_true, beq_self_eq_true, Proofs.TradeFill.pick_eq, ite_false]
            rfl
        have small : l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by
          by_cases flat : l.side = SIDE_FLAT
          · obtain ⟨mm0, im0⟩ := MarginBound.flat_none sums hl flat
            rw [mm0, im0]
            exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · have inAfter := (kinds_after done _).1.mpr isM
            have held := summed [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) f.market inAfter
            have own_ : f.market = l.market := holds.place.2.1.symm
            rw [own_] at held inAfter
            have inside := MarginBound.inside hl side3 flatIff (fun h => (factorFine h).1) held.2.2.1 held.2.2.2.1
            have bound := MarginBound.margins_le l _ (limited _ inAfter).1 inside
            have now_ := settled_after done sane p (by simpa using two) l hl flat
            rw [now_.2.1, now_.2.2]
            exact bound
        refine ⟨(kinds_after done _).1.mpr isM, ?_, ?_, side3, flatIff, factorFine, fun _ => ?_, small.1, small.2⟩
        · rw [now.1]
          exact holds.place.2.2
        · by_cases flat : l.side = SIDE_FLAT
          · refine .inr ?_
            have raw := flatIff.mp flat
            rw [holds.numbers.2.2.2.1]
            have y0 : y.long = 0 ∧ y.short = 0 := by
              rw [holds.numbers.1] at raw
              rcases oneSide with a | b
              · rw [a, UInt64.zero_add] at raw
                exact ⟨a, raw⟩
              · rw [b, UInt64.add_zero] at raw
                exact ⟨raw, b⟩
            refine UInt64.pos_iff_ne_zero.mpr fun u => kept ⟨y0.1, y0.2, u⟩
          · exact .inl flat
        · rw [now.2]
          have m : marketAt d.before f.market = f.m d.before := rfl
          rw [m]
          intro r
          rcases header.market.2 with h | h
          · change (f.m d.before).status = STATUS_ACTIVE at h
            rw [h] at r
            exact absurd r (by decide)
          · change (f.m d.before).status = STATUS_WINDDOWN at h
            rw [h] at r
            exact absurd r (by decide)
  · rcases is with ⟨eDex, isDex⟩ | is
    · exact dex_rich (sane.2.2.2 k) eDex isDex (dex_after done isDex)
    have is0 : MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k :=
      is.imp (kinds_after done k).1.mp (kinds_after done k).2.1.mp
    rw [(kinds_after done k).2.2.1 is0]
    exact sane.2.2.2 k (.inr is0)

/-- 11, the part about one deal. The part about the changed accounts is `Written.only`. -/
theorem nothingElseChanges {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) :
    (∀ p ∈ [d.a, d.b], OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
      ∀ l, l.market ∉ d.fills.map (·.market) → (l ∈ positions d.before p ↔ l ∈ positions d.after p)) ∧
    ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after; let k := f.market
      m'.activeLegs.toNat + openIn d.before d.a k + openIn d.before d.b k =
        m.activeLegs.toNat + openIn d.after d.a k + openIn d.after d.b k ∧
      m'.holdersLong.toNat + onSide d.before SIDE_LONG k d.a + onSide d.before SIDE_LONG k d.b =
        m.holdersLong.toNat + onSide d.after SIDE_LONG k d.a + onSide d.after SIDE_LONG k d.b ∧
      m'.holdersShort.toNat + onSide d.before SIDE_SHORT k d.a + onSide d.before SIDE_SHORT k d.b =
        m.holdersShort.toNat + onSide d.after SIDE_SHORT k d.a + onSide d.after SIDE_SHORT k d.b ∧
      m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, holdersLong := m'.holdersLong,
                    holdersShort := m'.holdersShort, factorLong := m'.factorLong, factorShort := m'.factorShort,
                    activeLegs := m'.activeLegs, rewardAccrued := m'.rewardAccrued, premiumEwma := m'.premiumEwma,
                    premiumSlot := m'.premiumSlot, fundingOwed := m'.fundingOwed,
                    realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl,
                    crossMarginBuffer := m'.crossMarginBuffer,
                    crossMarginLent := m'.crossMarginLent } ∧
      m'.crossMarginBuffer.toNat + m'.crossMarginLent.toNat = m.crossMarginBuffer.toNat + m.crossMarginLent.toNat ∧
      m'.crossMarginLent.toNat ≤ max m.crossMarginLent.toNat
        ((m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) * m.maxFrontBps.toNat / BPS_DEN.toNat) := by
  refine ⟨fun p hp => ?_, fun f mem => ?_⟩
  · have two : p = d.a ∨ p = d.b := by simpa using hp
    obtain ⟨-, sums, others, -⟩ := trader_of done two
    refine ⟨sums, fun l no => ?_⟩
    have legs (c : Chain) : l ∈ positions c p ↔ l ∈ legsIn c p l.market := by
      unfold legsIn
      rw [List.mem_filter]
      exact ⟨fun h => ⟨h, decide_eq_true rfl⟩, fun h => h.1⟩
    rw [legs, legs, others _ no]
  · dsimp only
    obtain ⟨c1, c2, -, c4⟩ := traded_counts done sane mem
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
    have money := (limits_after done sane mem fd.run).2
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    refine ⟨?_, c1.eq, c2.eq, ?_, ?_⟩
    · rw [openIn_own, openIn_own, openIn_own, openIn_own]
      exact c4.eq
    · rw [now]
      rfl
    · rw [now]
      exact money

end Percolator.Core.Proofs.TradeDone
