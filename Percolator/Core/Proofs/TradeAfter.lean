import Percolator.Core.Proofs.TradeTops
import Percolator.Core.Proofs.TradeEffects

/-!
# Everything after the call, for Op 11 and Op 23

`after_ok`: if the second pass, the settlement, the top-up and the checks succeed, the calculation (`TradeBatch.whole`)
succeeds on what both portfolios held before the call, and the tables hold its results.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeAfter

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings bookWords)
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows
open Percolator.Core.Proofs.TradeSums (loose locks Added resultOf results Records whole_ok ofBool)
open Percolator.Core.Proofs.TradePurse (topAll total Within)
open Percolator.Core.Proofs.TradeBatch (Offer Result takers lps whole run_ok run_keeps)
open Percolator.Core.Proofs.TradeFolds Percolator.Core.Proofs.TradeTops

/-! ### What different markets hold is part of the sum -/

theorem sum_le {g g' : Nat → Nat} (le : ∀ k, g k ≤ g' k) : ∀ n, ((List.range n).map g).sum ≤ ((List.range n).map g').sum
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := sum_le le n
    have := le n
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    omega

theorem held_le {d : ByteArray} (good : TradeRows.Good d) {f : Rec.Leg → UInt64} {g : Position → UInt64}
    (rd : Reads f g) {ids : List UInt64} (nodup : ids.Nodup) :
    (ids.map fun id => (g (held d id)).toNat).sum ≤ sumRec f d := by
  let part (ids : List UInt64) (k : Nat) : Nat :=
    if (positionIn d k).active ≠ 0 ∧ (positionIn d k).marketId ∈ ids then (f (positionIn d k)).toNat else 0
  have exact_ : (ids.map fun id => (g (held d id)).toNat).sum ≤ ((List.range 8).map (part ids)).sum := by
    induction ids with
    | nil => exact Nat.zero_le _
    | cons id ids ih =>
      obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
      have ih := ih nodup
      rw [List.map_cons, List.sum_cons]
      by_cases any : ∃ j, j < 8 ∧ (positionIn d j).active ≠ 0 ∧ (positionIn d j).marketId = id
      · obtain ⟨j, lt, used, is⟩ := any
        have same : ∀ k, k ≠ j → (if k < 8 then part (id :: ids) k else 0) = if k < 8 then part ids k else 0 := by
          intro k ne
          by_cases small : k < 8
          · rw [ite_eq_left small, ite_eq_left small]
            simp only [part, List.mem_cons]
            by_cases u : (positionIn d k).active ≠ 0
            · have other : (positionIn d k).marketId ≠ id := fun e =>
                ne (good.once k small j lt u used (e.trans is.symm))
              simp only [other, false_or]
            · simp only [u, false_and]
          · rw [ite_eq_right small, ite_eq_right small]
        have moved := sum_one same 8 lt
        have clip (h : Nat → Nat) : ((List.range 8).map fun k => if k < 8 then h k else 0) = (List.range 8).map h :=
          List.map_congr_left fun k hk => ite_eq_left (List.mem_range.mp hk)
        rw [clip, clip, ite_eq_left lt, ite_eq_left lt] at moved
        have now : part (id :: ids) j = (f (positionIn d j)).toNat :=
          ite_eq_left ⟨used, by rw [is]; exact List.mem_cons_self⟩
        have before : part ids j = 0 := ite_eq_right fun h => new (is ▸ h.2)
        rw [held_some good lt used is, ← rd.of]
        omega
      · rw [held_none fun j lt used is => any ⟨j, lt, used, is⟩, rd.zero]
        have grows := sum_le (g := part ids) (g' := part (id :: ids)) (fun k => by
          simp only [part, List.mem_cons]
          split
          · next h => rw [ite_eq_left ⟨h.1, .inr h.2⟩]; exact Nat.le_refl _
          · exact Nat.zero_le _) 8
        change 0 + _ ≤ _
        omega
  refine Nat.le_trans exact_ (sum_le (fun k => ?_) 8)
  simp only [part]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-! ### A fill leaves fine positions -/

/-- What the market says of two positions, whichever of the two buys. -/
def SoundFor (f : Offer) : Prop := if f.buys then TradeEffects.Sound f.book f.x f.y else TradeEffects.Sound f.book f.y f.x

theorem placed_fine {t : Impl.TradeStep.Terms} {b : Impl.TradeFill.Book} {lock money unpaid long short : UInt64}
    {x : Position} {freed : UInt64} (p : TradeFill.Placed t b lock money unpaid long short x freed)
    (one : x.long = 0 ∨ x.short = 0) : Fine x := by
  refine ⟨one, fun l s => ?_, UInt64.le_iff_toNat_le.mpr (by have := p.lock; omega)⟩
  have none_ : long + short = 0 := by rw [← p.units.1, ← p.units.2, l, s]; rfl
  have m := p.mm
  have i := p.im
  rw [none_] at m i
  exact ⟨UInt64.toNat_inj.mp m, UInt64.toNat_inj.mp i⟩

theorem run_fine {f : Offer} {r : Result} (ok : f.run.eval = .ok r) (sound : SoundFor f) : Fine r.x ∧ Fine r.y := by
  have done := run_ok ok
  unfold SoundFor at sound
  have ran := ok
  simp only [Offer.run, TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at ran
  obtain ⟨_, ⟨⟨m, a, b⟩, filled, rfl⟩, rfl⟩ := ran
  cases e : f.buys
  all_goals
    simp only [e, ite_true, ite_false, Bool.false_eq_true] at done sound filled ⊢
    have one := TradeEffects.one_side_after filled sound
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, pa, pb, -⟩ := done
  · exact ⟨placed_fine pb one.2, placed_fine pa one.1⟩
  · exact ⟨placed_fine pa one.1, placed_fine pb one.2⟩

/-! ### The sums over the records -/

theorem sum_ok {n : Nat} {a : Fin n} {d : ByteArray} {off : Nat} {f : Rec.Leg → UInt64} {v : UInt64}
    (reads : ∀ j, byteArrayReadU64 d (136 + j * 96 + off) = f (positionIn d j))
    (ok : OfferCall.sumOf (holdings a) d off = .ok v) : v.toNat = sumRec f d := by
  unfold OfferCall.sumOf at ok
  have same : ((List.range (holdings a).count.toNat).map fun j =>
      (byteArrayReadU64 d (OfferCall.recAt (holdings a) j + off)).toNat).sum = sumRec f d :=
    congrArg List.sum (List.map_congr_left fun j _ => congrArg UInt64.toNat (reads j))
  rw [same] at ok
  dsimp only at ok
  split at ok
  · next small =>
    rw [← Except.ok.inj ok]
    exact UInt64.toNat_ofNat_of_lt' small
  · cases ok

theorem sums_ok {n : Nat} {a : Fin n} {d : ByteArray} {vs : List UInt64}
    (ok : [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat].mapM
      (OfferCall.sumOf (holdings a) d) = .ok vs) :
    ∃ lock mm im, vs = [lock, mm, im] ∧ lock.toNat = sumRec (·.lockedMm) d ∧ mm.toNat = sumRec (·.cachedMm) d ∧
      im.toNat = sumRec (·.cachedIm) d := by
  simp only [List.mapM_cons, List.mapM_nil] at ok
  obtain ⟨lock, h1, ok⟩ := ok_bind ok
  obtain ⟨_, ok, e1⟩ := ok_bind ok
  obtain ⟨mm, h2, ok⟩ := ok_bind ok
  obtain ⟨_, ok, e2⟩ := ok_bind ok
  obtain ⟨im, h3, ok⟩ := ok_bind ok
  obtain ⟨_, ok, e3⟩ := ok_bind ok
  cases ok
  cases e3
  cases e2
  cases e1
  exact ⟨lock, mm, im, rfl, sum_ok (fun j => by rw [Words.positionIn_eq]; rfl) h1,
    sum_ok (fun j => by rw [Words.positionIn_eq]; rfl) h2, sum_ok (fun j => by rw [Words.positionIn_eq]; rfl) h3⟩

/-! ### Together -/

/-- What stands in the header of a portfolio, as a purse: `free` was read before the call, the sums are exact. -/
structure PurseOf (p : Purse) (free : UInt64) (d : ByteArray) : Prop where
  free : p.free = free
  start : p.sum = ⟨0, 0, 0, 0, false⟩
  locked : p.locked.toNat = sumRec (·.lockedMm) d
  mm : p.allMm.toNat = sumRec (·.cachedMm) d ∧ p.allMm.toNat ≤ 2 ^ 62
  im : p.allIm.toNat = sumRec (·.cachedIm) d ∧ p.allIm.toNat ≤ 2 ^ 62

/-- A purse, after a trade, whose sums are those of the records of `d`. -/
structure SumsOf (p : Purse) (d : ByteArray) : Prop where
  locked : p.locked.toNat = sumRec (·.lockedMm) d
  mm : p.allMm.toNat = sumRec (·.cachedMm) d
  im : p.allIm.toNat = sumRec (·.cachedIm) d

/-- One side, from the records before (`T`), after the fills (`T₁`) and after the top-up (`T₂`). `olds` and `news` are
its positions in the traded markets. -/
theorem side_records {p : Purse} {free t lock mm im : UInt64} {T T₁ T₂ : ByteArray} {l : List TradePurse.Fill}
    (purse : PurseOf p free T)
    (steps : ∀ f g, Reads f g → sumRec f T₁ + (l.map fun x => (g x.old).toNat).sum =
      sumRec f T + (l.map fun x => (g x.new).toNat).sum)
    (tops : ∀ f g, Reads f g → sumRec f T₂ + (l.map fun x => (g x.new).toNat).sum =
      sumRec f T₁ + ((topAll (loose t) (l.map (·.new))).2.map fun y => (g y).toNat).sum)
    (hl : lock.toNat = sumRec (·.lockedMm) T₂) (hm : mm.toNat = sumRec (·.cachedMm) T₂)
    (hi : im.toNat = sumRec (·.cachedIm) T₂) : Records p l t lock mm im := by
  have kept (g : Position → UInt64) (same : ∀ q x, g (Impl.TradeFill.topUp q x).2 = g x) :
      ∀ (xs : List Position) (q : Purse), ((topAll q xs).2.map fun y => (g y).toNat) = xs.map fun y => (g y).toNat := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro q
      have := ih (Impl.TradeFill.topUp q x).1
      simp only [topAll, List.map_cons, same, this]
  have l1 := steps _ _ reads_lock
  have l2 := tops _ _ reads_lock
  have m1 := steps _ _ reads_mm
  have m2 := tops _ _ reads_mm
  have i1 := steps _ _ reads_im
  have i2 := tops _ _ reads_im
  rw [kept (·.mm) (fun _ _ => rfl), List.map_map] at m2
  rw [kept (·.im) (fun _ _ => rfl), List.map_map] at i2
  have pl := purse.locked
  have pm := purse.mm.1
  have pi := purse.im.1
  simp only [Function.comp_def] at m2 i2
  constructor
  · simp only [total, locks]
    omega
  · simp only [total]
    omega
  · simp only [total]
    omega

end Percolator.Core.Proofs.TradeAfter
