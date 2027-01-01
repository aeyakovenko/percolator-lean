import Percolator.Core.Proofs.HeldHistory
import Percolator.Core.Proofs.ExactSums

/-!
# When every open position stays as it is

A portfolio has at most one position in a market. So if a call leaves the contracts of a market as they are, and every
open position in it is there before and after with its side, size and factor, every contract still has a holder.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A list without repeats whose entries are all `x` is empty or `[x]`. -/
theorem only_one {α : Type} {x : α} : ∀ {L : List α}, L.Nodup → (∀ y ∈ L, y = x) → x ∈ L → L = [x]
  | [], _, _, inside => absurd inside List.not_mem_nil
  | [a], _, all, _ => by rw [all a List.mem_cons_self]
  | a :: b :: L, once, all, _ => by
    have first := all a List.mem_cons_self
    have second := all b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (List.mem_cons.mpr (.inl (first.trans second.symm))) (List.nodup_cons.mp once).1

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {L : List α}, (L.map f).Nodup → L.Nodup
  | [], _ => List.nodup_nil
  | a :: L, once => by
    rw [List.map_cons, List.nodup_cons] at once
    exact List.nodup_cons.mpr ⟨fun inside => once.1 (List.mem_map_of_mem inside), nodup_of_map f once.2⟩

theorem same_id {α β : Type} (f : α → β) : ∀ {L : List α}, (L.map f).Nodup →
    ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y
  | [], _, x, inside, _, _, _ => absurd inside List.not_mem_nil
  | a :: L, once, x, hx, y, hy, eq => by
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (eq ▸ List.mem_map_of_mem hy') once.1
    · exact absurd (eq ▸ List.mem_map_of_mem hx') once.1
    · exact same_id f once.2 x hx' y hy' eq

/-- The two positions are written alike. -/
def Alike (l l' : Rec.Leg) : Prop := l'.qty = l.qty ∧ l'.factor = l.factor ∧ l'.side = l.side

theorem mem_held {c : Chain} {p k : Pubkey} {l : Rec.Leg} :
    l ∈ held c p k ↔ l ∈ positions c p ∧ l.side ≠ SIDE_FLAT ∧ l.market = k := by
  unfold held sided
  simp only [List.mem_filter, decide_eq_true_eq, and_assoc]

/-- A portfolio of a sane DEX holds at most one position in a market. -/
theorem held_one {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (member : l ∈ held c p k) : held c p k = [l] := by
  have clause := (sane.2.1 p is).2.2
  have all : ∀ x ∈ held c p k, x = l := by
    intro x mem
    obtain ⟨x_in, -, at_⟩ := mem_held.mp mem
    obtain ⟨inside, -, there⟩ := mem_held.mp member
    refine same_id (fun y : Rec.Leg => y.marketId) clause.1 x x_in l inside ?_
    change x.marketId = l.marketId
    rw [(clause.2 x x_in).2.1, (clause.2 l inside).2.1, there, at_]
  have base : (positions c p).Nodup := nodup_of_map (fun y : Rec.Leg => y.marketId) clause.1
  have once : (held c p k).Nodup := by
    unfold held sided
    exact (base.filter _).filter _
  exact only_one once all member

/-- The exact sizes in a market are those of the open positions. -/
theorem own_held (c : Chain) (p k : Pubkey) {side : UInt8} (notFlat : SIDE_FLAT ≠ side) (m : Rec.Market) :
    ExactSums.own c p k (exactOn side m) = ((held c p k).map (exactOn side m)).sum := by
  unfold ExactSums.own held sided
  induction positions c p with
  | nil => rfl
  | cons l L ih =>
    by_cases flat : l.side = SIDE_FLAT
    · rw [List.filter_cons_of_neg (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simp [flat])]
      have zero : exactOn side m l = 0 := ExactSums.exact_other (flat ▸ notFlat)
      by_cases here : l.market = k
      · rw [List.filter_cons_of_pos (by simpa using here), List.map_cons, List.sum_cons, zero, Rat.zero_add, ih]
      · rw [List.filter_cons_of_neg (by simpa using here), ih]
    · rw [List.filter_cons_of_pos (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simpa using flat)]
      by_cases here : l.market = k
      · rw [List.filter_cons_of_pos (by simpa using here), List.filter_cons_of_pos (by simpa using here),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using here), List.filter_cons_of_neg (by simpa using here), ih]

private theorem sum_filter_le {α : Type} (q : α → Bool) (f : α → Rat) (pos : ∀ a, 0 ≤ f a) : ∀ L : List α,
    ((L.filter q).map f).sum ≤ (L.map f).sum
  | [] => Rat.le_refl
  | a :: L => by
    have rest := sum_filter_le q f pos L
    have here := pos a
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons]
      grind
    · grind

private theorem sum_le_sum {α : Type} (f g : α → Rat) : ∀ L : List α, (∀ a ∈ L, f a ≤ g a) →
    (L.map f).sum ≤ (L.map g).sum
  | [], _ => Rat.le_refl
  | a :: L, each => by
    have rest := sum_le_sum f g L fun b m => each b (List.mem_cons_of_mem _ m)
    have here := each a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    grind

attribute [local irreducible] exactOn positions in
theorem held_alike {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (was : Held c pid dex k) (counts : Counts c c' pid dex k)
    (old : MarketOf c pid dex k → Uncut (marketAt c k)) (new : MarketOf c' pid dex k → Uncut (marketAt c' k))
    (there : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ held c p k,
      PortfolioOf c' pid dex p ∧ ∃ l' ∈ held c' p k, Alike l l')
    (back : ∀ p, PortfolioOf c' pid dex p → ∀ l' ∈ held c' p k,
      PortfolioOf c pid dex p ∧ ∃ l ∈ held c p k, Alike l l') : Held c' pid dex k := by
  intro is
  obtain ⟨before, long, short⟩ := counts is
  obtain ⟨one, sums⟩ := was before
  refine ⟨fun p pfl l' inside here => ?_, fun ps once all complete => ?_⟩
  · have mine : l' ∈ held c' p k := List.mem_filter.mpr ⟨inside, decide_eq_true here⟩
    obtain ⟨pflOld, l, member, qty, factor, -⟩ := back p pfl l' mine
    have := one p pflOld l (List.mem_filter.mp member).1 (mem_held.mp member).2.2
    rw [qty, factor]
    exact this
  have exactSame (side : UInt8) : exactOn side (marketAt c' k) = exactOn side (marketAt c k) := by
    have a := old before
    have b := new is
    have long_ : (marketAt c' k).factorLong = (marketAt c k).factorLong := UInt64.toNat_inj.mp (b.1.trans a.1.symm)
    have short_ : (marketAt c' k).factorShort = (marketAt c k).factorShort := UInt64.toNat_inj.mp (b.2.trans a.2.symm)
    funext l
    unfold exactOn Audit.sideFactor
    rw [long_, short_]
  let qs := ps.filter (PortfolioOf c pid dex ·)
  have qsAll : ∀ p ∈ qs, PortfolioOf c pid dex p := fun p m => of_decide_eq_true (List.mem_filter.mp m).2
  have qsComplete : ∀ p, PortfolioOf c pid dex p → held c p k ≠ [] → p ∈ qs := by
    intro p isP nonempty
    obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨now, l', member', -⟩ := there p isP l member
    exact List.mem_filter.mpr ⟨complete p now (List.ne_nil_of_mem member'), decide_eq_true isP⟩
  obtain ⟨zeroLong, zeroShort⟩ := sums qs (once.sublist List.filter_sublist) qsAll qsComplete
  have each (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
      (oi : (if side = SIDE_LONG then (marketAt c' k).oiLong else (marketAt c' k).oiShort) =
        (if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort))
      (zero : withoutHolder c qs k side = 0) (nonneg : 0 ≤ withoutHolder c' ps k side) :
      withoutHolder c' ps k side = 0 := by
    have notFlat : SIDE_FLAT ≠ side := by
      rcases two with rfl | rfl <;> decide
    have grows : ExactSums.held c qs k (exactOn side (marketAt c k)) ≤
        ExactSums.held c' ps k (exactOn side (marketAt c k)) := by
      refine Rat.le_trans (sum_le_sum _ _ qs fun p m => ?_)
        (sum_filter_le _ _ (fun p => ExactSums.own_nonneg _ _ _ _ _) ps)
      have isP := qsAll p m
      rw [own_held _ _ _ notFlat]
      by_cases empty : held c p k = []
      · rw [empty]
        exact ExactSums.own_nonneg _ _ _ _ _
      obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ empty
      obtain ⟨now, l', member', alike⟩ := there p isP l member
      rw [own_held _ _ _ notFlat, held_one sane isP member, held_one sane' now member']
      have equal : exactOn side (marketAt c k) l' = exactOn side (marketAt c k) l := by
        unfold exactOn Audit.sideFactor
        rw [alike.1, alike.2.1, alike.2.2]
      rw [List.map_cons, List.map_cons, equal]
      exact Rat.le_refl
    have le : withoutHolder c' ps k side ≤ 0 := by
      rw [ExactSums.withoutHolder_eq] at zero ⊢
      change ((if side = SIDE_LONG then (marketAt c' k).oiLong else (marketAt c' k).oiShort).toNat : Rat) -
        ExactSums.held c' ps k (exactOn side (marketAt c' k)) ≤ 0
      change ((if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort).toNat : Rat) -
        ExactSums.held c qs k (exactOn side (marketAt c k)) = 0 at zero
      rw [exactSame, oi]
      grind
    exact Rat.le_antisymm le nonneg
  have after := sane'.1 ps once all k is
  exact ⟨each _ (.inl rfl) long zeroLong after.2.2.1, each _ (.inr rfl) short zeroShort after.2.2.2.1⟩

end Percolator.Core.Proofs.Lent
