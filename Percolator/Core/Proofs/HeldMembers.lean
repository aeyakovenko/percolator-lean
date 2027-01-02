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

private theorem sum_one {α : Type} [BEq α] [LawfulBEq α] (f g : α → Rat) (p0 : α) (d : Rat) (pos : 0 ≤ d) :
    ∀ L : List α, L.Nodup → (∀ a ∈ L, a ≠ p0 → f a ≤ g a) → (∀ a ∈ L, a = p0 → f a ≤ g a + d) →
      (L.map f).sum ≤ (L.map g).sum + d := by
  intro L once other mine
  by_cases has : p0 ∈ L
  · have rest := sum_le_sum f g (L.erase p0) fun a m =>
      other a (List.mem_of_mem_erase m) fun e => once.not_mem_erase (e ▸ m)
    have here := mine p0 has rfl
    rw [ExactSums.sum_erase f p0 L has, ExactSums.sum_erase g p0 L has]
    grind
  · have all := sum_le_sum f g L fun a m => other a m fun e => has (e ▸ m)
    grind

/-- Every contract still has a holder if on each side the market counts no more than before, less what `p0` gave up,
and every other open position is there afterwards, written alike. -/
theorem held_less {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (was : Held c pid dex k) (p0 : Pubkey) (gone : UInt8 → Rat) (pos : ∀ side, 0 ≤ gone side)
    (counts : MarketOf c' pid dex k → MarketOf c pid dex k ∧ ∀ side, side = SIDE_LONG ∨ side = SIDE_SHORT →
      let all := if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort
      let now := if side = SIDE_LONG then (marketAt c' k).oiLong else (marketAt c' k).oiShort
      now = 0 ∨ (now.toNat : Rat) + gone side ≤ (all.toNat : Rat))
    (old : MarketOf c pid dex k → Uncut (marketAt c k)) (new : MarketOf c' pid dex k → Uncut (marketAt c' k))
    (there : ∀ p, PortfolioOf c pid dex p → p ≠ p0 → ∀ l ∈ held c p k,
      PortfolioOf c' pid dex p ∧ ∃ l' ∈ held c' p k, Alike l l')
    (mine : PortfolioOf c pid dex p0 → ∀ side, side = SIDE_LONG ∨ side = SIDE_SHORT →
      ∀ l ∈ held c p0 k, exactOn side (marketAt c k) l ≤ gone side)
    (stays : PortfolioOf c pid dex p0 → PortfolioOf c' pid dex p0)
    (back : ∀ p, PortfolioOf c' pid dex p → ∀ l' ∈ held c' p k,
      PortfolioOf c pid dex p ∧ ∃ l ∈ held c p k, Alike l l') : Held c' pid dex k := by
  intro is
  obtain ⟨before, count⟩ := counts is
  obtain ⟨one, sums⟩ := was before
  refine ⟨fun p pfl l' inside here => ?_, fun ps once all complete => ?_⟩
  · have mine' : l' ∈ held c' p k := List.mem_filter.mpr ⟨inside, decide_eq_true here⟩
    obtain ⟨pflOld, l, member, qty, factor, -⟩ := back p pfl l' mine'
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
  -- the portfolios of the list that were there before, and `p0`
  let qs := ps.filter (PortfolioOf c pid dex ·)
  let qs0 := if p0 ∈ qs ∨ ¬ PortfolioOf c pid dex p0 then qs else p0 :: qs
  have qsOnce : qs.Nodup := once.sublist List.filter_sublist
  have qs0Once : qs0.Nodup := by
    dsimp only [qs0]
    split
    next => exact qsOnce
    next h => exact List.nodup_cons.mpr ⟨fun m => h (.inl m), qsOnce⟩
  have qs0All : ∀ p ∈ qs0, PortfolioOf c pid dex p := by
    intro p m
    dsimp only [qs0] at m
    split at m
    next => exact of_decide_eq_true (List.mem_filter.mp m).2
    next h =>
      rcases List.mem_cons.mp m with rfl | m
      · exact Classical.byContradiction fun no => h (.inr no)
      · exact of_decide_eq_true (List.mem_filter.mp m).2
  have qs0Complete : ∀ p, PortfolioOf c pid dex p → held c p k ≠ [] → p ∈ qs0 := by
    intro p isP nonempty
    by_cases zero : p = p0
    · subst zero
      dsimp only [qs0]
      split
      next h => exact h.resolve_right fun no => no isP
      next => exact List.mem_cons_self
    obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨now, l', member', -⟩ := there p isP zero l member
    have : p ∈ qs := List.mem_filter.mpr ⟨complete p now (List.ne_nil_of_mem member'), decide_eq_true isP⟩
    dsimp only [qs0]
    split
    next => exact this
    next => exact List.mem_cons_of_mem _ this
  obtain ⟨zeroLong, zeroShort⟩ := sums qs0 qs0Once qs0All qs0Complete
  have each (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
      (zero : withoutHolder c qs0 k side = 0) (nonneg : 0 ≤ withoutHolder c' ps k side) :
      withoutHolder c' ps k side = 0 := by
    have notFlat : SIDE_FLAT ≠ side := by
      rcases two with rfl | rfl <;> decide
    -- what the list held before is held by the list now, but for what `p0` gave up
    have grows : ExactSums.held c qs0 k (exactOn side (marketAt c k)) ≤
        ExactSums.held c' ps k (exactOn side (marketAt c k)) + gone side := by
      have main : ExactSums.held c qs0 k (exactOn side (marketAt c k)) ≤
          ExactSums.held c' qs0 k (exactOn side (marketAt c k)) + gone side := by
        refine sum_one _ _ p0 _ (pos side) qs0 qs0Once (fun p m ne => ?_) fun p m e => ?_
        · have isP := qs0All p m
          rw [own_held _ _ _ notFlat]
          by_cases empty : held c p k = []
          · rw [empty]
            exact ExactSums.own_nonneg _ _ _ _ _
          obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ empty
          obtain ⟨now, l', member', alike⟩ := there p isP ne l member
          rw [own_held _ _ _ notFlat, held_one sane isP member, held_one sane' now member']
          have equal : exactOn side (marketAt c k) l' = exactOn side (marketAt c k) l := by
            unfold exactOn Audit.sideFactor
            rw [alike.1, alike.2.1, alike.2.2]
          rw [List.map_cons, List.map_cons, equal]
          exact Rat.le_refl
        · subst e
          have isP := qs0All p m
          have rest := ExactSums.own_nonneg c' p k side (marketAt c k)
          have less : ExactSums.own c p k (exactOn side (marketAt c k)) ≤ gone side := by
            rw [own_held _ _ _ notFlat]
            by_cases empty : held c p k = []
            · rw [empty]
              exact pos side
            obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ empty
            rw [held_one sane isP member, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
            exact mine isP side two l member
          grind
      -- a portfolio of the list that is none afterwards holds nothing now
      have listed : ExactSums.held c' qs0 k (exactOn side (marketAt c k)) ≤
          ExactSums.held c' ps k (exactOn side (marketAt c k)) := by
        have qsLe : ExactSums.held c' qs k (exactOn side (marketAt c k)) ≤
            ExactSums.held c' ps k (exactOn side (marketAt c k)) :=
          sum_filter_le _ _ (fun p => ExactSums.own_nonneg _ _ _ _ _) ps
        dsimp only [qs0]
        split
        next => exact qsLe
        next h =>
          have isP : PortfolioOf c pid dex p0 := Classical.byContradiction fun no => h (.inr no)
          by_cases empty : held c' p0 k = []
          · have zero : ExactSums.own c' p0 k (exactOn side (marketAt c k)) = 0 := by
              rw [own_held _ _ _ notFlat, empty]
              rfl
            unfold ExactSums.held at qsLe ⊢
            rw [List.map_cons, List.sum_cons, zero, Rat.zero_add]
            exact qsLe
          have : p0 ∈ ps := complete p0 (stays isP) empty
          exact absurd (List.mem_filter.mpr ⟨this, decide_eq_true isP⟩) fun m => h (.inl m)
      grind
    have le : withoutHolder c' ps k side ≤ 0 := by
      have nonneg' : (0 : Rat) ≤ ExactSums.held c' ps k (exactOn side (marketAt c k)) :=
        ExactSums.sum_nonneg _ (fun p => ExactSums.own_nonneg _ _ _ _ _) _
      have count' := (count side two)
      rw [ExactSums.withoutHolder_eq] at zero ⊢
      change ((if side = SIDE_LONG then (marketAt c' k).oiLong else (marketAt c' k).oiShort).toNat : Rat) -
        ExactSums.held c' ps k (exactOn side (marketAt c' k)) ≤ 0
      change ((if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort).toNat : Rat) -
        ExactSums.held c qs0 k (exactOn side (marketAt c k)) = 0 at zero
      rw [exactSame]
      dsimp only at count'
      rcases count' with none_ | less
      · rw [none_, UInt64.toNat_zero, show ((0 : Nat) : Rat) = 0 from rfl]
        grind
      · grind
    exact Rat.le_antisymm le nonneg
  have after := sane'.1 ps once all k is
  exact ⟨each _ (.inl rfl) zeroLong after.2.2.1, each _ (.inr rfl) zeroShort after.2.2.2.1⟩

attribute [local irreducible] exactOn positions in
theorem held_alike {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (was : Held c pid dex k) (counts : Counts c c' pid dex k)
    (old : MarketOf c pid dex k → Uncut (marketAt c k)) (new : MarketOf c' pid dex k → Uncut (marketAt c' k))
    (there : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ held c p k,
      PortfolioOf c' pid dex p ∧ ∃ l' ∈ held c' p k, Alike l l')
    (back : ∀ p, PortfolioOf c' pid dex p → ∀ l' ∈ held c' p k,
      PortfolioOf c pid dex p ∧ ∃ l ∈ held c p k, Alike l l') : Held c' pid dex k := by
  intro is
  -- nobody gave up anything, so take for `p0` an account that is no portfolio: the market
  have before := (counts is).1
  have no : ¬ PortfolioOf c pid dex k := fun isP =>
    absurd (before.2.1.symm.trans isP.2.1) (show Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat by decide)
  refine held_less sane sane' was k (fun _ => 0) (fun _ => Rat.le_refl) (fun is => ?_) old new
    (fun p isP _ l member => there p isP l member) (fun isP => absurd isP no) (fun isP => absurd isP no) back is
  obtain ⟨before, long, short⟩ := counts is
  refine ⟨before, fun side _ => .inr ?_⟩
  rw [long, short, Rat.add_zero]
  exact Rat.le_refl

end Percolator.Core.Proofs.Lent
