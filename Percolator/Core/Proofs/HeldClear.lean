import Percolator.Core.Proofs.HeldHistory
import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.ExactSums

/-!
# Clearing a position keeps a holder for every contract

In a market that was never cut a position is a whole number of contracts. So an active market has none that is worth no
contract, and one that winds down loses exactly what the position held.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.ClearPosition

/-- Two lists read through the same places agree after a filter, if every place passes it for both or for neither, and
where it passes they hold the same. -/
theorem filter_map_same {α β : Type} (p : β → Bool) (g h : α → β) : ∀ L : List α,
    (∀ j ∈ L, p (g j) = p (h j) ∧ (p (g j) = true → g j = h j)) → (L.map g).filter p = (L.map h).filter p
  | [], _ => rfl
  | j :: L, each => by
    have rest := filter_map_same p g h L fun x m => each x (List.mem_cons_of_mem _ m)
    obtain ⟨same, value⟩ := each j List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons, ← same, rest]
    split
    next yes => rw [value yes]
    next => rfl

/-- The open positions in one market, as a filter of the eight places. -/
theorem held_eight (c : Chain) (p k : Pubkey) : held c p k = ((List.range 8).map (positionIn (c.acctOrEmpty p).data)).filter
    fun l => decide (l.market = k) && (decide (l.side ≠ SIDE_FLAT) && decide (l.active ≠ 0)) := by
  unfold held sided positions
  rw [List.filter_filter, List.filter_filter]
  refine List.filter_congr fun l _ => ?_
  rw [Bool.and_assoc]

/-- A portfolio holds after a clearing what it held before, apart from the closed position. -/
theorem clear_open {r : Call} {i : Nat} {l : Rec.Leg} {n' : ClearPosition.Numbers} (f : Facts r i l n')
    {p k : Pubkey} (isP : PortfolioOf r.c r.pid r.dex p) {x : Rec.Leg} (mem : x ∈ held r.after p k) :
    x ∈ held r.c p k := by
  rw [held_eight, List.mem_filter, List.mem_map] at mem ⊢
  obtain ⟨⟨j, small, rfl⟩, passes⟩ := mem
  refine ⟨⟨j, small, ?_⟩, passes⟩
  by_cases mine : p = r.pfl.key
  rotate_left
  · rw [other_portfolio f isP mine]
  subst mine
  obtain ⟨others, kept, gone⟩ := f.places
  by_cases at_ : j = i
  rotate_left
  · rw [others j (List.mem_range.mp small) at_]
  subst at_
  exfalso
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passes
  by_cases z : l.posPnl = 0
  · exact passes.2.2 (gone z ▸ rfl)
  · exact passes.2.1 (kept z ▸ rfl)

attribute [local irreducible] exactOn positions in
theorem clear_held (r : Call) (done : r.Happened) (dex k : Pubkey) (sane : Sane r.c r.pid dex)
    (uncut : MarketOf r.c r.pid dex k → Uncut (marketAt r.c k))
    (was : Held r.c r.pid dex k) : Held r.after r.pid dex k := by
  obtain ⟨i, l, n', f⟩ := facts r done
  have after := (closesOnePosition r done).2.2.2.2.2.2
  intro is
  have before : MarketOf r.c r.pid dex k := (market_same f dex k).mp is
  obtain ⟨one, sums⟩ := was before
  have portfolios := portfolio_same f dex
  refine ⟨fun p pfl x inside here => ?_, fun ps once all complete => ?_⟩
  all_goals
    by_cases market : k = r.mkt.key
  -- every position that is there was there
  · subst market
    have dexIs : dex = r.dex := before.2.2.2.symm.trans (f.isMarket.2.2.2)
    subst dexIs
    have old := clear_open f ((portfolios p).mp pfl) (k := r.mkt.key)
      (List.mem_filter.mpr ⟨inside, decide_eq_true here⟩)
    exact one p ((portfolios p).mp pfl) x (List.mem_filter.mp old).1 here
  · have old : x ∈ held r.c p k := by
      have mem : x ∈ held r.after p k := List.mem_filter.mpr ⟨inside, decide_eq_true here⟩
      rw [held_eight, List.mem_filter, List.mem_map] at mem ⊢
      obtain ⟨⟨j, small, rfl⟩, passes⟩ := mem
      refine ⟨⟨j, small, ?_⟩, passes⟩
      by_cases mine : p = r.pfl.key
      rotate_left
      · have : r.after.acctOrEmpty p = r.c.acctOrEmpty p := by
          refine f.others p ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun e => ?_, mine⟩
          subst e
          exact not_portfolio f ((portfolio_same f dex _).mp pfl)
        rw [this]
      subst mine
      obtain ⟨others, kept, gone⟩ := f.places
      by_cases at_ : j = i
      rotate_left
      · rw [others j (List.mem_range.mp small) at_]
      subst at_
      exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at passes
      by_cases z : l.posPnl = 0
      · exact passes.2.2 (gone z ▸ rfl)
      · exact passes.2.1 (kept z ▸ rfl)
    exact one p ((portfolios p).mp pfl) x (List.mem_filter.mp old).1 here
  -- a contract without a holder: none
  · subst market
    have dexIs : dex = r.dex := before.2.2.2.symm.trans (f.isMarket.2.2.2)
    subst dexIs
    have flat_ : Uncut r.m := uncut before
    have mine : PortfolioOf r.c r.pid r.dex r.pfl.key := f.ours
    have facts_ := (f.sane.2.1 r.pfl.key mine).2.2.2 l f.member
    have sideIs := facts_.2.2.2.1.resolve_left f.open_
    have inHeld : l ∈ held r.c r.pfl.key r.mkt.key :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨f.member, decide_eq_true f.open_⟩, decide_eq_true f.market⟩
    obtain ⟨factor, whole⟩ := one r.pfl.key mine l (List.mem_filter.mp inHeld).1 f.market
    obtain ⟨contractsN, qtyIs⟩ := whole
    have sideF : (Audit.sideFactor l r.m).toNat = Audit.FACTOR_ONE := by
      unfold Audit.sideFactor
      split
      · exact flat_.1
      · exact flat_.2
    have held_contracts : contracts l r.m = contractsN := by
      unfold contracts
      rw [sideF, factor, qtyIs, Nat.mul_comm Audit.PARTS, Nat.mul_assoc, Nat.mul_comm Audit.PARTS]
      exact Nat.mul_div_cancel _ (by decide)
    -- an active market has no position without a contract
    have gone : (if r.m.status = STATUS_WINDDOWN then contracts l r.m else 0) = contractsN := by
      split
      next => exact held_contracts
      next no =>
      have zero : contracts l r.m = 0 := by
        have := f.closed.allowed
        rw [held_eq] at this
        refine this.resolve_left fun h => no ?_
        simpa [mineOf] using h
      omega
    have complete' : ∀ q, PortfolioOf r.c r.pid r.dex q → held r.c q r.mkt.key ≠ [] →
        held r.after q r.mkt.key ≠ [] → q ∈ ps := fun q isq _ h => complete q ((portfolios q).mpr isq) h
    -- with the portfolio of the closed position in the list
    let qs := if r.pfl.key ∈ ps then ps else r.pfl.key :: ps
    have has : r.pfl.key ∈ qs := by
      dsimp only [qs]
      split
      next h => exact h
      next => exact List.mem_cons_self
    have qsOnce : qs.Nodup := by
      dsimp only [qs]
      split
      next => exact once
      next h => exact List.nodup_cons.mpr ⟨h, once⟩
    have qsAll : ∀ q ∈ qs, PortfolioOf r.c r.pid r.dex q := by
      intro q m
      dsimp only [qs] at m
      split at m
      next => exact (portfolios q).mp (all q m)
      next =>
        rcases List.mem_cons.mp m with rfl | m
        · exact mine
        · exact (portfolios q).mp (all q m)
    have qsComplete : ∀ q, PortfolioOf r.c r.pid r.dex q → held r.c q r.mkt.key ≠ [] → q ∈ qs := by
      intro q isq nonempty
      by_cases same : q = r.pfl.key
      · exact same ▸ has
      have eq : held r.after q r.mkt.key = held r.c q r.mkt.key :=
        held_of (by unfold positions; rw [other_portfolio f isq same])
      have : q ∈ ps := complete q ((portfolios q).mpr isq) (by rw [eq]; exact nonempty)
      dsimp only [qs]
      split
      next => exact this
      next => exact List.mem_cons_of_mem _ this
    obtain ⟨long, short⟩ := sums qs qsOnce qsAll qsComplete
    have each (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
        (old : withoutHolder r.c qs r.mkt.key side = 0)
        (new : 0 ≤ withoutHolder r.after ps r.mkt.key side) : withoutHolder r.after ps r.mkt.key side = 0 := by
      have flat : SIDE_FLAT ≠ side := by
        rcases two with rfl | rfl <;> decide
      have same : exactOn side r.m' = exactOn side r.m := by
        funext x
        have fac : r.m'.factorLong.toNat = r.m.factorLong.toNat ∧ r.m'.factorShort.toNat = r.m.factorShort.toNat := by
          obtain ⟨-, -, -, -, long', short', -⟩ := others_keep f
          rw [long', short']
          constructor
          all_goals
            repeat' split
            all_goals first | exact flat_.1.symm | exact flat_.2.symm | rfl
        unfold exactOn Audit.sideFactor
        rw [UInt64.toNat_inj.mp fac.1, UInt64.toNat_inj.mp fac.2]
      -- the sum after is the sum before, without the closed position
      have lists : ExactSums.held r.after ps r.mkt.key (exactOn side r.m) =
          ExactSums.held r.after qs r.mkt.key (exactOn side r.m) := by
        dsimp only [qs]
        split
        next => rfl
        next out =>
          have empty : held r.after r.pfl.key r.mkt.key = [] := by
            refine Classical.byContradiction fun h => out (complete _ ((portfolios _).mpr mine) h)
          have zero : ExactSums.own r.after r.pfl.key r.mkt.key (exactOn side r.m) = 0 := by
            have none_ : ∀ x ∈ (positions r.after r.pfl.key).filter (·.market = r.mkt.key), exactOn side r.m x = 0 := by
              intro x m
              obtain ⟨inPos, here⟩ := List.mem_filter.mp m
              by_cases s : x.side = SIDE_FLAT
              · exact ExactSums.exact_other (s ▸ flat)
              have : x ∈ held r.after r.pfl.key r.mkt.key :=
                List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPos, decide_eq_true s⟩, here⟩
              rw [empty] at this
              exact nomatch this
            unfold ExactSums.own
            rw [List.map_congr_left (g := fun _ => (0 : Rat)) none_]
            clear none_
            induction (positions r.after r.pfl.key).filter (·.market = r.mkt.key) with
            | nil => rfl
            | cons _ _ ih =>
              rw [List.map_cons, List.sum_cons, ih]
              exact Rat.add_zero 0
          unfold ExactSums.held
          rw [List.map_cons, List.sum_cons, zero, Rat.zero_add]
      have less : ExactSums.held r.after qs r.mkt.key (exactOn side r.m) + exactOn side r.m l =
          ExactSums.held r.c qs r.mkt.key (exactOn side r.m) := by
        have others : ExactSums.held r.after (qs.erase r.pfl.key) r.mkt.key (exactOn side r.m) =
            ExactSums.held r.c (qs.erase r.pfl.key) r.mkt.key (exactOn side r.m) := by
          refine congrArg List.sum (List.map_congr_left fun q m => ?_)
          have ne : q ≠ r.pfl.key := fun e => qsOnce.not_mem_erase (e ▸ m)
          unfold ExactSums.own positions
          rw [other_portfolio f (qsAll q (List.mem_of_mem_erase m)) ne]
        have mine_ := rat_own_here f side two r.m
        unfold ExactSums.held at others ⊢
        rw [ExactSums.sum_erase _ _ qs has, ExactSums.sum_erase (fun p => ExactSums.own r.c p r.mkt.key (exactOn side r.m)) _ qs has]
        grind
      have total : ExactSums.held r.c qs r.mkt.key (exactOn side r.m) =
          ((if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat : Rat) := by
        rw [ExactSums.withoutHolder_eq] at old
        change ((if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat : Rat) -
          ExactSums.held r.c qs r.mkt.key (exactOn side r.m) = 0 at old
        grind
      -- the closed position held whole contracts
      have exact_ : exactOn side r.m l = if l.side = side then (contractsN : Rat) else 0 := by
        unfold exactOn
        split
        next s =>
          rw [sideF, factor, qtyIs]
          have parts : ((Audit.PARTS : Nat) : Rat) ≠ 0 := by decide +kernel
          have one : ((Audit.FACTOR_ONE : Nat) : Rat) ≠ 0 := by decide +kernel
          rw [Rat.natCast_mul, Rat.natCast_mul]
          grind
        next => rfl
      have oi : ((if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat : Rat) ≤
          ExactSums.held r.after qs r.mkt.key (exactOn side r.m) := by
        have nonneg : (0 : Rat) ≤ ExactSums.held r.after qs r.mkt.key (exactOn side r.m) :=
          ExactSums.sum_nonneg _ (fun p => ExactSums.own_nonneg _ _ _ _ _) _
        have covers : exactOn side r.m l ≤ ExactSums.held r.c qs r.mkt.key (exactOn side r.m) := by
          have := less
          grind
        have nat : (if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat = 0 ∨
            (if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat =
              (if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat -
                (if l.side = side then contractsN else 0) := by
          obtain ⟨-, -, -, -, -, -, long', short'⟩ := others_keep f
          rw [gone] at long' short'
          have other : (if l.side = SIDE_LONG then 0 else contractsN) =
              if l.side = SIDE_SHORT then contractsN else 0 := by
            rcases sideIs with s | s
            · simp [s, show SIDE_LONG ≠ SIDE_SHORT by decide]
            · simp [s, show SIDE_SHORT ≠ SIDE_LONG by decide]
          rw [other] at short'
          rcases two with rfl | rfl
          · simp only [↓reduceIte]
            rw [long']
            exact (Decidable.em _).imp (fun h => ite_eq_left h) fun h => ite_eq_right h
          · simp only [show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte]
            rw [short']
            exact (Decidable.em _).imp (fun h => ite_eq_left h) fun h => ite_eq_right h
        rcases nat with zero | rest
        · rw [zero]
          exact nonneg
        have le : (if l.side = side then contractsN else 0) ≤
            (if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat := by
          rw [total, exact_] at covers
          split at covers <;> rename_i s
          · rw [ite_eq_left s]
            exact Rat.natCast_le_natCast.mp covers
          · rw [ite_eq_right s]
            exact Nat.zero_le _
        have cast : exactOn side r.m l = ((if l.side = side then contractsN else 0 : Nat) : Rat) := by
          rw [exact_]
          split <;> rfl
        have sum : (((if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat +
            (if l.side = side then contractsN else 0) : Nat) : Rat) =
            ((if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat : Rat) := by
          exact congrArg _ (by omega)
        rw [Rat.natCast_add, ← cast] at sum
        grind
      have le : withoutHolder r.after ps r.mkt.key side ≤ 0 := by
        rw [ExactSums.withoutHolder_eq]
        change ((if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat : Rat) -
          ExactSums.held r.after ps r.mkt.key (exactOn side r.m') ≤ 0
        rw [same, lists]
        grind
      exact Rat.le_antisymm le new
    have new := after.1 ps once (fun q m => (portfolios q).mpr ((portfolios q).mp (all q m))) r.mkt.key is
    exact ⟨each _ (.inl rfl) long new.2.2.1, each _ (.inr rfl) short new.2.2.2.1⟩
  · have rest : ∀ a ∉ [r.mkt.key, r.pfl.key], r.after.acctOrEmpty a = r.c.acctOrEmpty a := f.others
    have same : ∀ q, PortfolioOf r.c r.pid dex q → held r.after q k = held r.c q k := by
      intro q isq
      by_cases mine : q = r.pfl.key
      rotate_left
      · refine held_of ?_
        unfold positions
        rw [rest q]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => not_portfolio f (e ▸ isq), mine⟩
      subst mine
      obtain ⟨others, kept, gone⟩ := f.places
      rw [held_eight, held_eight]
      refine filter_map_same _ _ _ _ fun j small => ?_
      by_cases at_ : j = i
      rotate_left
      · rw [others j (List.mem_range.mp small) at_]
        exact ⟨rfl, fun _ => rfl⟩
      subst at_
      have lOther : l.market ≠ k := fun e => market (e.symm.trans f.market)
      rw [f.here]
      have no : (decide (l.market = k) && (decide (l.side ≠ SIDE_FLAT) && decide (l.active ≠ 0))) = false := by
        rw [decide_eq_false lOther, Bool.false_and]
      have no' : ∀ x : Rec.Leg, x = positionIn (r.after.acctOrEmpty r.pfl.key).data j →
          (decide (x.market = k) && (decide (x.side ≠ SIDE_FLAT) && decide (x.active ≠ 0))) = false := by
        intro x e
        by_cases z : l.posPnl = 0
        · rw [e, gone z, decide_eq_false (show ¬ noPosition.active ≠ 0 from fun h => h rfl), Bool.and_false,
            Bool.and_false]
        · rw [e, kept z, decide_eq_false (show ¬ (flatOf l).side ≠ SIDE_FLAT from fun h => h rfl), Bool.false_and,
            Bool.and_false]
      rw [no' _ rfl, no]
      exact ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
    have record : marketAt r.after k = marketAt r.c k := by
      unfold marketAt
      rw [rest k]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨market, fun e => not_market f (e ▸ before)⟩
    have olds : ∀ q ∈ ps, PortfolioOf r.c r.pid dex q := fun q m => (portfolios q).mp (all q m)
    have zero := sums ps once olds fun q isq nonempty => complete q ((portfolios q).mpr isq) ((same q isq).symm ▸ nonempty)
    have equal (side : UInt8) : withoutHolder r.after ps k side = withoutHolder r.c ps k side := by
      have flat : ∀ q ∈ ps, ∀ side : UInt8,
          ExactSums.own r.after q k (exactOn side (marketAt r.c k)) =
          ExactSums.own r.c q k (exactOn side (marketAt r.c k)) := by
        intro q m side
        by_cases mine : q = r.pfl.key
        · subst mine
          obtain ⟨others, kept, gone⟩ := f.places
          rw [ExactSums.own_eq, ExactSums.own_eq]
          refine congrArg List.sum (List.map_congr_left fun j small => ?_)
          by_cases at_ : j = i
          rotate_left
          · simp only [ExactSums.part, others j (List.mem_range.mp small) at_]
          subst at_
          have lOther : l.market ≠ k := fun e => market (e.symm.trans f.market)
          have a : ExactSums.part (r.c.acctOrEmpty r.pfl.key).data k (exactOn side (marketAt r.c k)) j = 0 := by
            unfold ExactSums.part
            rw [f.here]
            exact ite_eq_right fun h => lOther h.2
          rw [a]
          unfold ExactSums.part
          by_cases z : l.posPnl = 0
          · exact ite_eq_right fun h => h.1 (gone z ▸ rfl)
          · rw [kept z]
            exact ite_eq_right fun h => lOther h.2
        · unfold ExactSums.own positions
          rw [rest q]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun e => not_portfolio f (e ▸ olds q m), mine⟩
      rw [ExactSums.withoutHolder_eq, ExactSums.withoutHolder_eq, record]
      exact congrArg _ (congrArg List.sum (List.map_congr_left fun q m => flat q m side))
    rw [equal, equal]
    exact zero

end Percolator.Core.Proofs.Lent
