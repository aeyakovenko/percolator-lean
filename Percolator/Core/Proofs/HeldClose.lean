import Percolator.Core.Proofs.HeldRefresh

/-!
# Closing broke positions keeps a holder for every contract, unless it cuts a side

In an active market that was never cut both sides have holders, so to close a position there is to cut the other side.
In a market that winds down the closed side counts exactly the contracts of the position less.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.PortfolioText

attribute [local irreducible] positions exactOn in
theorem close_held (r : PortfolioText.Call IxOp.liquidate) (h : r.Happened) (dex k : Pubkey)
    (sane : Sane r.c r.pid dex) (covered : Listed r.c r.pid dex k)
    (old : MarketOf r.c r.pid dex k → Uncut (marketAt r.c k))
    (new : MarketOf r.after r.pid dex k → Uncut (marketAt r.after k)) (was : Held r.c r.pid dex k) :
    Held r.after r.pid dex k := by
  have which : r.isRefresh ∨ r.isClose := .inr rfl
  obtain ⟨-, pflOld, keys, -, -⟩ := Proofs.PortfolioRan.wholePortfolio r which h
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, -, -, pflNew, marketsNew⟩ := Proofs.PortfolioSane.headerStays r which h
  obtain ⟨stay, came⟩ := Proofs.PortfolioThen.positionsStay r which h
  have happened := h.2
  have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  -- a market of this call, or nothing happened at the address
  have named : ∀ a, (∃ l ∈ r.mine, l.market = a) ∨ a = r.portfolio.key ∨ r.after.acctOrEmpty a = r.c.acctOrEmpty a := by
    intro a
    by_cases mine : a = r.portfolio.key
    · exact .inr (.inl mine)
    by_cases market : a ∈ r.markets.map (·.key)
    · obtain ⟨l, member, rfl⟩ := List.mem_map.mp (keys.mem_iff.mp market)
      exact .inl ⟨l, member, rfl⟩
    refine .inr (.inr (r.after_of_onlyChanges h.1 only ?_))
    simp only [List.mem_cons, not_or]
    exact ⟨mine, market⟩
  have others : ∀ a, a ≠ r.portfolio.key →
      (¬ PortfolioOf r.c r.pid dex a ∧ ¬ PortfolioOf r.after r.pid dex a) ∨ r.after.acctOrEmpty a = r.c.acctOrEmpty a := by
    intro a ne
    rcases named a with ⟨l, member, rfl⟩ | same | same
    · have own := ((happened.2.1 r.portfolio.key pflOld).2.2.2 l member).1
      obtain ⟨m, inside, key⟩ :=
        List.mem_map.mp (keys.mem_iff.mpr (List.mem_map_of_mem (f := fun x : Rec.Leg => x.market) member))
      refine .inl ⟨fun is => absurd (own.2.1.symm.trans is.2.1) apart, fun is => ?_⟩
      have size := (marketsNew m inside).2.1
      rw [key] at size
      exact absurd (size.symm.trans is.2.1) apart
    · exact absurd same ne
    · exact .inr same
  have unchanged : ∀ p, r.after.acctOrEmpty p = r.c.acctOrEmpty p → ∀ d,
      (PortfolioOf r.after r.pid d p ↔ PortfolioOf r.c r.pid d p) ∧ held r.after p k = held r.c p k := by
    intro p same d
    refine ⟨?_, held_of (by unfold positions; rw [same])⟩
    unfold PortfolioOf portfolioAt
    rw [same]
  -- a market of another DEX is not one of the call
  by_cases dexIs : dex = r.dex.key
  rotate_left
  · have counts : Counts r.c r.after r.pid dex k := by
      intro is
      rcases named k with ⟨l, member, rfl⟩ | rfl | same
      · obtain ⟨m, inside, key⟩ :=
          List.mem_map.mp (keys.mem_iff.mpr (List.mem_map_of_mem (f := fun x : Rec.Leg => x.market) member))
        have now := (marketsNew m inside).2.2.2
        rw [key] at now
        exact absurd (is.2.2.2.symm.trans now) dexIs
      · exact absurd (is.2.1.symm.trans pflNew.2.1) apart
      · exact Counts.unchanged same is
    refine held_keeps was counts old new fun a => ?_
    by_cases mine : a = r.portfolio.key
    · subst mine
      exact ⟨fun is => absurd (is.2.2.2.symm.trans pflOld.2.2.2) dexIs,
        fun is => absurd (is.2.2.2.symm.trans pflNew.2.2.2) dexIs⟩
    rcases others a mine with ⟨no, no'⟩ | same
    · exact ⟨fun is => absurd is no, fun is => absurd is no'⟩
    · exact Keeps.unchanged same
  subst dexIs
  have sane' := Proofs.PortfolioSane.sane_after which h
  have shape := happened.2.1 r.portfolio.key pflOld
  have unique := shape.2.2.1
  have unique' := (sane'.2.1 r.portfolio.key pflNew).2.2.1
  -- every open position that is there afterwards was there, written alike
  have from_ : ∀ l' ∈ r.mine', l'.side ≠ SIDE_FLAT → ∃ l ∈ r.mine, l.market = l'.market ∧ Alike l l' := by
    intro l' inside' open'
    obtain ⟨l, inside, id, broke, done, spent⟩ := came l' inside'
    obtain ⟨-, kept⟩ := stay l inside broke spent
    obtain ⟨x, inX, eq⟩ := kept done
    have : x = l' := by
      refine same_id (fun y : Rec.Leg => y.marketId) unique' x inX l' inside' ?_
      change x.marketId = l'.marketId
      rw [← id, eq]
    subst this
    refine ⟨l, inside, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [eq]
  have back : ∀ p, PortfolioOf r.after r.pid r.dex.key p → ∀ l' ∈ held r.after p k,
      PortfolioOf r.c r.pid r.dex.key p ∧ ∃ l ∈ held r.c p k, Alike l l' := by
    intro p isP l' member
    by_cases mine : p = r.portfolio.key
    · subst mine
      obtain ⟨inside', open', here⟩ := mem_held.mp member
      obtain ⟨l, inside, market, alike⟩ := from_ l' inside' open'
      refine ⟨pflOld, l, mem_held.mpr ⟨inside, ?_, market.trans here⟩, alike⟩
      rw [← alike.2.2]
      exact open'
    rcases others p mine with ⟨-, no⟩ | same
    · exact absurd isP no
    · have both := unchanged p same r.dex.key
      exact ⟨both.1.mp isP, l', both.2 ▸ member, rfl, rfl, rfl⟩
  have foreign : ∀ p, PortfolioOf r.c r.pid r.dex.key p → p ≠ r.portfolio.key → ∀ l ∈ held r.c p k,
      PortfolioOf r.after r.pid r.dex.key p ∧ ∃ l' ∈ held r.after p k, Alike l l' := by
    intro p isP mine l member
    rcases others p mine with ⟨no, -⟩ | same
    · exact absurd isP no
    · have both := unchanged p same r.dex.key
      exact ⟨both.1.mpr isP, l, both.2 ▸ member, rfl, rfl, rfl⟩
  intro is
  by_cases closed : ∃ l ∈ r.mine, l.market = k ∧ r.Goes l
  rotate_left
  -- nothing of this market is closed
  · have counts : Counts r.c r.after r.pid r.dex.key k := by
      intro is
      rcases named k with ⟨l, member, rfl⟩ | rfl | same
      · have goes : ¬ r.Goes l := fun g => closed ⟨l, member, rfl, g⟩
        have change := (stay l member (fun broke => goes (.inl ⟨rfl, broke⟩)) fun spent => goes (.inr spent)).1
        have own := ((shape).2.2.2 l member).1
        have dexOld : (marketAt r.c l.market).dex = r.dex.key := by
          have := is.2.2.2
          rw [change] at this
          exact this
        refine ⟨⟨own.1, own.2.1, own.2.2.1, dexOld⟩, ?_, ?_⟩
        all_goals
          rw [change]
          rfl
      · exact absurd (is.2.1.symm.trans pflNew.2.1) apart
      · exact Counts.unchanged same is
    refine held_alike sane sane' was counts old new (fun p isP l member => ?_) back is
    by_cases mine : p = r.portfolio.key
    rotate_left
    · exact foreign p isP mine l member
    subst mine
    obtain ⟨inside, open_, here⟩ := mem_held.mp member
    have goes : ¬ r.Goes l := fun g => closed ⟨l, inside, here, g⟩
    obtain ⟨l', inside', eq⟩ := (stay l inside (fun broke => goes (.inl ⟨rfl, broke⟩))
      fun spent => goes (.inr spent)).2 fun done => open_ done.1
    have alike : Alike l l' := by
      refine ⟨?_, ?_, ?_⟩
      all_goals
        rw [eq]
    refine ⟨pflNew, l', mem_held.mpr ⟨inside', ?_, ?_⟩, alike⟩
    · rw [alike.2.2]
      exact open_
    · rw [eq]
      exact here
  -- a position of this market is closed
  obtain ⟨l, member, rfl, goes⟩ := closed
  have own := (shape.2.2.2 l member).1
  have before : MarketOf r.c r.pid r.dex.key l.market := own
  have change := Proofs.PortfolioMoney.othersInTheMarket r rfl h l member goes
  dsimp only at change
  obtain ⟨-, -, statusIs, -, -, holdLong, holdShort, facLong, facShort, activeOi, windOi⟩ := change
  have flat_ : Uncut (r.m l) := old before
  have uncut' : Uncut (marketAt r.after l.market) := new is
  have facts_ := shape.2.2.2 l member
  have sideValues := facts_.2.2.2.1
  -- a flat position is never closed
  have open_ : l.side ≠ SIDE_FLAT := by
    intro flat
    rcases goes with ⟨-, broke⟩ | spent
    · have zero : l.qty = 0 := facts_.2.2.2.2.1.mp flat
      have none_ : r.result l = 0 := by
        unfold Call.result resultOf
        rw [zero, UInt64.toNat_zero]
        simp only [Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
        omega
      have loss : r.loss l = 0 := by
        unfold Call.loss
        rw [none_]
        omega
      unfold Call.Broke Call.missing Call.debt at broke
      rw [loss] at broke
      omega
    · exact spent.2.1.1 flat
  have sideIs := sideValues.resolve_left open_
  have mineHeld : l ∈ held r.c r.portfolio.key l.market := mem_held.mpr ⟨member, open_, rfl⟩
  obtain ⟨factor, contractsN, qtyIs⟩ := (was before).1 r.portfolio.key pflOld l
    (List.mem_filter.mp mineHeld).1 rfl
  have sideF : (Audit.sideFactor l (r.m l)).toNat = Audit.FACTOR_ONE := by
    unfold Audit.sideFactor
    split
    · exact flat_.1
    · exact flat_.2
  have held_contracts : contracts l (r.m l) = contractsN := by
    unfold contracts
    rw [sideF, factor, qtyIs, Nat.mul_comm Audit.PARTS, Nat.mul_assoc, Nat.mul_comm Audit.PARTS]
    exact Nat.mul_div_cancel _ (by decide)
  have some_ : 0 < contractsN := by
    refine Nat.pos_of_ne_zero fun zero => open_ (facts_.2.2.2.2.1.mpr ?_)
    refine UInt64.toNat_inj.mp ?_
    rw [qtyIs, zero]
    rfl
  have exact_ : ∀ side, exactOn side (r.m l) l = if l.side = side then (contractsN : Rat) else 0 := by
    intro side
    unfold exactOn
    split
    next s =>
      rw [sideF, factor, qtyIs]
      have parts : ((Audit.PARTS : Nat) : Rat) ≠ 0 := by decide +kernel
      have one : ((Audit.FACTOR_ONE : Nat) : Rat) ≠ 0 := by decide +kernel
      rw [Rat.natCast_mul, Rat.natCast_mul]
      grind
    next => rfl
  -- the closed position is part of its side's contracts
  have covers : contractsN ≤ (if l.side = SIDE_LONG then (r.m l).oiLong else (r.m l).oiShort).toNat := by
    have alone := sane.1 [r.portfolio.key] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      (fun p m => List.mem_singleton.mp m ▸ pflOld) l.market before
    have nonneg : 0 ≤ withoutHolder r.c [r.portfolio.key] l.market l.side := by
      rcases sideIs with s | s <;> rw [s]
      · exact alone.2.2.1
      · exact alone.2.2.2.1
    have notFlat : SIDE_FLAT ≠ l.side := fun e => open_ e.symm
    rw [ExactSums.withoutHolder_eq] at nonneg
    change 0 ≤ ((if l.side = SIDE_LONG then (r.m l).oiLong else (r.m l).oiShort).toNat : Rat) -
      ExactSums.held r.c [r.portfolio.key] l.market (exactOn l.side (r.m l)) at nonneg
    unfold ExactSums.held at nonneg
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero, own_held _ _ _ notFlat,
      held_one sane pflOld mineHeld, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero,
      exact_, ite_eq_left rfl] at nonneg
    exact Rat.natCast_le_natCast.mp (by grind)
  -- the market winds down: an active one would have cut a side
  have winds : (marketAt r.after l.market).status = STATUS_WINDDOWN := by
    refine Classical.byContradiction fun no => ?_
    have unchanged_ := statusIs.resolve_right no
    have active : (r.m l).status = STATUS_ACTIVE := by
      rcases goes with ⟨-, broke⟩ | spent
      · rcases Proofs.PortfolioMoney.closedAtAYoungPrice r rfl h l member broke with winding | young
        · exact absurd (unchanged_.trans winding) no
        · exact young.1
      · exact spent.2.1.2.2.2.2.1
    have still : (marketAt r.after l.market).status = STATUS_ACTIVE := unchanged_.trans active
    have lim := (sane.limits _ before)
    have both : (r.m l).oiLong = (r.m l).oiShort := lim.1 active
    -- so the other side has a holder
    obtain ⟨ps, once, theirs, complete⟩ := covered
    obtain ⟨zeroLong, zeroShort⟩ := (was before).2 ps once theirs complete
    have holders_ := sane.1 ps once theirs l.market before
    have other (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
        (zero : withoutHolder r.c ps l.market side = 0)
        (le : heldIn r.c ps l.market (holds side) ≤
          (if side = SIDE_LONG then (r.m l).holdersLong else (r.m l).holdersShort).toNat)
        (some__ : 0 < (if side = SIDE_LONG then (r.m l).oiLong else (r.m l).oiShort).toNat) :
        (if side = SIDE_LONG then (r.m l).holdersLong else (r.m l).holdersShort).toNat ≠ 0 := by
      intro none_
      rw [none_] at le
      have nothing := ExactSums.held_none (m := r.m l) (Nat.le_zero.mp le)
      rw [ExactSums.withoutHolder_eq] at zero
      change ((if side = SIDE_LONG then (r.m l).oiLong else (r.m l).oiShort).toNat : Rat) -
        ExactSums.held r.c ps l.market (exactOn side (r.m l)) = 0 at zero
      rw [nothing] at zero
      have : (0 : Rat) < ((if side = SIDE_LONG then (r.m l).oiLong else (r.m l).oiShort).toNat : Rat) :=
        Rat.natCast_lt_natCast.mpr some__
      grind
    -- and loses a share of its factor
    have less (all : Nat) (pos : 0 < all) : Audit.FACTOR_ONE * (all - contractsN) / all < Audit.FACTOR_ONE := by
      refine (Nat.div_lt_iff_lt_mul pos).mpr ?_
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    have notZero : (0 : Nat) ≠ Audit.FACTOR_ONE := by decide
    have activeNot : ¬ (marketAt r.after l.market).status ≠ STATUS_ACTIVE := fun e => e still
    rcases sideIs with s | s
    · have long : 0 < (r.m l).oiLong.toNat := by
        rw [s, ite_eq_left rfl] at covers
        omega
      have short : (r.m l).holdersShort.toNat ≠ 0 := by
        have := other SIDE_SHORT (.inr rfl) zeroShort holders_.2.1 (by
          rw [ite_eq_right (show SIDE_SHORT ≠ SIDE_LONG by decide), ← both]
          exact long)
        rwa [ite_eq_right (show SIDE_SHORT ≠ SIDE_LONG by decide)] at this
      simp only [s, ↓reduceIte, Nat.sub_zero] at facShort
      rw [ite_eq_right short, ite_eq_right activeNot, flat_.2, held_contracts] at facShort
      have shortNow := uncut'.2
      rw [facShort] at shortNow
      split at shortNow
      · exact notZero shortNow
      · exact Nat.ne_of_lt (less _ long) shortNow
    · have short : 0 < (r.m l).oiShort.toNat := by
        rw [s, ite_eq_right (show SIDE_SHORT ≠ SIDE_LONG by decide)] at covers
        omega
      have long : (r.m l).holdersLong.toNat ≠ 0 := by
        have := other SIDE_LONG (.inl rfl) zeroLong holders_.1 (by
          rw [ite_eq_left rfl, both]
          exact short)
        rwa [ite_eq_left rfl] at this
      simp only [s, show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte, Nat.sub_zero] at facLong
      rw [ite_eq_right long, ite_eq_right activeNot, flat_.1, held_contracts] at facLong
      have longNow := uncut'.1
      rw [facLong] at longNow
      split at longNow
      · exact notZero longNow
      · exact Nat.ne_of_lt (less _ short) longNow
  have closedOi := windOi winds
  refine held_less sane sane' was r.portfolio.key (fun side => if l.side = side then (contractsN : Rat) else 0)
    (fun side => ?_) (fun _ => ⟨before, fun side two => ?_⟩) old new foreign (fun _ side two x member' => ?_)
    (fun _ => pflNew) back is
  · split
    · exact Rat.natCast_nonneg
    · exact Rat.le_refl
  · rw [held_contracts] at closedOi
    have no : SIDE_SHORT ≠ SIDE_LONG := by decide
    have no' : SIDE_LONG ≠ SIDE_SHORT := by decide
    have nat (all now : UInt64) (here : now.toNat = all.toNat - contractsN) (le : contractsN ≤ all.toNat) :
        (now.toNat : Rat) + (contractsN : Rat) ≤ (all.toNat : Rat) := by
      rw [← Rat.natCast_add]
      exact Rat.natCast_le_natCast.mpr (by omega)
    have same (all now : UInt64) (here : now = all) : (now.toNat : Rat) + 0 ≤ (all.toNat : Rat) := by
      rw [here, Rat.add_zero]
      exact Rat.le_refl
    rcases sideIs with s | s
    · simp only [s, ↓reduceIte] at closedOi covers ⊢
      split at closedOi
      · rcases two with rfl | rfl
        · exact .inl closedOi.1
        · exact .inl closedOi.2
      · rcases two with rfl | rfl
        · simp only [↓reduceIte]
          exact .inr (nat _ _ closedOi.1 covers)
        · simp only [no, no', ↓reduceIte]
          exact .inr (same _ _ closedOi.2)
    · simp only [s, no, ↓reduceIte] at closedOi covers ⊢
      split at closedOi
      · rcases two with rfl | rfl
        · exact .inl closedOi.1
        · exact .inl closedOi.2
      · rcases two with rfl | rfl
        · simp only [no, ↓reduceIte]
          exact .inr (same _ _ closedOi.2)
        · simp only [no, ↓reduceIte]
          exact .inr (nat _ _ closedOi.1 covers)
  · have same : x = l := by
      have one := held_one sane pflOld mineHeld
      rw [one] at member'
      exact List.mem_singleton.mp member'
    rw [same, show marketAt r.c l.market = r.m l from rfl, exact_]
    exact Rat.le_refl

end Percolator.Core.Proofs.Lent
