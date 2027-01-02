import Percolator.Core.Proofs.HeldMembers
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.PortfolioSane

/-!
# A refresh keeps a holder for every contract

It moves money and margins. No position changes its side, size or factor, and no market its contracts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.PortfolioText

attribute [local irreducible] positions in
theorem refresh_held (r : PortfolioText.Call IxOp.refreshLeg) (h : r.Happened) (dex k : Pubkey)
    (sane : Sane r.c r.pid dex) (old : MarketOf r.c r.pid dex k → Uncut (marketAt r.c k))
    (new : MarketOf r.after r.pid dex k → Uncut (marketAt r.after k)) (was : Held r.c r.pid dex k) :
    Held r.after r.pid dex k := by
  have which : r.isRefresh ∨ r.isClose := .inl rfl
  have refresh : r.isRefresh := rfl
  have notClose : ¬ r.isClose := fun e => absurd e (show IxOp.refreshLeg ≠ IxOp.liquidate by decide)
  obtain ⟨-, pflOld, keys, -, -⟩ := Proofs.PortfolioRan.wholePortfolio r which h
  obtain ⟨only, pflData, marketData⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, -, -, pflNew, marketsNew⟩ := Proofs.PortfolioSane.headerStays r which h
  obtain ⟨stay, came⟩ := Proofs.PortfolioThen.positionsStay r which h
  have happened := h.2
  have moved : ∀ l ∈ r.mine, OnlyMoneyMoved (r.m l) (marketAt r.after l.market) ∧
      (¬ r.Done l → ∃ l' ∈ r.mine', l' = { l with entryK := l'.entryK, posPnl := l'.posPnl, lockedMm := l'.lockedMm,
                                                  cachedMm := l'.cachedMm, cachedIm := l'.cachedIm }) := by
    intro l member
    exact stay l member (Proofs.PortfolioMoney.brokeIsRefused r refresh h l member) fun spent => notClose spent.1
  have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  -- a market of this call, or nothing happened at the address
  have named : ∀ a, (∃ l ∈ r.mine, l.market = a) ∨ a = r.portfolio.key ∨ r.after.acctOrEmpty a = r.c.acctOrEmpty a := by
    intro a
    by_cases mine : a = r.portfolio.key
    · exact .inr (.inl mine)
    by_cases market : a ∈ r.markets.map (·.key)
    · have := keys.mem_iff.mp market
      obtain ⟨l, member, rfl⟩ := List.mem_map.mp this
      exact .inl ⟨l, member, rfl⟩
    refine .inr (.inr (r.after_of_onlyChanges h.1 only ?_))
    simp only [List.mem_cons, not_or]
    exact ⟨mine, market⟩
  have counts : Counts r.c r.after r.pid dex k := by
    intro is
    rcases named k with ⟨l, member, rfl⟩ | rfl | same
    · have change := (moved l member).1
      have before : MarketOf r.c r.pid dex l.market := by
        have own := ((happened.2.1 r.portfolio.key pflOld).2.2.2 l member).1
        have dexIs : (marketAt r.c l.market).dex = dex := by
          have := is.2.2.2
          rw [change] at this
          exact this
        exact ⟨own.1, own.2.1, own.2.2.1, dexIs⟩
      refine ⟨before, ?_, ?_⟩
      · rw [change]
        rfl
      · rw [change]
        rfl
    · exact absurd (is.2.1.symm.trans pflNew.2.1) apart
    · exact Counts.unchanged same is
  -- any other account is no portfolio before and after, or the same
  have others : ∀ a, a ≠ r.portfolio.key →
      (¬ PortfolioOf r.c r.pid dex a ∧ ¬ PortfolioOf r.after r.pid dex a) ∨ r.after.acctOrEmpty a = r.c.acctOrEmpty a := by
    intro a ne
    rcases named a with ⟨l, member, rfl⟩ | same | same
    · have own := ((happened.2.1 r.portfolio.key pflOld).2.2.2 l member).1
      have market : ∃ m ∈ r.markets, m.key = l.market := by
        have := keys.mem_iff.mpr (List.mem_map_of_mem (f := fun x : Rec.Leg => x.market) member)
        exact List.mem_map.mp this
      obtain ⟨m, inside, key⟩ := market
      refine .inl ⟨fun is => absurd (own.2.1.symm.trans is.2.1) apart, fun is => ?_⟩
      have size := (marketsNew m inside).2.1
      rw [key] at size
      exact absurd (size.symm.trans is.2.1) apart
    · exact absurd same ne
    · exact .inr same
  by_cases dexIs : dex = r.dex.key
  rotate_left
  · refine held_keeps was counts old new fun a => ?_
    by_cases mine : a = r.portfolio.key
    · subst mine
      exact ⟨fun is => absurd (is.2.2.2.symm.trans pflOld.2.2.2) dexIs,
        fun is => absurd (is.2.2.2.symm.trans pflNew.2.2.2) dexIs⟩
    rcases others a mine with ⟨no, no'⟩ | same
    · exact ⟨fun is => absurd is no, fun is => absurd is no'⟩
    · exact Keeps.unchanged same
  subst dexIs
  have sane' := Proofs.PortfolioSane.sane_after which h
  -- an open position of mine is there afterwards, written alike
  have kept : ∀ l ∈ r.mine, l.side ≠ SIDE_FLAT → ∃ l' ∈ r.mine', l'.marketId = l.marketId ∧ l'.market = l.market ∧
      Alike l l' := by
    intro l member open_
    obtain ⟨l', inside, eq⟩ := (moved l member).2 fun done => open_ done.1
    refine ⟨l', inside, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [eq]
  have unchanged : ∀ p, r.after.acctOrEmpty p = r.c.acctOrEmpty p →
      (PortfolioOf r.after r.pid r.dex.key p ↔ PortfolioOf r.c r.pid r.dex.key p) ∧ held r.after p k = held r.c p k := by
    intro p same
    refine ⟨?_, held_of (by unfold positions; rw [same])⟩
    unfold PortfolioOf portfolioAt
    rw [same]
  refine held_alike sane sane' was counts old new (fun p isP l member => ?_) fun p isP l' member => ?_
  · by_cases mine : p = r.portfolio.key
    · subst mine
      obtain ⟨inside, open_, here⟩ := mem_held.mp member
      obtain ⟨l', inside', -, market, alike⟩ := kept l inside open_
      refine ⟨pflNew, l', mem_held.mpr ⟨inside', ?_, market.trans here⟩, alike⟩
      rw [alike.2.2]
      exact open_
    rcases others p mine with ⟨no, -⟩ | same
    · exact absurd isP no
    · have both := unchanged p same
      exact ⟨both.1.mpr isP, l, both.2 ▸ member, rfl, rfl, rfl⟩
  · by_cases mine : p = r.portfolio.key
    · subst mine
      obtain ⟨inside', open', here⟩ := mem_held.mp member
      obtain ⟨l, inside, id, -, done, -⟩ := came l' inside'
      have unique := (sane'.2.1 r.portfolio.key pflNew).2.2.1
      have open_ : l.side ≠ SIDE_FLAT := by
        intro flat
        obtain ⟨x, inX, eq⟩ := (moved l inside).2 done
        have : x = l' := by
          refine same_id (fun y : Rec.Leg => y.marketId) unique x inX l' inside' ?_
          change x.marketId = l'.marketId
          rw [← id, eq]
        refine open' ?_
        rw [← this, eq]
        exact flat
      obtain ⟨x, inX, id', market, alike⟩ := kept l inside open_
      have : x = l' := same_id (fun y : Rec.Leg => y.marketId) unique x inX l' inside' (id'.trans id)
      subst this
      exact ⟨pflOld, l, mem_held.mpr ⟨inside, open_, market.symm.trans here⟩, alike⟩
    rcases others p mine with ⟨-, no⟩ | same
    · exact absurd isP no
    · have both := unchanged p same
      exact ⟨both.1.mp isP, l', both.2 ▸ member, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.Lent
