import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.TradeLimits

/-!
# After a done trade, markets stay markets and portfolios stay portfolios (for sentence 11)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool Settle.Trader TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)

/-! ### Which accounts are markets and portfolios -/

/-- A traded market's account stays a market account, with the same key numbers. -/
theorem traded_account {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {f : Fill} (mem : f ∈ d.fills) :
    SameAccount d.before d.after f.market ∧ ∃ m', marketAt d.after f.market = marketWith (f.m d.before) m' := by
  obtain ⟨_, _, rs, a, b, -, -, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨-, -, _, -, _, -, run⟩ := calc_
  have e : rs.map (·.1) = d.fills.map (offerOf d) := (Proofs.TradeBatch.batch_iff.mp run).1
  obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp mem
  have len : rs.length = d.fills.length := by simpa using congrArg List.length e
  have pair : (f, rs[n]) ∈ d.fills.zip rs := by
    refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩
    rw [List.getElem_zip, at_]
  exact ⟨(written.markets _ pair).1, _, (written.markets _ pair).2⟩

/-- What one of the two records was and is. -/
theorem trader_of {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey} (is : p = d.a ∨ p = d.b) :
    SameAccount d.before d.after p ∧ OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
    (∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k) ∧
    (∀ j < 8, (positionIn (d.after.acctOrEmpty p).data j).active = 0 →
      positionIn (d.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (d.after.acctOrEmpty p).data ∧
    PortfolioOf d.before d.pid d.dex p := by
  obtain ⟨_, _, rs, a, b, -, -, -, written⟩ := done.calculation
  have of (w : Purse) (ys : List Position) (t : Trader d p w ys) (rec_ : PortfolioOf d.before d.pid d.dex p) :
      SameAccount d.before d.after p ∧ OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
      (∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k) ∧
      (∀ j < 8, (positionIn (d.after.acctOrEmpty p).data j).active = 0 →
        positionIn (d.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (d.after.acctOrEmpty p).data ∧
      PortfolioOf d.before d.pid d.dex p := by
    refine ⟨t.account, ?_, t.others, t.sound.1, t.sound.2, rec_⟩
    unfold OnlySums
    rw [t.header]
  rcases is with rfl | rfl
  · exact of _ _ written.first done.records.1
  · exact of _ _ written.second done.records.2

theorem stranger_of {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey}
    (a : k ≠ d.a) (b : k ≠ d.b) (m : k ∉ d.fills.map (·.market)) :
    d.after.acctOrEmpty k = d.before.acctOrEmpty k ∨
      ((d.before.acctOrEmpty k).owner ≠ d.pid ∧
        ∀ dex, ¬ MarketOf d.after d.pid dex k ∧ ¬ PortfolioOf d.after d.pid dex k) := by
  obtain ⟨_, _, rs, pa, pb, -, -, -, written⟩ := done.calculation
  by_cases other : k ∈ matcher
  · exact .inr ⟨(written.stranger k other).1, not_record_of_answer (written.stranger k other).2 d.pid⟩
  refine .inl (written.only k fun h => ?_)
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with h | h
    · exact a h
    rcases List.mem_cons.mp h with h | h
    · exact b h
    exact other h
  · exact m h

/-- Records stay records of the same kind, in the same DEX, and markets keep their number and status. -/
theorem kinds_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (k : Pubkey) :
    (MarketOf d.after d.pid d.dex k ↔ MarketOf d.before d.pid d.dex k) ∧
    (PortfolioOf d.after d.pid d.dex k ↔ PortfolioOf d.before d.pid d.dex k) ∧
    (MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k →
      (d.after.acctOrEmpty k).lamports = (d.before.acctOrEmpty k).lamports) ∧
    (MarketOf d.before d.pid d.dex k → (marketAt d.after k).marketId = (marketAt d.before k).marketId ∧
      (marketAt d.after k).status = (marketAt d.before k).status) := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have isM := (done.markets f mem).1
    obtain ⟨same, m', now⟩ := traded_account done mem
    have after : MarketOf d.after d.pid d.dex f.market := by
      refine ⟨same.1.trans isM.1, same.2.2.1.trans isM.2.1, same.2.2.2.trans isM.2.2.1, ?_⟩
      rw [now]
      exact isM.2.2.2
    have noB : ¬ PortfolioOf d.before d.pid d.dex f.market := fun h => sizes (h.2.1.symm.trans isM.2.1)
    have noA : ¬ PortfolioOf d.after d.pid d.dex f.market := fun h => sizes (h.2.1.symm.trans after.2.1)
    refine ⟨⟨fun _ => isM, fun _ => after⟩, ⟨fun h => absurd h noA, fun h => absurd h noB⟩, fun _ => same.2.1,
      fun _ => ?_⟩
    rw [now]
    exact ⟨rfl, rfl⟩
  by_cases two : k = d.a ∨ k = d.b
  · obtain ⟨same, sums, -, -, -, isP⟩ := trader_of done two
    have dex : (portfolioAt d.after k).dex = (portfolioAt d.before k).dex := by
      unfold OnlySums at sums
      rw [sums]
    have after : PortfolioOf d.after d.pid d.dex k :=
      ⟨same.1.trans isP.1, same.2.2.1.trans isP.2.1, same.2.2.2.trans isP.2.2.1, dex.trans isP.2.2.2⟩
    have noB : ¬ MarketOf d.before d.pid d.dex k := fun h => sizes (isP.2.1.symm.trans h.2.1)
    have noA : ¬ MarketOf d.after d.pid d.dex k := fun h => sizes (after.2.1.symm.trans h.2.1)
    exact ⟨⟨fun h => absurd h noA, fun h => absurd h noB⟩, ⟨fun _ => isP, fun _ => after⟩, fun _ => same.2.1,
      fun h => absurd h noB⟩
  have ne : k ≠ d.a ∧ k ≠ d.b := ⟨fun h => two (.inl h), fun h => two (.inr h)⟩
  rcases stranger_of done ne.1 ne.2 traded with same | ⟨o1, o2⟩
  · have m : marketAt d.after k = marketAt d.before k := by unfold marketAt; rw [same]
    have p : portfolioAt d.after k = portfolioAt d.before k := by unfold portfolioAt; rw [same]
    refine ⟨?_, ?_, fun _ => by rw [same], fun _ => by rw [m]; exact ⟨rfl, rfl⟩⟩
    · unfold MarketOf
      rw [same, m]
    · unfold PortfolioOf
      rw [same, p]
  · exact ⟨⟨fun h => absurd h (o2 _).1, fun h => absurd h.1 o1⟩, ⟨fun h => absurd h (o2 _).2, fun h => absurd h.1 o1⟩,
      fun h => absurd (h.elim (·.1) (·.1)) o1, fun h => absurd h.1 o1⟩

/-- The trade does not change an account that is a DEX afterwards: it writes only markets and portfolios. -/
theorem dex_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey}
    (isDex : DexOf d.after d.pid k) : d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
  have no {n : Nat} (size : (d.after.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Dex.size.toNat) : False :=
    other (size.symm.trans isDex.2.1)
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have isM := (done.markets f mem).1
    exact (no ((traded_account done mem).1.2.2.1.trans isM.2.1) (by decide)).elim
  by_cases two : k = d.a ∨ k = d.b
  · obtain ⟨same, -, -, -, -, isP⟩ := trader_of done two
    exact (no (same.2.2.1.trans isP.2.1) (by decide)).elim
  have ne : k ≠ d.a ∧ k ≠ d.b := ⟨fun h => two (.inl h), fun h => two (.inr h)⟩
  obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
  by_cases other : k ∈ matcher
  · exact absurd ((written.stranger k other).2.symm.trans isDex.2.2) (by decide)
  refine written.only k fun h => ?_
  simp only [List.cons_append, List.mem_cons, List.mem_append] at h
  rcases h with h | h | h | h
  · exact ne.1 h
  · exact ne.2 h
  · exact other h
  · exact traded h

end Percolator.Core.Proofs.TradeDone
