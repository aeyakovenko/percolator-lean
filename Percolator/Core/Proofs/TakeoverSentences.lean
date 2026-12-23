import Percolator.Core.Proofs.LockRows
import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.UntouchedRows
import Percolator.Core.Proofs.TakeoverTable

/-!
# A takeover and the promises of the front page: money booked (no tokens move), 2a, 2b and 4c
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Headline
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf read purseOf one_record positionOf Stored SameAccount)
open Percolator.Core.Proofs.Settle (sub_toNat)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-! ### The money of the records -/

/-- The market's money stays. -/
theorem market_money {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (dex : Pubkey) :
    owedBy h.after h.pid dex h.market = owedBy h.before h.pid dex h.market := by
  obtain ⟨account, rl, rs, legs, now⟩ := market_after done sane
  have isM := done.records.2.2
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have after := (kinds_after done sane h.market).1.mpr isM
  have noB (c : Chain) (x : MarketOf c h.pid h.dex h.market) : ¬ PortfolioOf c h.pid dex h.market :=
    fun y => sizes (y.2.1.symm.trans x.2.1)
  have d : MarketOf h.after h.pid dex h.market ↔ MarketOf h.before h.pid dex h.market :=
    ⟨fun x => (x.2.2.2.symm.trans after.2.2.2) ▸ isM, fun x => (x.2.2.2.symm.trans isM.2.2.2) ▸ after⟩
  unfold owedBy
  dsimp only
  by_cases m : MarketOf h.before h.pid dex h.market
  · rw [ite_eq_left (d.mpr m), ite_eq_left m, now]
    rfl
  · rw [ite_eq_right (fun x => m (d.mp x)), ite_eq_right m, ite_eq_right (noB _ isM),
      ite_eq_right (noB _ after)]

/-- The fee moves from the loser's records to the taker's. -/
theorem fee_moves {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) : ∃ fee : Nat,
    (portfolioAt h.after h.loser).capital.toNat + (portfolioAt h.after h.loser).totalLockedMm.toNat + fee =
      (portfolioAt h.before h.loser).capital.toNat + (portfolioAt h.before h.loser).totalLockedMm.toNat ∧
    (portfolioAt h.after h.taker).capital.toNat + (portfolioAt h.after h.taker).totalLockedMm.toNat =
      (portfolioAt h.before h.taker).capital.toNat + (portfolioAt h.before h.taker).totalLockedMm.toNat + fee := by
  obtain ⟨gains, other, o, b, f⟩ := filled done
  have all := facts done sane f
  have l := all.loser.cash
  have t := all.taker.cash
  have p : (h.input gains other).p = purseOf h.before h.loser := by simp only [Hit.input]
  have q : (h.input gains other).q = purseOf h.before h.taker := by simp only [Hit.input]
  rw [p] at l
  rw [q] at t
  refine ⟨b.fee.toNat, ?_, ?_⟩
  · rw [f.first.header]
    exact l
  · rw [f.second.header]
    exact t

/-- For every DEX, the records of the three accounts keep their sum, and no other record changes. -/
theorem records_booked {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (dex : Pubkey) :
    owedByAll h.after h.pid dex [h.market, h.loser, h.taker] =
      owedByAll h.before h.pid dex [h.market, h.loser, h.taker] ∧
    ∀ k ∉ [h.market, h.loser, h.taker], owedBy h.after h.pid dex k = owedBy h.before h.pid dex k := by
  refine ⟨?_, fun k out => ?_⟩
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    have same := stranger done out.2.1 out.2.2 out.1
    simp only [owedBy, MarketOf, PortfolioOf, marketAt, portfolioAt, same]
    rfl
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have of (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) (after : PortfolioOf h.after h.pid h.dex p) :
      (dex = h.dex → owedBy h.before h.pid dex p =
        (portfolioAt h.before p).capital.toNat + (portfolioAt h.before p).totalLockedMm.toNat ∧
        owedBy h.after h.pid dex p =
          (portfolioAt h.after p).capital.toNat + (portfolioAt h.after p).totalLockedMm.toNat) ∧
      (dex ≠ h.dex → owedBy h.before h.pid dex p = 0 ∧ owedBy h.after h.pid dex p = 0) := by
    have noM (c : Chain) (x : PortfolioOf c h.pid h.dex p) : ¬ MarketOf c h.pid dex p :=
      fun y => sizes (x.2.1.symm.trans y.2.1)
    unfold owedBy
    dsimp only
    rw [ite_eq_right (noM _ is), ite_eq_right (noM _ after)]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, ite_eq_left is, ite_eq_left after]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (fun x : PortfolioOf h.before h.pid dex p => e (x.2.2.2.symm.trans is.2.2.2)),
        ite_eq_right (fun x : PortfolioOf h.after h.pid dex p => e (x.2.2.2.symm.trans after.2.2.2))]
      exact ⟨rfl, rfl⟩
  have a := of h.loser done.records.1 ((kinds_after done sane _).2.1.mpr done.records.1)
  have b := of h.taker done.records.2.1 ((kinds_after done sane _).2.1.mpr done.records.2.1)
  have m := market_money done sane dex
  obtain ⟨fee, l, t⟩ := fee_moves done sane
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [m]
  by_cases e : dex = h.dex
  · rw [(a.1 e).1, (a.1 e).2, (b.1 e).1, (b.1 e).2]
    omega
  · rw [(a.2 e).1, (a.2 e).2, (b.2 e).1, (b.2 e).2]

/-- **A takeover books nothing**: what `MoneyStep` over histories asks of one call, for every DEX and every vault that
    is a token account. -/
theorem booked {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (notToken : NotATokenProgram h.pid)
    (dex : Pubkey) {vault : Pubkey} (token : (h.before.acctOrEmpty vault).owner = splTokenProgId ∨
      (h.before.acctOrEmpty vault).owner = splToken2022ProgId) :
    [h.market, h.loser, h.taker].Nodup ∧ MoneyBooked h.pid dex vault [h.market, h.loser, h.taker] h.before h.after ∧
      h.after.acctOrEmpty vault = h.before.acctOrEmpty vault := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have ours : (h.before.acctOrEmpty vault).owner ≠ h.pid := fun e => by
    rw [e] at token
    exact token.elim notToken.1 notToken.2
  have keep : h.after.acctOrEmpty vault = h.before.acctOrEmpty vault :=
    stranger done (fun e => ours (e ▸ done.records.1.1)) (fun e => ours (e ▸ done.records.2.1.1))
      (fun e => ours (e ▸ done.records.2.2.1))
  have nodup : [h.market, h.loser, h.taker].Nodup := by
    have no (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) : h.market ≠ p := fun e =>
      sizes (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_singleton]
    exact ⟨fun x => x.elim (no _ done.records.1) (no _ done.records.2.1), done.two,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  have money := records_booked done sane dex
  have same : tokens h.after vault = tokens h.before vault := by
    unfold tokens
    rw [keep]
  exact ⟨nodup, ⟨by rw [money.1, same], money.2⟩, keep⟩

/-! ### 2a and 2b -/

/-- **2b for a takeover**: no market's money falls. -/
theorem paysOnlyItsOwn {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex k : Pubkey}
    (is : MarketOf h.before h.pid dex k)
    (falls : owedBy h.after h.pid dex k < owedBy h.before h.pid dex k) : False := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k = h.market
  · rw [traded, market_money done sane dex] at falls
    exact Nat.lt_irrefl _ falls
  have no (p : Pubkey) (was : PortfolioOf h.before h.pid h.dex p) : k ≠ p := fun e =>
    sizes (was.2.1.symm.trans (e ▸ is.2.1))
  have same := stranger done (no _ done.records.1) (no _ done.records.2.1) traded
  simp only [owedBy, MarketOf, PortfolioOf, marketAt, portfolioAt, same] at falls
  exact Nat.lt_irrefl _ falls

/-- **2a for a takeover**: whoever is not the taker and has nothing in this market is left as before. The one who is
    taken over has a position in it, and the call passes that market. -/
theorem untouched {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex p : Pubkey}
    (is : PortfolioOf h.before h.pid dex p) (taker : p ≠ h.taker) (out : h.market ∉ marketKeys h.before p) :
    Untouch.Left h.before h.after p := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have loser : p ≠ h.loser := fun e => by
    obtain ⟨gains, other, o, b, f⟩ := filled done
    refine out (e ▸ ?_)
    have some : legsIn h.before h.loser h.market ≠ [] := fun none_ => by
      have zero : h.x.long + h.x.short = 0 := by
        unfold Hit.x TradeDone.read
        rw [none_]
        rfl
      have all := facts done sane f
      have held := all.held
      have pos := UInt64.lt_iff_toNat_lt.mp f.steps.held.2
      have z : (0 : UInt64).toNat = 0 := rfl
      have x : (h.input gains other).x = h.x := by simp only [Hit.input]
      rw [x, zero, z, TakeoverPiece.worth_zero] at held
      rw [held, z] at pos
      exact Nat.lt_irrefl 0 pos
    obtain ⟨l, inside⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨mine, at_⟩ := List.mem_filter.mp inside
    exact List.mem_map.mpr ⟨l, mine, of_decide_eq_true at_⟩
  have notM : p ≠ h.market := fun e => sizes (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
  exact Untouch.same_data (by rw [stranger done loser taker notM])

end Percolator.Core.Proofs.TakeoverDone
