import Percolator.Core.Proofs.HistoryMoneyOps
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PortfolioAgain

/-! # `OpMoney` for the refresh, the liquidation and the dead position -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.HistoryMoneyPortfolio

open LeanSVM LeanSVM.Verify Percolator Percolator.Core LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never Percolator.Core.Impl
open Percolator.Core.Audit.Headline (OnlyItSigns)
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked Percolator.Core.Proofs.HistoryMoneyOps

private theorem sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 ∧
    Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧ Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
/-- A successful portfolio call in a sane DEX. -/
theorem portfolio_money {dep : Deployment} {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (ok : r.ok) (pid : r.pid = dep.progId) (numbered : Numbered r.c r.pid)
    (sane : ∀ dex, Positions.Sane r.c r.pid dex) (step : Step r.pid r.c r.committed) :
    MoneyStep dep r.c r.committed := by
  have h : r.Happened := ⟨ok, sane _⟩
  have isP := PortfolioThen.is_portfolio which h
  obtain ⟨only, mine, markets⟩ := PortfolioRan.onlyTheseAccounts r which ok
  obtain ⟨-, -, perm, ascending, -⟩ := PortfolioRan.wholePortfolio r which h
  have market : ∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k := by
    intro k member
    obtain ⟨l, m, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp member)
    exact ((h.2.2.1 _ isP).2.2.2 l m).1
  have records : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key),
      Record r.pid r.c r.after k := by
    intro k member
    rcases List.mem_cons.mp member with rfl | listed
    · have now := (portfolio_iff which h _).mpr isP
      have funded := h.2.2.2.2 _ (.inr isP)
      refine record_of isP.2.1 now.2.1 ?_ sizes.2.1 sizes.2.2.2.1
      change r.portfolio.new.lamports ≠ 0
      rw [mine.2.1]
      exact funded
    · have was := market k listed
      have now := (market_iff which h k).mpr was
      have funded := h.2.2.2.2 _ (.inl was)
      refine record_of was.2.1 now.2.1 ?_ sizes.1 sizes.2.2.1
      obtain ⟨a, is, rfl⟩ := List.mem_map.mp listed
      have shown : a.new = r.after.acctOrEmpty a.key := by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from is)
        rfl
      have old : a.old = r.c.acctOrEmpty a.key := by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from is)
        rfl
      rw [← shown, (markets a is).2.1]
      change a.old.lamports ≠ 0
      rw [old]
      exact funded
  have once : (r.portfolio.key :: r.markets.map (·.key)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun inside => ?_, ?_⟩
    · exact absurd (isP.2.1.symm.trans (market _ inside).2.1) sizes.2.2.2.2
    · refine List.pairwise_map.mpr ((List.pairwise_map.mp ascending).imp fun {a b} less same => ?_)
      rw [same] at less
      exact Nat.lt_irrefl _ less
  refine records_step r ok step numbered pid only records fun x vault _ out => ?_
  exact booked_out r ok once only out (PortfolioAgain.moneyIsThere r which h x vault out)

theorem refresh : OpMoney IxOp.refreshLeg := by
  refine opMoney_of_handler (routes (by simp [rows] : (IxOp.refreshLeg, PortfolioProgram.refresh.entry) ∈ rows)) ?_
  intro dep d ok pid _ numbered sane _ _ step
  have ran := Eq.subst (motive := fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    PortfolioProgram.refresh.entry_eq (d.ran ok)
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨count, -⟩ := PortfolioWalk.refresh.ran PortfolioProgram.refresh.wellFormed d.fits
    ⟨st, post, same, stack, now, run, done⟩
  obtain ⟨r, fine, c, pid', committed⟩ := lift d ok count fun _ =>
    PortfolioRan.refresh_start.trans (by rw [PortfolioProgram.refresh.entry_eq])
  rw [← c, ← pid', ← committed] at step
  rw [← c, ← committed]
  rw [← c, ← pid'] at numbered sane
  exact portfolio_money r (.inl rfl) fine (pid'.trans pid) numbered sane step

theorem liquidate : OpMoney IxOp.liquidate := by
  refine opMoney_of_handler
    (routes (by simp [rows] : (IxOp.liquidate, PortfolioProgram.closeBroken.entry) ∈ rows)) ?_
  intro dep d ok pid _ numbered sane _ _ step
  have ran := Eq.subst (motive := fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    PortfolioProgram.closeBroken.entry_eq (d.ran ok)
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨count, -⟩ := PortfolioWalk.closeBroken.ran PortfolioProgram.closeBroken.wellFormed d.fits
    ⟨st, post, same, stack, now, run, done⟩
  obtain ⟨r, fine, c, pid', committed⟩ := lift d ok count fun _ =>
    PortfolioRan.close_start.trans (by rw [PortfolioProgram.closeBroken.entry_eq])
  rw [← c, ← pid', ← committed] at step
  rw [← c, ← committed]
  rw [← c, ← pid'] at numbered sane
  have mode : byteArrayRead r.ix 1 = 0 := by rw [PortfolioRan.close_data fine]; rfl
  exact portfolio_money r (.inr ⟨rfl, mode⟩) fine (pid'.trans pid) numbered sane step

theorem clearDeadLeg : OpMoney IxOp.clearDeadLeg := by
  refine opMoney_of_handler (routes (by simp [rows] : (IxOp.clearDeadLeg, ClearPosition.clearEntry) ∈ rows)) ?_
  intro dep d ok pid _ numbered sane _ _ step
  have ran := d.ran ok
  have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
  obtain ⟨mkt, pfl, shape, -, ⟨dex, isPfl⟩, -⟩ :=
    (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
  rw [shape] at ran allowed
  have bounds : AgaveTxBounds d.c [mkt, pfl] d.sg d.ix := shape ▸ d.fits
  let r : Audit.ClearPosition.Clear :=
    ⟨d.c, d.pid, dex, d.sg, d.ix, mkt, pfl, bounds, d.opcode.2, allowed, sane dex, isPfl⟩
  have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := clear_same r ran
  obtain ⟨⟨l, only, -⟩, money, market, portfolio, lamports, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r
  have out : ∀ k ∉ [mkt.key, pfl.key], d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k not => by
    rw [same]
    unfold Chain.acctOrEmpty
    rw [rest k not]
  have funded : ∀ k ∈ [mkt.key, pfl.key], (d.committed.acctOrEmpty k).lamports ≠ 0 := by
    intro k member
    rw [same, lamports k member]
    rcases List.mem_cons.mp member with rfl | member
    · exact (sane dex).2.2.2 _ (.inl only.2.1)
    obtain rfl := List.mem_singleton.mp member
    exact (sane dex).2.2.2 _ (.inr isPfl)
  have after : ∀ k, d.after.acctOrEmpty k = d.committed.acctOrEmpty k := fun k => by
    rw [d.after_eq ok]
    refine (removed d.c d.committed k).resolve_right fun gone => gone.2.2.2 ?_
    by_cases member : k ∈ [mkt.key, pfl.key]
    · exact absurd gone.2.2.1 (funded k member)
    rw [out k member]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have records : ∀ k ∈ [mkt.key, pfl.key], Record d.pid d.c d.after k := by
    intro k member
    have live : (d.after.acctOrEmpty k).lamports ≠ 0 := by
      rw [after]
      exact funded k member
    rcases List.mem_cons.mp member with rfl | member
    · have now : MarketOf d.after d.pid dex mkt.key := by
        unfold MarketOf marketAt
        rw [after, same]
        exact market
      exact record_of only.2.1.2.1 now.2.1 live sizes.1 sizes.2.2.1
    · obtain rfl := List.mem_singleton.mp member
      have now : PortfolioOf d.after d.pid dex pfl.key := by
        unfold PortfolioOf portfolioAt
        rw [after, same]
        exact portfolio
      exact record_of isPfl.2.1 now.2.1 live sizes.2.1 sizes.2.2.2.1
  have changes : d.OnlyChanges [mkt.key, pfl.key] := out
  have once : [mkt.key, pfl.key].Nodup := by
    have apart : mkt.key ≠ pfl.key := fun eq => by
      have long := only.2.1.2.1
      rw [eq] at long
      exact absurd (isPfl.2.1.symm.trans long) sizes.2.2.2.2
    simp [apart]
  refine records_step d ok step numbered pid changes records fun x vault _ not => ?_
  refine booked_out d ok once changes not ?_
  have here : ∀ k, d.after.acctOrEmpty k = r.after.acctOrEmpty k := fun k => by rw [after, same]
  have booked := money x vault not
  refine ⟨?_, fun k no => ?_⟩
  · have one : ∀ k, owedBy d.after d.pid x k = owedBy r.after d.pid x k := fun k => owedBy_same (here k)
    have held : tokens d.after vault = tokens r.after vault := by
      unfold tokens
      rw [here]
    unfold owedByAll
    rw [show [mkt.key, pfl.key].map (owedBy d.after d.pid x) = [mkt.key, pfl.key].map (owedBy r.after d.pid x) from
      List.map_congr_left fun k _ => one k, held]
    exact booked.1
  · rw [owedBy_same (here k)]
    exact booked.2 k no

end Percolator.Core.Proofs.HistoryMoneyPortfolio
