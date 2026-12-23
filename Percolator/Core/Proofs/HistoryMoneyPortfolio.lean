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
  obtain ⟨r, fine, c, pid', -, committed⟩ := Never.refresh_call d ok
  rw [← c, ← pid', ← committed] at step
  rw [← c, ← committed]
  rw [← c, ← pid'] at numbered sane
  exact portfolio_money r (.inl rfl) fine (pid'.trans pid) numbered sane step

theorem liquidate : OpMoney IxOp.liquidate := by
  refine opMoney_of_handler
    (routes (by simp [rows] : (IxOp.liquidate, PortfolioProgram.closeBroken.entry) ∈ rows)) ?_
  intro dep d ok pid _ numbered sane _ _ step
  obtain ⟨r, isClose, fine, c, pid', -, committed⟩ := Never.closeBroken_call d ok
  rw [← c, ← pid', ← committed] at step
  rw [← c, ← committed]
  rw [← c, ← pid'] at numbered sane
  exact portfolio_money r (.inr isClose) fine (pid'.trans pid) numbered sane step

theorem clearDeadLeg : OpMoney IxOp.clearDeadLeg := by
  refine opMoney_of_handler (routes (by simp [rows] : (IxOp.clearDeadLeg, ClearPosition.clearEntry) ∈ rows)) ?_
  intro dep d ok pid _ numbered sane _ _ step
  let r : Audit.ClearPosition.Call :=
    { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
  have isPfl := Proofs.ClearPosition.is_portfolio r ok
  obtain ⟨⟨l, only, -⟩, money, market, portfolio, -, -, rest, after⟩ :=
    Proofs.ClearPosition.closesOnePosition r ⟨ok, sane _⟩
  have records : ∀ k ∈ [r.mkt.key, r.pfl.key], Record d.pid d.c d.after k := by
    intro k member
    rcases List.mem_cons.mp member with rfl | member
    · exact record_of only.2.1.2.1 market.2.1 (after.2.2.2 _ (.inl market)) sizes.1 sizes.2.2.1
    · obtain rfl := List.mem_singleton.mp member
      exact record_of isPfl.2.1 portfolio.2.1 (after.2.2.2 _ (.inr portfolio)) sizes.2.1 sizes.2.2.2.1
  have once : [r.mkt.key, r.pfl.key].Nodup := by
    have apart : r.mkt.key ≠ r.pfl.key := fun eq => by
      have long := only.2.1.2.1
      rw [eq] at long
      exact absurd (isPfl.2.1.symm.trans long) sizes.2.2.2.2
    simp [apart]
  exact records_step d ok step numbered pid rest records fun x vault _ not =>
    booked_out d ok once rest not (money x vault not)

end Percolator.Core.Proofs.HistoryMoneyPortfolio
