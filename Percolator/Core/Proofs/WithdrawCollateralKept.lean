import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.PaySane
import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.WithdrawExample

/-! # Op 7: what a withdrawal does to the records -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit.Withdraw Percolator.Core.Proofs.Never

theorem withdraw_kept (d : Call) (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  have p := did ok
  obtain ⟨pays, stays, -⟩ := yourFreeMoneyPays d ok
  obtain ⟨live, owned, size, marker⟩ := p.isPortfolio
  have moved := tokensArrive d ok funded
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio ⟨live, owned, size, marker⟩
      ⟨?_, ?_, stays.2.2.trans size, capital_marker (p.pflAfter ok) marker⟩ p.linked.dexIs ?_
    · change d.pfl.new.lamports ≠ 0
      rw [stays.2.1]
      exact live
    · change d.pfl.new.owner = d.pid
      rw [stays.2.1]
      exact owned
    · change d.pfl.after.dex = d.dex.key
      rw [pays]
      exact p.linked.dexIs
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inl rfl) fun _ => .inl p.linked.vaultIs.symm
  by_cases dest : k = d.dest.key
  · subst dest
    exact paid_token moved (.inr rfl) fun same => absurd same vault
  exact .same (d.after_of_onlyChanges ok p.only (by simp [pfl, vault, dest]))

theorem withdraw_step (d : Call) (ok : d.ok) : Step d.pid d.c d.committed := by
  have p := did ok
  obtain ⟨pays, stays, -⟩ := yourFreeMoneyPays d ok
  have there : d.committed.acctOrEmpty d.pfl.key = d.after.acctOrEmpty d.pfl.key := by
    refine (d.after_survivor ok ?_).symm
    change d.pfl.new.lamports ≠ 0
    rw [stays.2.1]
    exact stays.1
  refine step_of_payment d.pfl.key (sameRecord_portfolio p.isPortfolio ?_ ?_) p.paid fun k out => p.only k ?_
  · rw [there]
    exact stays.2.2.trans p.isPortfolio.2.2.1
  · unfold Audit.Never.portfolioNow
    rw [there]
    change d.pfl.after.dex = d.pfl.before.dex
    rw [pays]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, out.2.2, out.2.1⟩

private theorem withdraw_sane (d : Call) (ok : d.ok) (dex : Pubkey)
    (sane : Percolator.Core.Audit.Positions.Sane d.c d.pid dex) :
    Percolator.Core.Audit.Positions.Sane d.committed d.pid dex := by
  have p := did ok
  obtain ⟨-, stays, -⟩ := yourFreeMoneyPays d ok
  refine sane_committed d ok (keepsSane d ok dex sane) fun k is => ?_
  have sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 := by decide
  by_cases pfl : k = d.pfl.key
  · subst pfl
    have funded : (d.after.acctOrEmpty d.pfl.key).lamports ≠ 0 := by
      change d.pfl.new.lamports ≠ 0
      rw [stays.2.1]
      exact stays.1
    rw [← d.after_survivor ok funded]
    exact funded
  by_cases token : k = d.dest.key ∨ k = d.vault.key
  · have small : (d.committed.acctOrEmpty k).data.size = 165 := by
      rcases token with rfl | rfl
      · exact p.paid.destinationBytes.2.1.trans p.paid.destination.2.1
      · exact p.paid.sourceBytes.2.1.trans p.paid.source.2.1
    exact (is.elim (fun h => sizes.1 (h.2.1.symm.trans small)) fun h => sizes.2 (h.2.1.symm.trans small)).elim
  have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := p.only k (by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using ⟨pfl, not_or.mp token⟩)
  rw [same]
  refine sane.2.2.2 k ?_
  unfold Percolator.Core.Audit.MarketOf Percolator.Core.Audit.PortfolioOf Percolator.Core.Audit.marketAt
    Percolator.Core.Audit.portfolioAt at is ⊢
  rwa [same] at is

theorem saneOpStep_withdrawCollateral : SaneOpStep IxOp.withdrawCollateral :=
  saneOpStep_of_handler (run := Impl.Withdraw.withdrawEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ run ran _ _ _ sane => by
    let d : Call := { run with enough := atLeast run ran }
    exact ⟨withdraw_step d ran, fun dex => withdraw_sane d ran dex (sane dex)⟩

end Percolator.Core.Proofs.Withdraw
