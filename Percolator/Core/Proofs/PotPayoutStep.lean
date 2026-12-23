import Percolator.Core.Proofs.PayStep
import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.PotPayout

/-! # Ops 9 and 25: a payout from a pot of a market changes only what the market counts

So the history steps and every DEX stays sane. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.PotPayout
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.PotPayout Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never

theorem potPayout_step {pot : Pot} (d : Call pot) (ok : d.ok) : Step d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := onlyIf.1 pot d ok
  obtain ⟨pays, stays, is⟩ := onlyThisPotPays pot d ok
  have there : d.committed.acctOrEmpty d.mkt.key = d.after.acctOrEmpty d.mkt.key :=
    (d.after_survivor ok is.1).symm
  refine step_of_payment d.mkt.key (sameRecord_market isMkt ?_ ?_) (tokensArrive pot d ok).2.2
    fun k out => (nothingElseChanges pot d ok).1 k ?_
  · rw [there]
    exact is.2.2.1
  · unfold marketNow
    rw [there]
    change OnlyMarketCounters d.mkt.before d.mkt.after
    unfold OnlyMarketCounters
    rw [pays]
    cases pot <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, out.2.2, out.2.1⟩

private theorem potPayout_sane {pot : Pot} (d : Call pot) (ok : d.ok) (dex : Pubkey)
    (sane : Percolator.Core.Audit.Positions.Sane d.c d.pid dex) :
    Percolator.Core.Audit.Positions.Sane d.committed d.pid dex := by
  obtain ⟨-, -, after⟩ := onlyThisPotPays pot d ok
  have moved := (tokensArrive pot d ok).2.2
  refine sane_committed d ok (staysSane pot d dex ok sane) fun k is => ?_
  have sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 := by decide
  by_cases mkt : k = d.mkt.key
  · subst mkt
    exact fun z => after.1 ((congrArg ChainAcct.lamports (d.after_survivor ok after.1)).trans z)
  by_cases token : k = d.vault.key ∨ k = d.dest.key
  · have small := (transfer_tokens moved token).2
    exact (is.elim (fun h => sizes.1 (h.2.1.symm.trans small)) fun h => sizes.2 (h.2.1.symm.trans small)).elim
  have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    (nothingElseChanges pot d ok).1 k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at token ⊢
      exact ⟨mkt, token.2, token.1⟩)
  rw [same]
  refine sane.2.2.2 k ?_
  unfold MarketOf PortfolioOf marketAt portfolioAt at is ⊢
  rwa [same] at is

theorem saneOpStep_withdrawInsurance : SaneOpStep IxOp.withdrawInsurance :=
  saneOpStep_of_handler (run := Impl.PotPayout.insuranceEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ run ran _ _ _ sane => by
      let d : Call .insurance := { run with enough := Nat.le_of_eq (exactCount .insurance run ran).symm }
      exact ⟨potPayout_step d ran, fun dex => potPayout_sane d ran dex (sane dex)⟩

theorem saneOpStep_withdrawBuffer : SaneOpStep IxOp.withdrawBuffer :=
  saneOpStep_of_handler (run := Impl.PotPayout.bufferEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ run ran _ _ _ sane => by
      let d : Call .buffer := { run with enough := Nat.le_of_eq (exactCount .buffer run ran).symm }
      exact ⟨potPayout_step d ran, fun dex => potPayout_sane d ran dex (sane dex)⟩

end Percolator.Core.Proofs.PotPayout
