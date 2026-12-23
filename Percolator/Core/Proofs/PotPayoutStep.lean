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
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := onlyIf.1 pot d ok
  obtain ⟨pays, data, after⟩ := onlyThisPotPays pot d ok
  have moved := (tokensArrive pot d ok).2.2
  refine sane_money sane fun k => ?_
  by_cases mkt : k = d.mkt.key
  · subst mkt
    have new : d.committed.acctOrEmpty d.mkt.key = d.mkt.new := (d.after_survivor ok after.1).symm
    have old : d.c.acctOrEmpty d.mkt.key = d.mkt.old := rfl
    have owner : d.mkt.new.owner = d.mkt.old.owner := by rw [data.2.1]
    have lamports : d.mkt.new.lamports = d.mkt.old.lamports := by rw [data.2.1]
    refine .inl ⟨by rw [new, old, owner], by rw [new, old, lamports], by rw [new, old, data.2.2],
      by rw [new, old]; exact after.2.2.2.trans isMkt.2.2.2.symm, fun _ => ?_, fun is => ?_⟩
    · unfold Audit.marketAt
      rw [new, old]
      change ∃ insurance buffer reward,
        d.mkt.after = { d.mkt.before with insurance, buffer, rewardAccrued := reward }
      rw [pays]
      cases pot <;> exact ⟨_, _, _, rfl⟩
    rw [old] at is
    exact absurd (is.symm.trans isMkt.2.2.1) (by decide)
  by_cases vault : k = d.vault.key
  · exact .inr (transfer_tokens moved (.inl vault))
  by_cases dest : k = d.dest.key
  · exact .inr (transfer_tokens moved (.inr dest))
  exact .inl (money_same ((nothingElseChanges pot d ok).1 k (by simp [mkt, vault, dest])))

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

theorem opStep_withdrawInsurance : OpStep IxOp.withdrawInsurance :=
  opStep_of_handler (run := Impl.PotPayout.insuranceEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ d ok _ _ _ =>
    potPayout_step (pot := .insurance) { d with enough := Nat.le_of_eq (exactCount .insurance d ok).symm } ok

theorem opStep_withdrawBuffer : OpStep IxOp.withdrawBuffer :=
  opStep_of_handler (run := Impl.PotPayout.bufferEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ d ok _ _ _ =>
    potPayout_step (pot := .buffer) { d with enough := Nat.le_of_eq (exactCount .buffer d ok).symm } ok

end Percolator.Core.Proofs.PotPayout
