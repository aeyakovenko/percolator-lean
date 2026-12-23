import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.PotPayout

/-! # Ops 9 and 25: a payout from a pot of a market changes only what the market counts -/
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

theorem opStep_withdrawInsurance : OpStep IxOp.withdrawInsurance :=
  opStep_of_handler (run := Impl.PotPayout.insuranceEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ d ok _ _ _ =>
    potPayout_step (pot := .insurance) { d with enough := Nat.le_of_eq (exactCount .insurance d ok).symm } ok

theorem opStep_withdrawBuffer : OpStep IxOp.withdrawBuffer :=
  opStep_of_handler (run := Impl.PotPayout.bufferEntry)
    (Percolator.Core.routes (by simp [Percolator.Core.rows])) fun _ d ok _ _ _ =>
    potPayout_step (pot := .buffer) { d with enough := Nat.le_of_eq (exactCount .buffer d ok).symm } ok

end Percolator.Core.Proofs.PotPayout
