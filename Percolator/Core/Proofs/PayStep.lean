import Percolator.Core.Proofs.ClaimReward
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PaymentStep
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.SaneAfter

/-! # Ops 6, 8, 24 and 21: a payment changes only its record, and keeps the DEX sane -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

private theorem payIn_step {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) :
    Step d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  have there : d.committed.acctOrEmpty d.goal.key = d.goal.new :=
    (d.after_survivor ok (show (d.after.acctOrEmpty d.goal.key).lamports ≠ 0 by cases kind <;> exact after.1.1)).symm
  refine step_of_payment d.goal.key ?_ (Audit.PayIn.tokensArrive kind d ok).2.2.2
    (Audit.PayIn.nothingElseChanges kind d ok).1
  cases kind with
  | portfolio =>
    refine sameRecord_portfolio takes.1 (there ▸ after.1.2.2.1) ?_
    unfold portfolioNow
    rw [there]
    change (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex
    rw [show Rec.Portfolio.readBytes d.goal.new.data = _ from got]
  | insurance =>
    refine sameRecord_market takes.1 (there ▸ after.1.2.2.1) ?_
    unfold marketNow
    rw [there]
    change OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data) _
    rw [show Rec.Market.readBytes d.goal.new.data = _ from got]
    rfl
  | buffer =>
    refine sameRecord_market takes.1 (there ▸ after.1.2.2.1) ?_
    unfold marketNow
    rw [there]
    change OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data) _
    rw [show Rec.Market.readBytes d.goal.new.data = _ from got]
    rfl

private theorem payIn_sane {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) (dex : Pubkey)
    (sane : Positions.Sane d.c d.pid dex) : Positions.Sane d.committed d.pid dex := by
  obtain ⟨-, -, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  exact sane_payment (record := d.goal.key) d ok (Audit.PayIn.nothingElseChanges kind d ok).1 (by simp)
    (show d.goal.new.lamports ≠ 0 by cases kind <;> exact after.1.1)
    (Audit.PayIn.tokensArrive kind d ok).2.2.2 (Audit.PayIn.staysSane kind d dex ok sane)

theorem saneOpStep_depositCollateral : SaneOpStep IxOp.depositCollateral :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.depositCollateral, Impl.Deposit.collateralEntry) ∈ rows))
    fun _ run ran _ _ _ sane =>
      let d : Audit.PayIn.Call .portfolio :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .portfolio run ran).symm }
      ⟨payIn_step d ran, fun dex => payIn_sane d ran dex (sane dex)⟩

theorem saneOpStep_depositInsurance : SaneOpStep IxOp.depositInsurance :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.depositInsurance, Impl.Deposit.insuranceEntry) ∈ rows))
    fun _ run ran _ _ _ sane =>
      let d : Audit.PayIn.Call .insurance :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .insurance run ran).symm }
      ⟨payIn_step d ran, fun dex => payIn_sane d ran dex (sane dex)⟩

theorem saneOpStep_depositBuffer : SaneOpStep IxOp.depositBuffer :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.depositBuffer, Impl.Deposit.bufferEntry) ∈ rows))
    fun _ run ran _ _ _ sane =>
      let d : Audit.PayIn.Call .buffer :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .buffer run ran).symm }
      ⟨payIn_step d ran, fun dex => payIn_sane d ran dex (sane dex)⟩

private theorem claimReward_step (d : Audit.ClaimReward.Call) (ok : d.ok) : Step d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := Audit.ClaimReward.onlyIf.1 d ok
  obtain ⟨pays, -, is⟩ := Audit.ClaimReward.onlyTheRewardPays d ok
  have there : d.committed.acctOrEmpty d.mkt.key = d.mkt.new := (d.after_survivor ok is.1).symm
  refine step_of_payment d.mkt.key (sameRecord_market isMkt (there ▸ is.2.2.1) ?_)
    (Audit.ClaimReward.tokensArrive d ok).2.2 fun k out => (Audit.ClaimReward.nothingElseChanges d ok).1 k ?_
  · unfold marketNow
    rw [there]
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [pays]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, out.2.2, out.2.1⟩

theorem saneOpStep_claimReward : SaneOpStep IxOp.claimReward :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.claimReward, Impl.ClaimReward.claimEntry) ∈ rows))
    fun _ run ran _ _ _ sane =>
      let d : Audit.ClaimReward.Call :=
        { run with enough := Nat.le_of_eq (Audit.ClaimReward.onlyIf.2 run ran).symm }
      ⟨claimReward_step d ran, fun dex => sane_payment (record := d.mkt.key) d ran
        (Audit.ClaimReward.nothingElseChanges d ran).1 (by simp)
        (Audit.ClaimReward.onlyTheRewardPays d ran).2.2.1 (Audit.ClaimReward.tokensArrive d ran).2.2
        (Audit.ClaimReward.staysSane d dex ran (sane dex))⟩

end Percolator.Core.Proofs.Never
