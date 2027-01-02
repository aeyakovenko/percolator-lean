import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.SaneLimits
import Percolator.Oracles.Proofs.EwmaDriftCore
import Percolator.Oracles.Proofs.EwmaDriftInduction

/-!
# Percolator.Oracles.Proofs.EwmaDriftBounds

In every state that Core reached, no market's price is dated in the future, nor is its premium (`Bounds`).
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftBounds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.Oracles.Proofs.EwmaDriftSteps
open Percolator.Oracles.Proofs.EwmaDriftInduction (Bounds)

/-- No market's price is dated after now. -/
def Dated (pid : Pubkey) (c : Chain) : Prop := ∀ dex k, MarketOf c pid dex k →
  (marketAt c k).lastOracleSlot.toNat ≤ c.slot.toNat

private theorem quiet_dated {pid : Pubkey} {a b : Chain} (quiet : Quiet pid a b) (slot : a.slot.toNat ≤ b.slot.toNat)
    (dated : Dated pid a) : Dated pid b := by
  intro dex k is
  have owner := quiet.records dex k (.inl is)
  have owned : (a.acctOrEmpty k).owner = pid := owner.symm.trans is.1
  have data := quiet.data k owned is.1
  have same : marketAt b k = marketAt a k := by
    unfold marketAt
    rw [data]
  have was : MarketOf a pid dex k := by
    refine ⟨owned, ?_, ?_, ?_⟩
    · rw [← data]
      exact is.2.1
    · rw [← data]
      exact is.2.2.1
    · rw [← same]
      exact is.2.2.2
  rw [same]
  exact Nat.le_trans (dated dex k was) slot

private theorem along {dep : Deployment} {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) c es c') (reached : Reached Percolator.Core.program dep c)
    (dated : Dated dep.progId c) : Dated dep.progId c' := by
  induction path with
  | nil => exact dated
  | @entry a b _ e _ one _ ih =>
    have after : Reached Percolator.Core.program dep b := by
      obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
    refine ih after ?_
    have ours := reached.2.1
    cases e with
    | other p =>
      have slot : b.slot = a.slot := by
        cases one with
        | other _ _ sameClock => rw [sameClock]
      exact quiet_dated (quiet_other ours one) (Nat.le_of_eq (congrArg UInt64.toNat slot).symm) dated
    | ours metas sg data calls =>
      have slot : b.slot = a.slot := by
        cases one with
        | ours => rfl
      intro dex k is
      have sane := reached_sane opsStep reached
      have step := (opsStep dep a b metas sg data calls reached sane.1 sane.2 one).1
      rcases step.markets dex k is with ⟨was, rules⟩ | ⟨-, -, -, priced⟩
      · have rules := rules
        unfold OnlyMarketCounters at rules
        have number : (marketAt b k).marketId = (marketAt a k).marketId := by rw [rules]
        rcases EwmaDriftCore.coreKept dep dex k a b metas sg data calls reached one was is number with
          ⟨now, -⟩ | ⟨-, same, -⟩
        · rw [now, slot]
          exact Nat.le_refl _
        · rw [same, slot]
          exact dated dex k was
      · rw [priced]
        exact Nat.le_refl _
  | reap _ ih =>
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
      (quiet_dated (quiet_reap ne) (Nat.le_refl _) dated)
  | time slot accts _ ih =>
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩
      (quiet_dated (quiet_time accts) slot dated)

theorem bounds (core : Deployment) (dex mkt : Pubkey) : Bounds core dex mkt := by
  intro c reached market
  have sane := (reached_sane opsStep reached).2 dex
  refine ⟨sane.2.2.2 _ (.inr (.inl market)), ?_, sane.premiumPast mkt market⟩
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program core c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  exact along path start (fun _ k is => absurd is.1 (fresh.unowned k)) dex mkt market

end Percolator.Oracles.Proofs.EwmaDriftBounds
