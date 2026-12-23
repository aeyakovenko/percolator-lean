import LeanSVM.Verify.Hygiene
import Percolator.Insurance.Audit.InsuranceWithdraw

/-! What the old files said of a single `Withdraw`, said of the new instruction and derived from `Withdraw.Promises`
    alone. Old sources: `AbstractInsuranceSpecs` (timer gate, pending consumed, exact payout, market binding),
    `PromiseInsuranceTxSpecs` (the same on whole transactions: an `Attempt` is a whole transaction),
    `PromiseCompBackwardSafety` (the named minimum), and the settlement of `PromiseInsBufWithdrawCpi`. -/
set_option autoImplicit false

namespace DeriveWithdraw

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

variable {kind : PoolKind} (promises : Withdraw.Promises) (d : Audit.Withdraw kind) (ok : d.ok)
include promises ok

theorem allowed : d.Allowed := (promises.1.2 d).1 ok

/-- The waiting times are over, and in a pool with a waiting time only requested shares are paid. -/
theorem timer_gate :
    (d.pool.before.cooldownSlots ≠ 0 →
      d.receipt.before.lastDepositSlot.toNat + d.pool.before.cooldownSlots.toNat ≤ d.c.slot.toNat) ∧
    (d.waits → d.shares ≤ d.requested ∧ d.receipt.before.withdrawUnlockSlot ≤ d.c.slot) := by
  obtain ⟨_, _, due, _⟩ := allowed promises d ok
  exact ⟨due.2.2.2.1, due.2.2.2.2⟩

/-- The owner signed, the market is the one of the pool, and at least the named amount, which is not 0, is asked
    from Core. -/
theorem owner_market_minimum :
    d.owner.signed ∧ d.MarketLives ∧ d.pool.before.market = d.mkt.key ∧ 0 < d.least ∧ d.least ≤ d.payout := by
  obtain ⟨formed, lives, _, positive, enough⟩ := allowed promises d ok
  exact ⟨formed.2.2.2.1, lives, formed.2.2.2.2.2.2.2.2.1, positive, enough⟩

/-- The payout is the part of the cash, never more than the locked part of the limit. -/
theorem exact_payout :
    d.payout ≤ d.shares * d.cash / d.total ∧
    (¬ d.waits → d.payout = d.shares * d.cash / d.total) ∧
    (d.waits → d.payout ≤ d.shares * d.receipt.before.exitCapPayout.toNat / d.requested) ∧
    ∃ made, d.calls = [made] ∧ made.Is d.core.key d.asked d.request := by
  refine ⟨?_, fun free => ?_, fun waits => ?_, promises.2.1 d ok⟩
  · unfold Withdraw.payout
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  · unfold Withdraw.payout
    exact if_neg free
  · unfold Withdraw.payout
    simp only [if_pos waits]
    exact Nat.min_le_right _ _

/-- The shares are gone from the pool and the receipt, and from an open request. -/
theorem consumed :
    d.pool.after.totalShares.toNat + d.shares = d.total ∧
    d.receipt.after.shares.toNat + d.shares = d.receipt.before.shares.toNat ∧
    (d.waits → d.receipt.after.pendingWithdrawShares.toNat + d.shares = d.requested) := by
  have pool := promises.2.2.1 d ok
  have receipt := promises.2.2.2.1 d ok
  exact ⟨pool.2.1, receipt.1, fun waits => (receipt.2.2.2.2.2 waits).1⟩

/-- With the real Core: the tokens arrive, the market has that much less, a covered vault stays covered, and nobody who
    stays has less for each share. -/
theorem settled (deployed : d.CoreIsDeployed) :
    Transferred d.c d.committed d.pool.before.quoteMint d.vault.key d.dest.key d.vault.key (UInt64.ofNat d.payout) ∧
    cashIn kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) + d.payout = d.cash ∧
    (Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key →
      Percolator.Core.Audit.VaultCovers d.committed d.core.key d.dex.key d.vault.key) ∧
    d.cash * (d.total - d.shares) ≤ (d.cash - d.payout) * d.total := by
  have arrives := promises.2.2.2.2.2.2.2.1 d ok deployed
  exact ⟨arrives.1, arrives.2.1, arrives.2.2, (promises.2.2.2.2.1 d ok).2⟩

end DeriveWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveWithdraw."
