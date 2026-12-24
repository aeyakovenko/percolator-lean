import Percolator.Insurance.Audit.InsuranceWithdraw

/-
The old promises that an LP's withdrawal through the real Core succeeds and settles
(`Percolator/Verify/PromiseInsBufWithdrawCpi.lean`), from `Withdraw.Promises` alone.

What the old premises `CoreLedger`, `Registered` and `core ∈ linked` said is now `CoreWouldPay`, `CoreAnswers` and
`CoreIsDeployed`; `WithdrawEnabled` is `Allowed`. The dex record has no totals any more, so their fall by the payout
is not a claim (approved); `LedgerFunds` is `VaultCovers`; the tie to the pinned ELF is the leaf's.

withdraw_cpi_settled: settles
instant_withdraw_cpi_settled: settles
withdraw_cpi_validates: settles
withdraw_cpi_writeback: helper: used only by withdraw_cpi_validates
withdraw_cpi_checked: weaker: the statement about the pinned ELF is left to the certification of the new program
withdraw_checked_settled: settles (the pinned ELF as for withdraw_cpi_checked)
-/
set_option autoImplicit false

namespace Percolator.Insurance.Derive.RealWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem settles (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (may : d.Allowed)
    (would : d.CoreWouldPay) (answers : d.CoreAnswers) (deployed : d.CoreIsDeployed) :
    d.ok ∧
    d.pool.after.totalShares.toNat + d.shares = d.total ∧
    d.receipt.after.shares.toNat + d.shares = d.receipt.before.shares.toNat ∧
    cashIn kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) + d.payout = d.cash ∧
    OnlyCashChanges kind d.mkt.before (Percolator.Core.Audit.marketAt d.committed d.mkt.key) ∧
    Transferred d.c d.committed d.pool.before.quoteMint d.vault.key d.dest.key d.vault.key (UInt64.ofNat d.payout) ∧
    (Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key →
      Percolator.Core.Audit.VaultCovers d.committed d.core.key d.dex.key d.vault.key) ∧
    ∀ k, (d.c.acctOrEmpty k).owner ≠ d.pid → (d.c.acctOrEmpty k).owner ≠ d.core.key →
      (d.c.acctOrEmpty k).owner ≠ splTokenProgId → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨_, succeeds, _, pool, receipt, _, nothing, _, arrives, _, _⟩ := new
  have ok := succeeds d may would answers
  obtain ⟨moved, cash, only, covers⟩ := arrives d ok deployed
  refine ⟨ok, (pool d ok).2.1, (receipt d ok).1, cash, only, moved, covers, fun k notOurs notCore notToken => ?_⟩
  obtain ⟨⟨_, _, _, _, ourReceipt, _, _, ourPool, _⟩, _⟩ := may
  obtain ⟨_, market, _, _, _, _, _, _, _, ready, _⟩ := would
  refine (nothing d ok).1 k fun listed => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact notOurs ourPool.2.1
  · exact notOurs ourReceipt.2.1
  · exact notCore market.2.1
  · exact notToken ready.1.dstOwner
  · exact notToken ready.1.srcOwner

end Percolator.Insurance.Derive.RealWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.RealWithdraw."
