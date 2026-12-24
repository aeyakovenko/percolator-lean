import Percolator.Insurance.Proofs.WithdrawArrives
import Percolator.Insurance.Proofs.WithdrawPromises
import Percolator.Insurance.Proofs.WithdrawRealCore

/-!
`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim` (old `Audit/CrossProgramCustody`) and its `NV`: an Op 2
`Withdraw` through the real Core succeeds, the pool and the receipt have the shares fewer, the payout arrives and a
vault that covered what Core records still does.

Differences: the least payout must be above 0 (`Allowed`). "Core pays" is `CoreWouldPay` and `CoreAnswers`; the
arrival needs `CoreIsDeployed`.
-/
set_option autoImplicit false

namespace WmainOldCustodyWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
  Percolator.Insurance.Audit Percolator.Insurance.Proofs

theorem old_withdraw (d : Percolator.Insurance.Audit.Withdraw .insurance) (may : d.Allowed) (would : d.CoreWouldPay)
    (answers : d.CoreAnswers) (deployed : d.CoreIsDeployed)
    (covers : Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key) :
    d.ok ∧ Percolator.Core.Audit.VaultCovers d.committed d.core.key d.dex.key d.vault.key ∧
    d.pool.after.totalShares.toNat + d.shares = d.total ∧
    d.receipt.after.shares.toNat + d.shares = d.receipt.before.shares.toNat ∧
    (d.committed.acctOrEmpty d.dest.key).splAmount.toNat =
      (d.c.acctOrEmpty d.dest.key).splAmount.toNat + d.payout := by
  have ok := WithdrawRealCore.succeeds d may would answers
  have arrives := WithdrawArrives.payoutArrives d ok deployed
  have fits : (UInt64.ofNat d.payout).toNat = d.payout := by
    have part := WithdrawRealCore.payout_le d may
    have cash : d.cash < 2 ^ 64 := UInt64.toNat_lt _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt part cash)]
  refine ⟨ok, arrives.2.2.2 covers, (WithdrawPromises.poolHasFewer d ok).2.1,
    (WithdrawPromises.receiptHasFewer d ok).1, ?_⟩
  have paid := arrives.1.arrived
  rwa [fits] at paid

/-- `...NV`: the premises hold together. -/
theorem old_withdraw_premises : ∃ d : Percolator.Insurance.Audit.Withdraw .insurance,
    d.ok ∧ d.Allowed ∧ d.CoreWouldPay ∧ d.CoreAnswers ∧ d.CoreIsDeployed ∧
    Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key :=
  WithdrawRealCore.real .insurance

end WmainOldCustodyWithdraw
