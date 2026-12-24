import Percolator.Reward.Proofs.HistoryVault

/-! `ReachableClaimQuoteForwardLiveness` did not ask that the vault holds the payment; `History.ClaimNeverStuck` asks
it as part of `TokensReady`. It holds by itself, from the history sentences `SharesCovered` and `VaultCoversDebts`.

- ReachableClaimQuoteForwardLiveness: vault_holds_the_payment (with `History.ClaimNeverStuck`)

weaker: `ClaimNeverStuck` assumes more than the old sentence: the premises of `Backed` (the reward's Core runs
Percolator Core, called programs keep the token rule), `ProgramAddresses`, `OwnAuthority`, and the rest of
`TokensReady` (no frozen account). -/
set_option autoImplicit false

namespace WmainOldClaim
open LeanSVM LeanSVM.Verify Percolator Percolator.Reward Percolator.Reward.Records
open Percolator.Reward.Audit Percolator.Reward.Audit.History

theorem vault_holds_the_payment (dep : Deployment) (d : ClaimQuote.Call) (backed : Backed dep d.config.key d.c)
    (addresses : ProgramAddresses dep) (reward : IsReward d.c dep.progId d.config.key)
    (alone : OwnAuthority d.c dep.progId d.config.key)
    (epoch : IsEpochOf d.c dep.progId d.config.key d.epoch.key) (settled : d.epoch.before.settled = 1)
    (receipt : IsReceiptOf d.c dep.progId d.config.key d.epoch.key d.receipt.key)
    (vault : d.vault.key = d.config.before.quoteVault) : d.pay ≤ d.vault.old.splAmount.toNat := by
  have began : Began dep d.c := by
    obtain ⟨entry, system, token, c₀, history, blank, path⟩ := backed
    exact ⟨entry, system, token, c₀, history, blank, Percolator.Reward.Proofs.History.path_of_money path⟩
  have covered := Percolator.Reward.Proofs.History.sharesCovered dep d.c d.config.key began reward
    [d.receipt.key] (by simp) (fun r in_ => by
      rw [List.mem_singleton.mp in_]
      refine ⟨d.epoch.key, receipt, epoch, ?_⟩
      exact settled)
  have held := Percolator.Reward.Proofs.History.vaultCoversDebts dep d.c d.config.key backed addresses reward alone
  have own : share d.c d.receipt.key = d.share := by
    unfold share
    dsimp only
    rw [receipt.2.2]
    rfl
  have paid : d.pay ≤ d.share := by
    unfold ClaimQuote.Call.pay
    split <;> omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at covered
  unfold vaultHolds at held
  rw [show (rewardAt d.c d.config.key).quoteVault = d.vault.key from vault.symm] at held
  rw [own] at covered
  change _ ≤ (d.c.acctOrEmpty d.vault.key).splAmount.toNat
  change _ + _ + _ ≤ (d.c.acctOrEmpty d.vault.key).splAmount.toNat at held
  change _ ≤ (rewardAt d.c d.config.key).pendingClaims.toNat at covered
  omega

#print axioms vault_holds_the_payment
end WmainOldClaim
