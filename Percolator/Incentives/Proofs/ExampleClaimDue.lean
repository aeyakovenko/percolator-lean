import Percolator.Incentives.Proofs.Example

/-! # A due claim: the premises of `ClaimNeverShort`, `UnclaimedScoresFit` and `IncWaitClaimLiveness` hold together -/
set_option autoImplicit false

namespace Percolator.Incentives.ExampleProof
open LeanSVM LeanSVM.Verify Percolator

/-- A reached chain with a pool and a checkpoint that has points and has not claimed. -/
theorem unclaimed : ∃ (dep : Deployment) (c : Chain) (pool chk : Pubkey), Reached entry dep c ∧
    PoolIn c dep.progId pool ∧ IsRecord (c.acctOrEmpty chk) dep.progId ReceiptCheckpoint.size CHECKPOINT ∧
    [chk].Nodup ∧ (checkpointAt c chk).cfg = (poolAt c pool).cfg ∧
    (checkpointAt c chk).target = (poolAt c pool).target ∧ (checkpointAt c chk).lastEpoch = (poolAt c pool).epoch ∧
    (checkpointAt c chk).hasClaimed = 0 ∧ 0 < (checkpointAt c chk).epochScore.toNat := by
  obtain ⟨dep, -, d, -, -, -, -, -, reached, ours, allowed, -⟩ := claimDue
  obtain ⟨-, -, -, -, -, -, -, pool, chk, pcfg, kcfg, target, -, -, -, -, last, unclaimed_, score, -⟩ := allowed
  exact ⟨dep, d.c, d.pool.key, d.chk.key, reached, ours ▸ pool, ours ▸ chk, List.pairwise_singleton _ _,
    kcfg.trans pcfg.symm, target.symm, last, unclaimed_, score⟩

/-- A claim that meets all that `IncWaitClaimLiveness` assumes. -/
theorem waitingClaim : ∃ (dep : Deployment) (d : Claim), Reached entry dep d.c ∧ d.pid = dep.progId ∧ d.Allowed ∧
    d.mint.old.executable = false ∧ d.dest.old.executable = false ∧ d.TokensReady := by
  obtain ⟨dep, -, d, -, -, -, -, -, reached, ours, allowed, -, ready, -, -, -, mintPlain, destPlain⟩ := claimDue
  exact ⟨dep, d, reached, ours, allowed, mintPlain, destPlain, ready⟩

end Percolator.Incentives.ExampleProof
