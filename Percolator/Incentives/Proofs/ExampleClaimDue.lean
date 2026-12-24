import Percolator.Incentives.Proofs.Example
import Percolator.Incentives.Proofs.Liveness

/-! # A due claim: `ClaimNeverShort`, `UnclaimedScoresFit` and `IncWaitClaimLiveness`, applied to it -/
set_option autoImplicit false

namespace Percolator.Incentives.ExampleProof
open LeanSVM LeanSVM.Verify Percolator

/-- `ClaimNeverShort`, applied to the pool and the checkpoint of the due claim. -/
theorem neverShortAtTheClaim : ∃ (c : Chain) (pool chk : Pubkey),
    (poolAt c pool).totalMinted.toNat +
      (checkpointAt c chk).epochScore.toNat * (poolAt c pool).epochMintCap.toNat / (poolAt c pool).totalScore.toNat ≤
        (poolAt c pool).epochMintCap.toNat ∧
    0 < (poolAt c pool).totalScore.toNat ∧ 0 < (poolAt c pool).epochMintCap.toNat := by
  obtain ⟨dep, -, d, -, -, -, -, -, reached, ours, allowed, -⟩ := claimDue
  obtain ⟨-, -, -, -, -, -, -, pool, chk, pcfg, kcfg, target, -, -, -, -, last, unclaimed, score, -⟩ := allowed
  have short := claimNeverShort dep d.c d.pool.key d.chk.key reached (ours ▸ pool) (ours ▸ chk)
    (kcfg.trans pcfg.symm) target.symm last unclaimed
  exact ⟨d.c, d.pool.key, d.chk.key, short.1, (short.2 score).1, (short.2 score).2.1⟩

/-- `UnclaimedScoresFit`, applied to the same pool and the list of that one checkpoint. -/
theorem scoresFitAtTheClaim : ∃ (c : Chain) (pool chk : Pubkey), 0 < (checkpointAt c chk).epochScore.toNat ∧
    (checkpointAt c chk).epochScore.toNat ≤ (poolAt c pool).totalScore.toNat := by
  obtain ⟨dep, -, d, -, -, -, -, -, reached, ours, allowed, -⟩ := claimDue
  obtain ⟨-, -, -, -, -, -, -, pool, chk, pcfg, kcfg, target, -, -, -, -, last, unclaimed, score, -⟩ := allowed
  have fit := unclaimedScoresFit dep d.c d.pool.key [d.chk.key] reached (ours ▸ pool) (List.pairwise_singleton _ _)
    fun k member => by
      rw [List.mem_singleton.1 member]
      exact ⟨ours ▸ chk, kcfg.trans pcfg.symm, target.symm, last, unclaimed⟩
  exact ⟨d.c, d.pool.key, d.chk.key, score, fit.1⟩

/-- `IncWaitClaimLiveness`, applied to the due claim. -/
theorem waitingClaimSucceeds : ∃ d : Claim, d.ok ∧ 0 < d.payout := by
  obtain ⟨dep, -, d, -, -, -, -, -, reached, ours, allowed, -, ready, -, -, pays, mintPlain, destPlain⟩ := claimDue
  obtain ⟨distinct, count, len, signed, poolW, chkW, cfg, pool, chk, pcfg, kcfg, target, owner, canonical, -, opened,
    last, unclaimed, score, -, -, -, -, token, mintW, destW, mintKey⟩ := allowed
  exact ⟨d, inc_wait_claim_liveness dep d reached ours distinct count len signed poolW chkW mintW destW token mintKey
    canonical cfg pool chk pcfg kcfg target owner last unclaimed score opened mintPlain destPlain ready, pays⟩

end Percolator.Incentives.ExampleProof
