import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.Short

/-!
# Percolator.Incentives.Proofs.Liveness

A claim that is due succeeds: `ClaimNeverShort` gives what `Claim.Allowed` asks of the pool, and `Claim.Works` the rest.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

theorem inc_wait_claim_liveness : IncWaitClaimLiveness := by
  intro dep d reached ours asked mintPlain destPlain ready
  have asks := asked
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, pool, chk, pcfg, kcfg, target, -, last, unclaimed, score, opened⟩ := asked
  have short := claimNeverShort dep d.c d.pool.key d.chk.key reached (ours ▸ pool) (ours ▸ chk)
    (kcfg.trans pcfg.symm) target.symm last unclaimed
  obtain ⟨within, has⟩ := short
  obtain ⟨total, cap, terminal⟩ := has score
  have terminal' : d.pool.before.epochMintCap ≤ d.cfg.before.terminalEpochMint := by
    change d.pool.before.epochMintCap ≤ (configAt d.c d.pool.before.cfg).terminalEpochMint at terminal
    rw [pcfg] at terminal
    exact terminal
  exact claim_works_holds d mintPlain destPlain
    ⟨asks, Nat.lt_of_le_of_lt opened (UInt64.toNat_lt _), total, cap, terminal', within⟩ ready

#print axioms inc_wait_claim_liveness

end Percolator.Incentives

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.inc_wait_claim_liveness"
