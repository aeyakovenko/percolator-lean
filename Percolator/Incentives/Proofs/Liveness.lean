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
  intro dep d reached ours c p k distinct count len signed poolW chkW mintW destW token mintKey canonical cfg pool chk
    pcfg kcfg target owner last unclaimed score opened mintPlain destPlain ready
  have short := claimNeverShort dep d.c d.pool.key d.chk.key reached (ours ▸ pool) (ours ▸ chk)
    (kcfg.trans pcfg.symm) target.symm last unclaimed
  obtain ⟨within, has⟩ := short
  obtain ⟨total, cap, terminal⟩ := has score
  have terminal' : p.epochMintCap ≤ c.terminalEpochMint := by
    change p.epochMintCap ≤ (configAt d.c p.cfg).terminalEpochMint at terminal
    rw [pcfg] at terminal
    exact terminal
  exact claim_works_holds d mintPlain destPlain
    ⟨distinct, count, len, signed, poolW, chkW, cfg, pool, chk, pcfg, kcfg, target, owner, canonical,
      Nat.lt_of_le_of_lt opened (UInt64.toNat_lt _), opened, last, unclaimed, score, total, cap, terminal', within,
      token, mintW, destW, mintKey⟩ ready

#print axioms inc_wait_claim_liveness

end Percolator.Incentives

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.inc_wait_claim_liveness"
