import LeanSVM.Verify.Hygiene
import Percolator.Insurance.Audit.InsuranceInitPool

/-! The two promises about `InitPool` in `Audit/Insurance.lean` (`InitPoolCreatesBoundPool`, `InitPoolRejectsBadSetup`),
    said of the new instruction and derived from `InitPoolCall.Promises` alone. The instruction data changed
    (`[op, cooldown, delay]`, the bump and the rent are no longer sent), so the old statements cannot be kept word for
    word. Not said again: "the address of the pool did not sign". -/
set_option autoImplicit false

namespace DeriveInitPool

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit

variable {kind : PoolKind}

theorem created (promises : InitPoolCall.Promises) (d : InitPoolCall kind) (onChain : d.OnChain) (ok : d.ok) :
    d.payer.signed ∧ d.sys.key = systemProgId ∧ d.cooldown.toNat ≤ 1_512_000 ∧ d.delay.toNat ≤ 1_512_000 ∧
    Unused d.pool ∧
    d.mkt.old.owner = d.core.key ∧ d.mkt.old.data.size = Percolator.Rec.Market.size.toNat ∧
    byteArrayReadU32 d.mkt.old.data 0 = Percolator.Rec.Market.marker ∧ d.mkt.before.dex = d.dex.key ∧
    d.authority = d.pool.key ∧
    d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = Percolator.Rec.Dex.size.toNat ∧
    byteArrayReadU32 d.dex.old.data 0 = Percolator.Rec.Dex.marker ∧ d.dex.before.quoteMint = d.mint.key ∧
    AtCanonical d.seeds d.pid d.pool.key ∧
    d.pool.committed.owner = d.pid ∧ d.pool.committed.data.size = 168 ∧
    rentExemptMinBalance d.c.rent 168 ≤ d.pool.committed.lamports.toNat ∧
    IsRecord d.pool.new d.pid Pool.size Pool.marker ∧
    d.pool.after.poolKind = (match kind with | .insurance => 0 | .buffer => 1) ∧
    d.pool.after.cooldownSlots = d.cooldown ∧ d.pool.after.totalShares = 0 ∧
    d.pool.after.percolatorProg = d.core.key ∧ d.pool.after.dex = d.dex.key ∧ d.pool.after.market = d.mkt.key ∧
    d.pool.after.quoteMint = d.mint.key ∧ d.pool.after.withdrawDelaySlots = d.delay ∧
    d.pool.after.marketId = d.mkt.before.marketId ∧
    d.OnlyChanges [d.payer.key, d.pool.key] := by
  obtain ⟨⟨_, iff_⟩, pool, pays, _⟩ := promises
  obtain ⟨_, _, _, mkt, dex, names, auth, mint, _, cooldown, delay, address, _, unused, canPay, system⟩ :=
    (iff_ kind d onChain).mp ok
  obtain ⟨_, record, bump, _, after⟩ := pool kind d ok
  obtain ⟨only, new, _⟩ := pays kind d ok
  refine ⟨canPay.1, system, cooldown, delay, unused, mkt.2.1, mkt.2.2.1, mkt.2.2.2, names, auth, dex.2.1, dex.2.2.1,
    dex.2.2.2, mint, address, new.2.1, new.2.2.1, ?_, record, ?_⟩
  · rw [new.2.2.2]
    unfold missing
    change _ ≤ _ + (rentExemptMinBalance d.c.rent 168 - _)
    omega
  · rw [after]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, only⟩
    cases kind
    all_goals rfl

theorem refused (promises : InitPoolCall.Promises) (d : InitPoolCall kind) (onChain : d.OnChain)
    (bad : ¬ d.payer.signed ∨ ¬ Unused d.pool ∨ 1_512_000 < d.cooldown.toNat) : ¬ d.ok ∧ d.committed = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨_, _, _, _, _, _, _, _, _, cooldown, _, _, _, unused, canPay, _⟩ :=
      (promises.1.2 kind d onChain).mp ok
    rcases bad with signer | used | long
    · exact signer canPay.1
    · exact used unused
    · exact Nat.not_lt_of_le cooldown long
  refine ⟨no, ?_⟩
  unfold Attempt.committed
  split
  · rename_i post run
    exact absurd ⟨post, run⟩ no
  · rfl

end DeriveInitPool

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveInitPool."
