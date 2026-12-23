import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.Resolve

/-! Old sentences of `AbstractSimpleSpecs` about Op 22 (`setPortfolioMatcher_effect`), Op 19 for portfolios
(`closeAccount_effect`) and the money left in a market that resolves (`resolveMarket_effect`, `totalPosPnl = 0`).
Read on `wrip-table` 8652b2c8 (build it there). -/
set_option autoImplicit false

namespace OldFromNewOwner
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve

/-- `setPortfolioMatcher_effect`: the owner signed; only the matcher field changes; no other account changes. -/
theorem setPortfolioMatcher_effect (only : Matcher.OnlyIf) (effect : Matcher.Effect) (d : Matcher) (ok : d.ok) :
    d.pfl.before.owner = d.owner.key ∧ d.owner.signed ∧ OwnerOps.PortfolioAt d.pfl.old d.pid ∧
    d.pfl.after = { d.pfl.before with matcherCtx := d.ctx.key } ∧
    (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
    OwnerOps.PortfolioAt d.pfl.new d.pid ∧ ∀ k, k ∉ [d.pfl.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨-, -, -, -, signed, genuine, owner⟩ := only d ok
  obtain ⟨data, legs, -, after, others⟩ := effect d ok
  exact ⟨owner, signed, genuine, data, legs, after, fun k out => d.after_of_onlyChanges ok others out⟩

/-- `closeAccount_effect`, portfolio half. The receiving account is now the owner. A market is closed by Op 26. -/
theorem closePortfolio_effect (only : ClosePfl.OnlyIf) (d : ClosePfl) (ok : d.ok) :
    d.owner.signed ∧ d.pfl.before.owner = d.owner.key ∧ d.pfl.key ≠ d.owner.key ∧ d.pfl.writable ∧
    d.owner.writable ∧ OwnerOps.PortfolioAt d.pfl.old d.pid := by
  obtain ⟨two, distinct, -, wp, wo, signed, genuine, owner, -⟩ := only d ok
  refine ⟨signed, owner, ?_, wp, wo, genuine⟩
  intro same
  have h0 : 0 < (d.metas.map (·.key)).length := by rw [List.length_map]; exact Nat.lt_of_lt_of_eq (by decide) two.symm
  have h1 : 1 < (d.metas.map (·.key)).length := by rw [List.length_map]; exact Nat.lt_of_lt_of_eq (by decide) two.symm
  have keys : (d.metas.map (·.key))[0] = (d.metas.map (·.key))[1] := by
    rw [List.getElem_map, List.getElem_map]; exact same
  exact absurd ((List.getElem_inj distinct).mp keys) (by decide)

/-- The old sweep of a market with no gain left (`resolveDustSweepPure`, its market half). -/
def oldSweep (m : Rec.Market) : Rec.Market :=
  let hasIns := decide (m.insuranceAuth ≠ Pubkey.zero)
  let hasBuf := decide (m.bufferAuth ≠ Pubkey.zero)
  let hasRew := decide (m.rewardRecipient ≠ Pubkey.zero)
  let m1 :=
    if m.realizedPool > 0 then
      if hasIns then { m with realizedPool := 0, insurance := m.insurance + m.realizedPool }
      else if hasRew then { m with realizedPool := 0, rewardAccrued := m.rewardAccrued + m.realizedPool }
      else { m with realizedPool := 0, insurance := m.insurance + m.realizedPool }
    else m
  let m2 :=
    if !hasIns && hasRew then
      if m1.insurance > 0 then
        { m1 with insFronted := 0, insurance := 0, rewardAccrued := m1.rewardAccrued + m1.insurance }
      else { m1 with insFronted := 0 }
    else { m1 with insFronted := 0 }
  if !hasBuf && m2.buffer > 0 then
    if hasRew then { m2 with buffer := 0, rewardAccrued := m2.rewardAccrued + m2.buffer }
    else if hasIns then { m2 with buffer := 0, insurance := m2.insurance + m2.buffer }
    else m2
  else m2

theorem u64_pos (x : UInt64) : x > 0 ↔ x ≠ 0 := by
  constructor
  · intro h e; rw [e] at h; exact absurd h (by decide)
  · intro h
    refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e => h (UInt64.toNat.inj ?_))
    rw [e]; rfl

/-- **The sweep is the old one** in every market that has an insurance key or a reward recipient. (`createMarket`
refuses the others.) `resolved` has `insFronted = 0`. -/
theorem sweep_same (m : Rec.Market) (somebody : m.insuranceAuth ≠ Pubkey.zero ∨ m.rewardRecipient ≠ Pubkey.zero)
    (front : m.insFronted = 0) : handOn m = oldSweep m := by
  obtain ⟨⟩ := m
  subst front
  unfold handOn oldSweep looseToInsurance looseBuffer at *
  dsimp only at somebody ⊢
  simp only [u64_pos]
  grind

end OldFromNewOwner
