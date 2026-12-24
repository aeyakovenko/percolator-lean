import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.Positions

/-! Old sentences of Ops 16 and 17 (`PromiseCoreWindDownFwd`, `PromiseCoreCranksFwd`), restated over the new calls,
from the new promises alone. -/
set_option autoImplicit false

namespace OldFromNewEnd
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Resolve

/-- The old `resolved`, over the new market record. -/
def oldResolved (b : Rec.Market) : Rec.Market :=
  { b with status := STATUS_RESOLVED, insFronted := 0, resolvedDen := b.totalPosPnl,
           resolvedNum := if b.realizedPool < b.totalPosPnl then b.realizedPool else b.totalPosPnl }

theorem min_eq_ite_lt (a b : UInt64) : min a b = if a < b then a else b := by
  by_cases h : a < b
  · rw [if_pos h]; show (if a ≤ b then a else b) = a
    rw [if_pos (UInt64.le_of_lt h)]
  · rw [if_neg h]; show (if a ≤ b then a else b) = b
    split
    · rename_i le; exact UInt64.le_antisymm le (UInt64.not_lt.mp h)
    · rfl

/-- `op16_resolveMarket_constructive`. The old premises on the DEX account are not needed. -/
theorem op16_resolveMarket (works : ResolveCall.Works) (effect : ResolveCall.Effect) (d : ResolveCall)
    (one : d.metas.length = 1) (data : d.ix.size = 1) (writable : d.mkt.writable)
    (genuine : MarketAt d.mkt.old d.pid) (wd : d.mkt.before.status = STATUS_WINDDOWN)
    (z1 : d.mkt.before.oiLong = 0) (z2 : d.mkt.before.oiShort = 0) (z3 : d.mkt.before.rawBasisLong = 0)
    (z4 : d.mkt.before.rawBasisShort = 0) (z5 : d.mkt.before.activeLegs = 0)
    (pnl : d.mkt.before.totalPosPnl ≠ 0) :
    d.ok ∧ d.mkt.after = oldResolved d.mkt.before := by
  have ok : d.ok := works d
    ⟨one, data, writable, genuine, wd, z1, z2, z3, z4, z5, fun h => absurd h pnl⟩
  refine ⟨ok, ?_⟩
  rw [(effect d ok).1]
  have keep : d.resolved.totalPosPnl ≠ 0 := pnl
  unfold settled
  rw [if_neg keep]
  unfold ResolveCall.resolved oldResolved
  simp only [min_eq_ite_lt]

/-- `resolveMarket_effect`: what every successful call found and did. New: the DEX account is not passed. -/
theorem resolveMarket_effect (only : ResolveCall.OnlyIf) (effect : ResolveCall.Effect) (d : ResolveCall) (ok : d.ok) :
    MarketAt d.mkt.old d.pid ∧ d.mkt.before.status = STATUS_WINDDOWN ∧ d.mkt.before.oiLong = 0 ∧
    d.mkt.before.oiShort = 0 ∧ d.mkt.before.rawBasisLong = 0 ∧ d.mkt.before.rawBasisShort = 0 ∧
    d.mkt.before.activeLegs = 0 ∧
    (d.mkt.before.totalPosPnl ≠ 0 → d.mkt.after = { d.mkt.before with
      status := STATUS_RESOLVED, resolvedNum := min d.mkt.before.realizedPool d.mkt.before.totalPosPnl
      resolvedDen := d.mkt.before.totalPosPnl, insFronted := 0 }) ∧
    ∀ k, k ∉ [d.mkt.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨-, -, -, genuine, wd, z1, z2, z3, z4, z5, -⟩ := only d ok
  obtain ⟨after, -, -, others⟩ := effect d ok
  refine ⟨genuine, wd, z1, z2, z3, z4, z5, fun some => ?_, fun k out => d.after_of_onlyChanges ok others out⟩
  rw [after]
  unfold settled
  have left : d.resolved.totalPosPnl ≠ 0 := some
  rw [if_neg left]
  rfl

/-- The part of the old `claimMkt`, over the new market record. -/
def oldClaimMkt (m : Rec.Market) (l : Rec.Leg) (pay : UInt64) : Rec.Market :=
  { m with realizedPool := m.realizedPool - pay, totalPosPnl := m.totalPosPnl - l.posPnl }

/-- In a sane DEX a flat position holds no lock. -/
theorem flat_unlocked (c : Chain) (pid dex p : Pubkey) (sane : Positions.Sane c pid dex)
    (portfolio : PortfolioOf c pid dex p) (j : Nat) (slot : j < MAX_LEGS.toNat)
    (flat : (positionIn (c.acctOrEmpty p).data j).side = SIDE_FLAT) :
    (positionIn (c.acctOrEmpty p).data j).lockedMm = 0 :=
  (((sane.2.1 p portfolio).1.2.2.2 j slot) (Or.inr flat)).1

/-- `op17_claimResolved_constructive`. The call now names the place. New premise: the DEX is sane (the old sentence
needed no lock premise; in a sane DEX the flat place holds none). The old DEX totals are no longer kept. -/
theorem op17_claimResolved (works : ClaimCall.Works) (effect : ClaimCall.Effect) (d : ClaimCall)
    (two : d.metas.length = 2) (distinct : d.Distinct) (data : d.ix.size = 2)
    (writable : d.mkt.writable ∧ d.pfl.writable) (genuine : MarketAt d.mkt.old d.pid ∧ PortfolioAt d.pfl.old d.pid)
    (link : d.pfl.before.dex = d.mkt.before.dex) (status : d.mkt.before.status = STATUS_RESOLVED)
    (slot : d.index < MAX_LEGS.toNat) (hit : d.leg.active ≠ 0 ∧ d.leg.market = d.mkt.key)
    (flat : d.leg.side = SIDE_FLAT ∧ d.leg.rawBasis = 0) (sane : Positions.Sane d.c d.pid d.mkt.before.dex)
    (fits : d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat
        ≤ d.mkt.before.realizedPool.toNat ∧
      d.pfl.before.capital.toNat
        + d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat < 2 ^ 64 ∧
      d.leg.posPnl.toNat < d.mkt.before.totalPosPnl.toNat) :
    d.ok ∧ d.pay = d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat ∧
      d.mkt.after = oldClaimMkt d.mkt.before d.leg (UInt64.ofNat d.pay) ∧
      d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } ∧
      positionIn d.pfl.new.data d.index = noPosition := by
  have pay : d.pay = d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat := by
    unfold ClaimCall.pay
    split
    · rename_i h; simp [h]
    · rfl
  have le : d.leg.posPnl ≤ d.mkt.before.totalPosPnl := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt fits.2.2)
  have left : d.paid.totalPosPnl ≠ 0 := by
    show d.mkt.before.totalPosPnl - d.leg.posPnl ≠ 0
    intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_sub_of_le _ _ le] at this
    have lt := fits.2.2
    simp only [UInt64.toNat_zero] at this
    omega
  have lock : d.leg.lockedMm = 0 :=
    flat_unlocked d.c d.pid d.mkt.before.dex d.pfl.key sane ⟨genuine.2.2.1, genuine.2.2.2.1, genuine.2.2.2.2, link⟩
      d.index slot flat.1
  have ok : d.ok := works d
    ⟨two, distinct, data, writable.1, writable.2, genuine.1, genuine.2, link, status, slot, hit.1, hit.2, flat.1,
      flat.2, lock, pay ▸ fits.1, le, pay ▸ fits.2.1, fun h => absurd h left⟩
  obtain ⟨pfl, mkt, gone, -⟩ := effect d ok
  refine ⟨ok, pay, ?_, pfl, gone⟩
  rw [mkt]
  unfold settled
  rw [if_neg left]
  rfl

end OldFromNewEnd

#print axioms OldFromNewEnd.min_eq_ite_lt
#print axioms OldFromNewEnd.op16_resolveMarket
#print axioms OldFromNewEnd.resolveMarket_effect
#print axioms OldFromNewEnd.flat_unlocked
#print axioms OldFromNewEnd.op17_claimResolved
