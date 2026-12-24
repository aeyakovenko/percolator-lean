import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.ClearPositionFacts

/-!
The old `Rejects` statements of `Core/Audit` and the two statements about a portfolio's matcher, over the new calls,
from the proved new pages.

SetMatcherRejectsUnsigned: `matcher_rejects_unsigned`
SetMatcherOwnerOnly: weaker: `matcher_owner_only`; lost: the call with two accounts that cleared the matcher is gone
  (name nobody by giving the System program as third account); exactly three distinct accounts and one byte
StartWindDownRejectsFresh: `startWindDown_rejects`
UpdateOracleRejectsUnauthorizedOrSameSlot: `updateOracle_rejects`
CloseAccountRejectsUnauthorizedOrNonEmpty: `closePortfolio_rejects` (the market half: Op 26, `closeMarket_rejects`;
  anybody may close a
  resolved, completely empty market: accepted by the user, 2026-12-24)
ResolveMarketRejectsInvalid: `resolve_rejects`
ClaimResolvedRejectsNonResolved: `claim_rejects`
ClearDeadLegRejectsResolved: `clear_rejects`
-/
set_option autoImplicit false

namespace OldRejectRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

open Percolator.Core.Audit.OwnerOps in
theorem matcher_rejects_unsigned (d : Matcher) (no : ¬ d.owner.signed) : ¬ d.ok ∧ d.after = d.c := by
  have n : ¬ d.ok := fun ok => no (matcher_onlyIf d ok).2.2.2.2.1
  exact ⟨n, d.refused n⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_owner_only :
    (∀ d : Matcher, d.Allowed → d.ok ∧ d.pfl.after = { d.pfl.before with matcherCtx := d.ctx.key } ∧
      d.OnlyChanges [d.pfl.key]) ∧
    (∀ d : Matcher, d.ok → d.pfl.before.owner = d.owner.key ∧ d.owner.signed ∧
      d.pfl.after = { d.pfl.before with matcherCtx := d.ctx.key } ∧
      (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
      d.OnlyChanges [d.pfl.key]) := by
  refine ⟨fun d allowed => ?_, fun d ok => ?_⟩
  · have ok := matcher_works d allowed
    obtain ⟨data, -, -, -, only⟩ := matcher_effect d ok
    exact ⟨ok, data, only⟩
  · obtain ⟨-, -, -, -, signed, -, owner⟩ := matcher_onlyIf d ok
    obtain ⟨data, legs, -, -, only⟩ := matcher_effect d ok
    exact ⟨owner, signed, data, legs, only⟩

open Percolator.Core.Audit.Cranks in
theorem startWindDown_rejects (d : WindDown) (bad : d.mkt.before.status ≠ STATUS_ACTIVE ∨
    d.c.slot.toNat ≤ d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, active, stale⟩ := (windDown_works d).mp ok
    exact bad.elim (fun n => n active) (fun fresh => Nat.not_le_of_lt stale fresh)
  exact ⟨no, d.refused no⟩

open Percolator.Core.Audit.Cranks in
theorem updateOracle_rejects (d : Price) (bad : ¬ d.oracle.signed ∨ d.mkt.before.oracleAuth ≠ d.oracle.key ∨
    d.c.slot ≤ d.mkt.before.lastOracleSlot ∨ d.mkt.before.status ≠ STATUS_ACTIVE) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, signed, -, status, auth, slot, -⟩ := (price_works d).mp ok
    rcases bad with h | h | h | h
    · exact h signed
    · exact h auth
    · exact UInt64.not_lt.mpr h slot
    · exact h status
  exact ⟨no, d.refused no⟩

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_rejects (d : ClosePfl) (bad : ¬ d.owner.signed ∨ d.pfl.before.owner ≠ d.owner.key ∨
    d.pfl.before.capital ≠ 0 ∨ ¬ d.Distinct) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, distinct, -, -, -, signed, -, owner, capital, -⟩ := portfolio_onlyIf d ok
    rcases bad with h | h | h | h
    · exact h signed
    · exact h owner
    · exact h capital
    · exact h distinct
  exact ⟨no, d.refused no⟩

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_rejects (d : CloseMkt) (bad : d.mkt.before.status ≠ STATUS_RESOLVED ∨ ¬ d.Distinct) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, distinct, -, -, -, -, resolved, -⟩ := market_onlyIf d ok
    exact bad.elim (fun h => h resolved) (fun h => h distinct)
  exact ⟨no, d.refused no⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_rejects (d : ResolveCall) (bad : d.mkt.before.status ≠ STATUS_WINDDOWN ∨ d.mkt.before.oiLong ≠ 0 ∨
    d.mkt.before.oiShort ≠ 0 ∨ d.mkt.before.rawBasisLong ≠ 0 ∨ d.mkt.before.rawBasisShort ≠ 0 ∨
    d.mkt.before.activeLegs ≠ 0) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, status, z1, z2, z3, z4, z5, -⟩ := resolve_onlyIf d ok
    rcases bad with h | h | h | h | h | h
    · exact h status
    · exact h z1
    · exact h z2
    · exact h z3
    · exact h z4
    · exact h z5
  exact ⟨no, d.refused no⟩

open Percolator.Core.Audit.Resolve in
theorem claim_rejects (d : ClaimCall) (bad : d.mkt.before.status ≠ STATUS_RESOLVED) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, -, -, -, -, status, -⟩ := claim_onlyIf d ok
    exact bad status
  exact ⟨no, d.refused no⟩

open Percolator.Core.Audit.ClearPosition in
theorem clear_rejects (d : ClearPosition.Call) (bad : d.m.status ≠ STATUS_ACTIVE ∧ d.m.status ≠ STATUS_WINDDOWN) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, -, status⟩ := Proofs.ClearPosition.onlyIf.1 d ok
    exact status.elim bad.1 bad.2
  exact ⟨no, d.refused no⟩

end OldRejectRows

#print axioms OldRejectRows.matcher_rejects_unsigned
#print axioms OldRejectRows.matcher_owner_only
#print axioms OldRejectRows.startWindDown_rejects
#print axioms OldRejectRows.updateOracle_rejects
#print axioms OldRejectRows.closePortfolio_rejects
#print axioms OldRejectRows.closeMarket_rejects
#print axioms OldRejectRows.resolve_rejects
#print axioms OldRejectRows.claim_rejects
#print axioms OldRejectRows.clear_rejects
