import Percolator.Insurance.Audit.InsuranceDeposit

/-!
What a deposit into a pool does, from the sentences of `Percolator/Insurance/Audit/InsuranceDeposit.lean` alone.

- `tx_insDeposit_refines_gen` (`PromiseInsuranceTxSpecs`): `deposit_does`, `fair_price`
- `CompiledInsStep.combined` (`PromiseCoreMktInsLaw`), its case of a deposit: `pool_step`. An instruction of Core:
  ShareValueOld `core_law`; a withdrawal: DeriveOldWithdraw `is_a_pool_step`

Where the old statement asked for a contract of the called program, this one asks for the real Core (`CoreIsDeployed`).
The old price counted lent insurance in; now nothing is lent when a deposit succeeds (`nothing_lent`), so it is the
same price.
-/
set_option autoImplicit false

namespace OldDepositRow
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Insurance.Audit

variable (P : Deposit.Promises) (d : Deposit) (ok : d.ok)
include P ok

/-- The market is the pool's own and active, and none of an insurance pool's money is lent. -/
theorem nothing_lent : IsMarketOf d.pool.before d.mkt ∧ d.mkt.before.status = STATUS_ACTIVE ∧
    (d.pool.before.poolKind = 0 → d.mkt.before.insFronted = 0) :=
  (((P.1.2 d).1 ok).2.1).2

/-- Old: `DepositPricing`, and the total grows. -/
theorem fair_price : 0 < d.minted ∧ d.least ≤ d.minted ∧ d.pool.after.totalShares.toNat = d.newTotal ∧
    d.worth ≤ d.amount ∧
    (d.total ≠ 0 → 0 < d.cash ∧ d.minted = d.amount * d.total / d.cash ∧ d.newTotal = d.total + d.minted ∧
      d.cash * d.newTotal ≤ (d.cash + d.amount) * d.total) ∧
    (d.total = 0 → d.minted = d.amount - 1000 ∧ d.newTotal = d.cash + d.amount) ∧ d.total ≤ d.newTotal := by
  obtain ⟨-, -, some_, least, -⟩ := (P.1.2 d).1 ok
  obtain ⟨worth, -, later⟩ := P.2.2.2.2.1 d ok
  refine ⟨some_, least, (P.2.2.1 d ok).2.1, worth, fun more => ⟨?_, ?_, ?_, (later more).1⟩, fun first => ⟨?_, ?_⟩, ?_⟩
  · refine Nat.pos_of_ne_zero fun none => ?_
    unfold Deposit.minted at some_
    rw [ite_eq_right more, none, Nat.div_zero] at some_
    exact Nat.lt_irrefl _ some_
  · unfold Deposit.minted
    exact ite_eq_right more
  · unfold Deposit.newTotal
    exact ite_eq_right more
  · unfold Deposit.minted
    exact ite_eq_left first
  · unfold Deposit.newTotal
    exact ite_eq_left first
  · unfold Deposit.newTotal
    split <;> omega

/-- What the call writes, with the real Core: the money is in the market, the rest of the market is the same (what is
lent and the status too), the receipt has the new shares, the waiting time restarts. -/
theorem deposit_does (deployed : d.CoreIsDeployed) :
    cashIn d.kind (Core.Audit.marketAt d.committed d.mkt.key) = d.cash + d.amount ∧
    (Core.Audit.marketAt d.committed d.mkt.key).insFronted = d.mkt.before.insFronted ∧
    (Core.Audit.marketAt d.committed d.mkt.key).status = d.mkt.before.status ∧
    d.receipt.after.shares.toNat = d.receipt.before.shares.toNat + d.minted ∧
    d.receipt.after.startSlot = d.c.slot ∧
    d.receipt.after.minShares = (if d.receipt.before.shares = 0 then d.receipt.after.shares else
      min d.receipt.before.minShares d.receipt.after.shares) := by
  obtain ⟨-, -, cash, only⟩ := P.2.2.2.2.2.2.1 d ok deployed
  obtain ⟨fields, sum, -⟩ := P.2.2.2.1 d ok
  have field {β : Type} (f : Receipt → β) := congrArg f fields
  refine ⟨cash, ?_, ?_, sum, field (·.startSlot), field (·.minShares)⟩
  all_goals
    unfold OnlyCashChanges at only
    split at only <;> rw [only]

/-- A deposit is a step in which no share loses: cash per share does not fall. Nothing is lent before it, and nothing is
lent by it, so cash is all that is behind the shares. -/
theorem pool_step (deployed : d.CoreIsDeployed) :
    let after := cashIn d.kind (Core.Audit.marketAt d.committed d.mkt.key)
    0 < d.pool.after.totalShares.toNat ∧
    (d.total ≠ 0 → d.cash * d.pool.after.totalShares.toNat ≤ after * d.total) := by
  obtain ⟨some_, -, sum, -, later, first, -⟩ := fair_price P d ok
  obtain ⟨cash, -⟩ := deposit_does P d ok deployed
  dsimp only
  rw [sum, cash]
  refine ⟨?_, fun more => (later more).2.2.2⟩
  by_cases none : d.total = 0
  · obtain ⟨minted, total⟩ := first none
    omega
  · have := (later none).2.2.1
    omega

end OldDepositRow
