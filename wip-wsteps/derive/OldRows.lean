import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.Headline
import Percolator.Insurance.Audit.InsuranceAll
import Percolator.Matchers.Proofs.PropAmmHistory
import Percolator.Oracles.Proofs.AdapterInit

/-!
# The open rows of the deleted Audit pages of w272 (insurance, matchers) and wrecord (adapter)

Each row: the old theorem, then what says it now. The theorems and `#check`s below compile each name.

## Insurance queue (`Audit/ExitStepQueueInstances`, `-Chains`, `-Readback`)

* `insRequest_exitStep`: `Request.OnlyAndAlwaysIfAllowed` (success exactly when allowed; the old handler also refused
  a second request), `Request.IsQueued`, `Request.NothingElse`.
* `insCancel_exitStep`: `Cancel.OnlyAndAlwaysIfAllowed`, `Cancel.RequestIsGone`, `Cancel.NothingElse`.
* `insClose_exitStep`: `CloseReceipt.OnlyAndAlwaysIfAllowed`, `CloseReceipt.ReceiptIsGone`.
* `insRequest_receipt_ni`: `Request.OnlyAndAlwaysIfAllowed` (the owner signed, the receipt is theirs),
  `Request.IsQueued` (the shares asked for are pending), `Request.NothingElse` (only the receipt changes).
* `ins_cancel_effect`: `Cancel.OnlyAndAlwaysIfAllowed`, `Cancel.RequestIsGone`, `Cancel.NothingElse`.
* `insRequeue_stage`: from a receipt with no request, `Request.OnlyAndAlwaysIfAllowed` gives the success (each old
  premise is a clause of `Request.Allowed`) and `Request.IsQueued` what is written.
* The slot of the request, which these four wrote or read back, is no longer stored (the field ended).

## Custody (`Audit/CrossProgramCustody.InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`)

* The claim: `Withdraw.PoolHasFewer`, `Withdraw.ReceiptHasFewer`, `Withdraw.ThePayoutArrives` (exactly the payout
  leaves the vault for your account).
* The books (C13): `Withdraw.ThePayoutArrives` (a vault that covered what Core records still does).
* Success: `Withdraw.OnlyAndAlwaysIfAllowed`, when Core accepts the payment. That the real Core does accept it is not a
  sentence on this tree. THE ROW WAITS for `Withdraw.SucceedsWithTheRealCore` of w185-insall.
* A least payout of 0 is now refused (`Allowed` asks `0 < least`); a client names 1.

## Solvency (`Audit/ExitStepSolvency.withdrawInsurance_solventVC`, `-_solvent_targetStep`)

The old sum was of five totals stored in the DEX, which are gone (accepted). What it said for them is said for what the
accounts record: `payout_keeps_covers` in `OldSolvency.lean`, from `PotPayout.TheMoneyIsThere`. Over a history:
`Headline.StaysSane`.

## Matchers (`Audit/ProgramInstancesMatchers.prop_binding_trace`, `prop_cpi_binding_trace`)

`PropAmm.Audit.OwnerStays`: over any history, calls from other programs included, a context keeps its owner, the count
and all eight places of its list, and stays a context of the program. Entry by a call from another program is in
these histories: a call tree is written as consecutive entries, ours among them (doc of `EntryStep` in
`LeanSVM/Verify/Transaction.lean`).

## Adapter (`Oracles/Audit/OracleAdapter`)

* `AdapterInitAuthAndPin`: `AdapterInit.OnlyIf`, `AdapterInit.Effect`; in Lean in `wip-wdead/derive/OldAdapter`
  (`init_pins_feed_and_market`, `init_rest`). One conclusion is dropped: that the market's status is not 3
  (closed for good). No instruction of the new Core writes that status: closing a market empties its account
  (`CloseMkt.Effect`), and an empty account is no market.
* `AdapterInitRejectsBadAuthOrParams`: `init_rejects` below. A refused instruction commits nothing.
* `OracleAdapterPromises`: WEAKER. No adapter page proves that a Record or a Crank instruction succeeds (the old bundle
  had witnesses for the crank). `AdapterCrank.Possible` says when the price decision exists, not that the instruction
  succeeds. Init has `AdapterInit.Works` (every allowed Init succeeds), no example either.
-/
set_option autoImplicit false

/-! From `wip-wdead/derive/OldAdapter.lean`, where the whole old file is. -/
namespace Percolator.Oracles.Proofs.AdapterOldPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

/-- `oracleAdapter_init_maxFeedAge_capped`. -/
theorem init_maxFeedAge_capped (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    1 ≤ byteArrayReadU64 d.ix 4 ∧ byteArrayReadU64 d.ix 4 ≤ MAX_ORACLE_STALENESS :=
  (AdapterInit.onlyIf d ok).args.age

/-- `AdapterInitAuthAndPin` and `AdapterInitRejectsBadAuthOrParams`, the rest: an Init that succeeds was signed by an
adapter never set up before, for a market of `core` that names the adapter's address, within the limits. It stores the
feed account and its owner, changes no other account and calls nothing. -/
theorem init_rest (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    d.adapter.signed ∧ IsRecord d.adapter.old d.pid Percolator.Oracle.Rec.Adapter.size 0 ∧
    IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.MAGIC_MARKET ∧
    d.market.before.oracleAuth = d.authority.key ∧
    byteArrayReadU64 d.ix 12 ≤ BPS_DEN ∧ byteArrayReadU64 d.ix 20 ≤ BPS_DEN ∧
    byteArrayRead d.ix 2 ≤ FEED_SWITCHBOARD ∧
    (∃ bump, d.adapter.after = d.record bump ∧ (d.record bump).feedAccount = d.feed.key ∧
      (d.record bump).feedOwner = d.feed.old.owner) ∧
    d.OnlyChanges [d.adapter.key] ∧ d.calls = [] := by
  have allowed := AdapterInit.onlyIf d ok
  obtain ⟨⟨bump, _, after⟩, _, _, only, calls⟩ := AdapterInit.effect d ok
  exact ⟨allowed.signed.1, allowed.fresh, allowed.market, allowed.named, allowed.args.conf, allowed.args.funding,
    allowed.args.feed, ⟨bump, after, rfl, rfl⟩, only, calls⟩

end Percolator.Oracles.Proofs.AdapterOldPromises

namespace WstepsOldRows

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter
open Percolator.Insurance.Audit

/-- `ins_cancel_effect`. -/
theorem cancel_effect (sentences : Cancel.Promises) (d : Cancel) (ok : d.ok) :
    d.owner.signed ∧ d.receipt.before.owner = d.owner.key ∧
    d.receipt.after = { d.receipt.before with
      pendingWithdrawShares := 0, withdrawUnlockSlot := 0, exitCapPayout := 0
      startSlot := d.c.slot } ∧
    d.OnlyChanges [d.receipt.key] := by
  obtain ⟨⟨_, iff⟩, gone, nothing, _⟩ := sentences
  obtain ⟨_, _, _, _, owner, signed, _⟩ := (iff d).mp ok
  exact ⟨signed, owner, gone d ok, (nothing d ok).1⟩

/-- `insRequest_receipt_ni`. -/
theorem request_receipt (sentences : Request.Promises) (d : Request) (ok : d.ok) :
    d.owner.signed ∧ d.receipt.before.owner = d.owner.key ∧
    d.receipt.after.pendingWithdrawShares = d.amount ∧ d.OnlyChanges [d.receipt.key] := by
  obtain ⟨⟨_, iff⟩, queued, nothing, _⟩ := sentences
  obtain ⟨⟨_, _, _, signed, _, _, _, owner, _⟩, _⟩ := (iff d).mp ok
  refine ⟨signed, owner, ?_, (nothing d ok).1⟩
  exact congrArg (·.pendingWithdrawShares) (queued d ok).1

/-- `AdapterInitRejectsBadAuthOrParams`. -/
theorem init_rejects (d : Percolator.Oracles.Audit.AdapterInit.Init)
    (bad : ¬ d.adapter.signed ∨ byteArrayReadU32 d.adapter.old.data 0 ≠ 0 ∨ byteArrayReadU64 d.ix 4 = 0 ∨
      MAX_ORACLE_STALENESS < byteArrayReadU64 d.ix 4 ∨ FEED_SWITCHBOARD < byteArrayRead d.ix 2) : ¬ d.ok := by
  intro ok
  obtain ⟨signed, fresh, _, _, _, _, feed, _⟩ := Percolator.Oracles.Proofs.AdapterOldPromises.init_rest d ok
  have age := Percolator.Oracles.Proofs.AdapterOldPromises.init_maxFeedAge_capped d ok
  rcases bad with h | h | h | h | h
  · exact h signed
  · exact h fresh.2.2.2
  · rw [h] at age
    exact absurd age.1 (by decide)
  · exact absurd age.2 (UInt64.not_le.mpr h)
  · exact absurd feed (UInt8.not_le.mpr h)

#print axioms cancel_effect
#print axioms request_receipt
#print axioms init_rejects

/-- `insRequest_exitStep`: success exactly when allowed, the request is queued, only the receipt changes. -/
theorem request_step (sentences : Request.Promises) (d : Request) :
    (d.ok ↔ d.Allowed) ∧ (d.ok → d.receipt.after.pendingWithdrawShares = d.amount ∧ d.OnlyChanges [d.receipt.key]) := by
  obtain ⟨⟨_, iff⟩, queued, nothing, _⟩ := sentences
  exact ⟨iff d, fun ok => ⟨congrArg (·.pendingWithdrawShares) (queued d ok).1, (nothing d ok).1⟩⟩

/-- `insCancel_exitStep`. -/
theorem cancel_step (sentences : Cancel.Promises) (d : Cancel) :
    (d.ok ↔ d.Allowed) ∧ (d.ok → d.receipt.after.pendingWithdrawShares = 0 ∧ d.OnlyChanges [d.receipt.key]) := by
  obtain ⟨⟨_, iff⟩, gone, nothing, _⟩ := sentences
  exact ⟨iff d, fun ok => ⟨congrArg (·.pendingWithdrawShares) (gone d ok), (nothing d ok).1⟩⟩

/-- `insClose_exitStep`. -/
theorem close_step (sentences : CloseReceipt.Promises) (d : CloseReceipt) :
    (d.ok ↔ d.Allowed) ∧ (d.ok → d.receipt.Closed ∧ d.owner.committed =
      { d.owner.old with lamports := d.owner.old.lamports + d.receipt.old.lamports } ∧
      d.OnlyChanges [d.receipt.key, d.owner.key]) := by
  obtain ⟨⟨_, iff⟩, gone, _⟩ := sentences
  refine ⟨iff d, fun ok => ?_⟩
  obtain ⟨closed, paid, only, _⟩ := gone d ok
  exact ⟨closed, paid, only⟩

/-- `insRequeue_stage`: an allowed request of a receipt with none open succeeds and is queued. -/
theorem requeue (sentences : Request.Promises) (d : Request) (allowed : d.Allowed) :
    d.ok ∧ d.receipt.after.pendingWithdrawShares = d.amount ∧ d.receipt.after.exitCapPayout.toNat = d.worth := by
  obtain ⟨⟨_, iff⟩, queued, _, _⟩ := sentences
  have ok := (iff d).mpr allowed
  exact ⟨ok, congrArg (·.pendingWithdrawShares) (queued d ok).1, (queued d ok).2.2⟩

#print axioms request_step
#print axioms cancel_step
#print axioms close_step
#print axioms requeue

open Percolator.Insurance.Audit in
#check (Request.OnlyAndAlwaysIfAllowed, Request.IsQueued, Request.NothingElse)
open Percolator.Insurance.Audit in
#check (Cancel.OnlyAndAlwaysIfAllowed, Cancel.RequestIsGone, Cancel.NothingElse)
open Percolator.Insurance.Audit in
#check (CloseReceipt.OnlyAndAlwaysIfAllowed, CloseReceipt.ReceiptIsGone)
open Percolator.Insurance.Audit in
#check (Withdraw.OnlyAndAlwaysIfAllowed, Withdraw.PoolHasFewer, Withdraw.ReceiptHasFewer, Withdraw.ThePayoutArrives)
#check Percolator.Core.Audit.Headline.StaysSane
#check Percolator.PropAmm.Proofs.ownerStays
#check (Percolator.Oracles.Audit.AdapterInit.OnlyIf, Percolator.Oracles.Audit.AdapterInit.Effect,
  Percolator.Oracles.Audit.AdapterInit.Works, Percolator.Core.Audit.OwnerOps.CloseMkt.Effect)

end WstepsOldRows
