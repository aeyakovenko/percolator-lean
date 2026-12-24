import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceWithdraw

/-
The old promises of several calls in a row (`Percolator/Verify/PromiseInsBufWithdrawCpi.lean`): request, wait,
withdraw all or a part; and cancel, request again, wait, withdraw everything, close. From the promises of the
operations alone.

Each call follows the one before by reading the receipt that it left. What other transactions do in between is not
restricted. What the withdrawal does to the pool, the market, the token accounts and other accounts is in
`DeriveRealWithdraw.settles`; what the closing does to lamports is `CloseReceipt.ReceiptIsGone`.

cancel_request_withdraw_close_trace: all_succeed
delayed_settlement_of_ledger: request_then_withdraw (what the withdrawal does: `DeriveRealWithdraw.settles`)
-/
set_option autoImplicit false

namespace Percolator.Insurance.Derive.ExitTrace
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-- A request that is allowed succeeds, and after its waiting time a withdrawal of all or a part of it does too. The
    receipt then holds what `Request.IsQueued` says. -/
theorem request_then_withdraw (requests : Request.Promises) (new : Withdraw.Promises) {kind : PoolKind} (r : Request)
    (w : Withdraw kind) (asked : r.Allowed) (afterRequest : w.Follows r) (formed : w.WellFormed) (lives : w.MarketLives)
    (positive : 0 < w.shares) (part : w.shares ≤ r.amount.toNat) (holds : w.shares ≤ w.receipt.before.shares.toNat)
    (held : w.receipt.before.shares.toNat ≤ w.total)
    (cooled : w.pool.before.cooldownSlots ≠ 0 →
      w.receipt.before.lastDepositSlot.toNat + w.pool.before.cooldownSlots.toNat ≤ w.c.slot.toNat)
    (least : 0 < w.least) (enough : w.least ≤ w.payout) (would : w.CoreWouldPay) (answers : w.CoreAnswers) :
    r.ok ∧ w.receipt.before.pendingWithdrawShares = r.amount ∧ w.ok := by
  have second : r.ok := (requests.1.2 r).mpr asked
  obtain ⟨_, queued, _, _⟩ := requests
  obtain ⟨_, succeeds, _⟩ := new
  obtain ⟨now, unlock, _⟩ := queued r second
  obtain ⟨-, same, wait, later⟩ := afterRequest
  have pending : w.receipt.before.pendingWithdrawShares = r.amount := by rw [same, now]
  have opens : w.receipt.before.withdrawUnlockSlot = r.receipt.after.withdrawUnlockSlot := by rw [same]
  have due : w.Due := by
    refine ⟨positive, holds, held, cooled, fun _ => ⟨?_, ?_⟩⟩
    · unfold Withdraw.requested
      rw [pending]
      exact part
    · rw [UInt64.le_iff_toNat_le, opens, unlock]
      exact later
  exact ⟨second, pending, succeeds w ⟨formed, lives, due, least, enough⟩ would answers⟩

theorem all_succeed (cancels : Cancel.Promises) (requests : Request.Promises) (new : Withdraw.Promises)
    (closes : CloseReceipt.Promises) {kind : PoolKind} (a : Cancel) (r : Request) (w : Withdraw kind) (e : CloseReceipt)
    -- the cancellation
    (cancel : a.Allowed)
    -- the new request, for all the shares
    (afterCancel : r.receipt.before = a.receipt.after)
    (asked : r.WellFormed) (there : IsMarketOf r.pool.before r.mkt) (all : r.amount = a.receipt.before.shares)
    (positiveAmount : 0 < r.amount) (shared : r.pool.before.totalShares ≠ 0)
    (worth : 0 < r.worth) (small : r.worth < 2 ^ 64)
    (waiting : r.pool.before.withdrawDelaySlots ≠ 0)
    (room : r.c.slot.toNat + r.pool.before.withdrawDelaySlots.toNat < 2 ^ 64)
    -- the withdrawal of all, when the waiting time is over
    (afterRequest : w.Follows r)
    (formed : w.WellFormed) (lives : w.MarketLives) (shares : w.shares = r.amount.toNat)
    (held : w.receipt.before.shares.toNat ≤ w.total)
    (cooled : w.pool.before.cooldownSlots ≠ 0 →
      w.receipt.before.lastDepositSlot.toNat + w.pool.before.cooldownSlots.toNat ≤ w.c.slot.toNat)
    (least : 0 < w.least) (enough : w.least ≤ w.payout) (would : w.CoreWouldPay) (answers : w.CoreAnswers)
    -- the closing: the receipt as the withdrawal left it, the same program and owner
    (left_ : e.receipt.old = w.receipt.new) (program : e.pid = w.pid) (same_ : e.owner.key = w.owner.key)
    (shut : e.metas.length = 2 ∧ e.Distinct ∧ e.receipt.writable ∧ e.owner.writable ∧ e.owner.signed ∧
      e.owner.old.lamports.toNat + e.receipt.old.lamports.toNat < 2 ^ 64) :
    a.ok ∧ r.ok ∧ w.ok ∧ e.ok ∧ e.receipt.Closed ∧
      e.owner.committed = { e.owner.old with lamports := e.owner.old.lamports + e.receipt.old.lamports } := by
  have promises := new
  obtain ⟨cancelWhen, gone, _, _⟩ := cancels
  obtain ⟨_, _, _, _, fewer, _⟩ := new
  obtain ⟨closeWhen, closed, _⟩ := closes
  have first : a.ok := (cancelWhen.2 a).mpr cancel
  have left := gone a first
  have kept : r.receipt.before.shares = a.receipt.before.shares := by rw [afterCancel, left]
  have open_ : r.receipt.before.pendingWithdrawShares = 0 := by rw [afterCancel, left]
  have second : r.ok := (requests.1.2 r).mpr ⟨asked, there, positiveAmount, by rw [kept, all]; exact UInt64.le_refl _,
    shared, worth, waiting, open_, small, room⟩
  have holds : w.receipt.before.shares = r.amount := by
    rw [afterRequest.2.1, (requests.2.1 r second).1]
    exact kept.trans all.symm
  have asks : r.Allowed := ⟨asked, there, positiveAmount, by rw [kept, all]; exact UInt64.le_refl _,
    shared, worth, waiting, open_, small, room⟩
  have third : w.ok := (request_then_withdraw requests promises r w asks afterRequest formed lives
    (shares ▸ UInt64.lt_iff_toNat_lt.mp positiveAmount) (Nat.le_of_eq shares)
    (by rw [shares, holds]; exact Nat.le_refl _) held cooled least enough would answers).2.2
  have emptied : w.receipt.after.shares = 0 := by
    have sum := (fewer w third).1
    rw [shares, holds] at sum
    exact UInt64.toNat_inj.mp (show w.receipt.after.shares.toNat = 0 by omega)
  obtain ⟨two, apart, writes, pays, signs, fits⟩ := shut
  obtain ⟨_, _, record, _⟩ := fewer w third
  have read : e.receipt.before = w.receipt.after :=
    congrArg Rec.Receipt.readBytes (congrArg ChainAcct.data left_)
  have owns : w.receipt.after.owner = w.receipt.before.owner := by
    have both := (fewer w third).2
    by_cases waits : w.waits
    · exact congrArg (fun x => x.owner) (both.2.2.2 waits).2.1
    · exact congrArg (fun x => x.owner) (both.2.2.1 waits)
  have fourth : e.ok := (closeWhen.2 e).mpr ⟨two, apart, writes, pays, by rw [left_, program]; exact record,
    by rw [read, owns, formed.2.2.2.2.2.2.1, same_], signs, by rw [read, emptied], fits⟩
  exact ⟨first, second, third, fourth, (closed e fourth).1, (closed e fourth).2.1⟩

end Percolator.Insurance.Derive.ExitTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.ExitTrace."
