import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceWithdraw

/-
The old promise of the whole exit in a row (`Percolator/Verify/PromiseInsBufWithdrawCpi.lean`): cancel, request again,
wait, withdraw everything, close. From the promises of the four operations alone.

Each call follows the one before by reading the receipt that it left. What other transactions do in between is not
restricted. What the withdrawal does to the pool, the market, the token accounts and other accounts is in
`DeriveRealWithdraw.settles`; what the closing does to lamports is `CloseReceipt.ReceiptIsGone`.

cancel_request_withdraw_close_trace: all_succeed
-/
set_option autoImplicit false

namespace Percolator.Insurance.Derive.ExitTrace
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem all_succeed (cancels : Cancel.Promises) (requests : Request.Promises) (new : Withdraw.Promises)
    (closes : CloseReceipt.Promises) {kind : PoolKind} (a : Cancel) (r : Request) (w : Withdraw kind) (e : CloseReceipt)
    -- the cancellation
    (cancel : a.Allowed)
    -- the new request, for all the shares
    (afterCancel : r.receipt.before = a.receipt.after)
    (asked : r.WellFormed) (there : IsMarketOf r.pool.before r.mkt) (all : r.amount = a.receipt.before.shares)
    (positiveAmount : 0 < r.amount) (shared : r.pool.before.totalShares ≠ 0) (worth : 0 < r.worth) (small : r.worth < 2 ^ 64)
    (waiting : r.pool.before.withdrawDelaySlots ≠ 0)
    (room : r.c.slot.toNat + r.pool.before.withdrawDelaySlots.toNat < 2 ^ 64)
    -- the withdrawal of all, when the waiting time is over
    (afterRequest : w.Follows r)
    (formed : w.WellFormed) (lives : w.MarketLives) (shares : w.shares = r.amount.toNat)
    (held : w.receipt.before.shares.toNat ≤ w.total)
    (cooled : w.pool.before.cooldownSlots ≠ 0 →
      w.receipt.before.lastDepositSlot.toNat + w.pool.before.cooldownSlots.toNat ≤ w.c.slot.toNat)
    (least : 0 < w.least) (enough : w.least ≤ w.payout) (would : w.CoreWouldPay) (answers : w.CoreAnswers)
    -- the closing
    (afterWithdraw : e.receipt.before = w.receipt.after)
    (shut : e.metas.length = 2 ∧ e.Distinct ∧ e.receipt.writable ∧ e.owner.writable ∧
      IsRecord e.receipt.old e.pid Rec.Receipt.size Rec.Receipt.marker ∧
      e.receipt.before.owner = e.owner.key ∧ e.owner.signed ∧
      e.owner.old.lamports.toNat + e.receipt.old.lamports.toNat < 2 ^ 64) :
    a.ok ∧ r.ok ∧ w.ok ∧ e.ok := by
  obtain ⟨cancelWhen, gone, _, _⟩ := cancels
  obtain ⟨requestWhen, queued, _, _⟩ := requests
  obtain ⟨_, succeeds, _, _, fewer, _, _, _, _, _, _⟩ := new
  obtain ⟨closeWhen, _, _⟩ := closes
  have first : a.ok := (cancelWhen.2 a).mpr cancel
  have left := gone a first
  have kept : r.receipt.before.shares = a.receipt.before.shares := by rw [afterCancel, left]
  have open_ : r.receipt.before.pendingWithdrawShares = 0 := by rw [afterCancel, left]
  have second : r.ok := (requestWhen.2 r).mpr ⟨asked, there, positiveAmount, by rw [kept, all]; exact UInt64.le_refl _, shared,
    worth, waiting, open_, small, room⟩
  obtain ⟨now, unlock, _⟩ := queued r second
  obtain ⟨-, same, wait, later⟩ := afterRequest
  have pending : w.receipt.before.pendingWithdrawShares = r.amount := by rw [same, now]
  have holds : w.receipt.before.shares = r.amount := by rw [same, now]; exact kept.trans all.symm
  have opens : w.receipt.before.withdrawUnlockSlot = r.receipt.after.withdrawUnlockSlot := by rw [same]
  have positive : 0 < r.amount.toNat := UInt64.lt_iff_toNat_lt.mp positiveAmount
  have due : w.Due := by
    refine ⟨shares ▸ positive, by rw [shares, holds]; exact Nat.le_refl _, held, cooled, fun _ => ⟨?_, ?_⟩⟩
    · unfold Withdraw.requested
      rw [shares, pending]
      exact Nat.le_refl _
    · rw [UInt64.le_iff_toNat_le, opens, unlock]
      exact later
  have third : w.ok := succeeds w ⟨formed, lives, due, least, enough⟩ would answers
  have emptied : w.receipt.after.shares = 0 := by
    have sum := (fewer w third).1
    rw [shares, holds] at sum
    exact UInt64.toNat_inj.mp (show w.receipt.after.shares.toNat = 0 by omega)
  obtain ⟨two, apart, writes, pays, record, owns, signs, fits⟩ := shut
  have fourth : e.ok := (closeWhen.2 e).mpr ⟨two, apart, writes, pays, record, owns, signs,
    by rw [afterWithdraw, emptied], fits⟩
  exact ⟨first, second, third, fourth⟩

end Percolator.Insurance.Derive.ExitTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.ExitTrace."
