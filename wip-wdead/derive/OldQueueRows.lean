import Percolator.Insurance.Proofs.InsuranceAll
import Percolator.Verify.TypedCertifiedInsuranceModule

/-! Old rows about the queue of the insurance program (`Verify/PromiseInsBufDelayedExitFwd`, `Audit/ExitStep*`):
request, cancel and close a receipt. The error codes are not kept.

- `alias_error`, `close_alias`, `alias_rollback`: `alias_refused`, `refused_changes_nothing`
- `extra_error`: `extra_refused`
- `cancel_record`, `insCancel_exitStep`, `ins_cancel_effect`: `cancel_does`; `ins_buf_cancel_exists`: `cancel_works`
- `request_record`, `insRequest_exitStep`, `insRequest_receipt_ni`: `request_does`;
  `ins_buf_request_withdraw_exists`: `request_works`
- `close_refines`, `insClose_exitStep`: `close_does`, `close_works`
- `DispatchRejectsUnknownOpcode`: `unknown_refused`
- `alias_checked`, `cancel_checked`, `request_checked`, `close_checked`: `bytes_succeed`, `bytes_refuse` with the rows
  above
-/
set_option autoImplicit false

namespace OldQueueRows
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.InsuranceModule
open Percolator.Insurance.Audit

section Queue
variable (all : InsurancePromises)
include all

theorem alias_refused :
    (∀ d : Cancel, ¬ d.Distinct → ¬ d.ok) ∧ (∀ d : CloseReceipt, ¬ d.Distinct → ¬ d.ok) ∧
    ∀ d : Request, ¬ d.Distinct → ¬ d.ok := by
  obtain ⟨-, -, -, close, request, cancel, -⟩ := all
  exact ⟨fun d twice ok => twice ((cancel.1.2 d).mp ok).2.1, fun d twice ok => twice ((close.1.2 d).mp ok).2.1,
    fun d twice ok => twice ((request.1.2 d).mp ok).1.2.2.1⟩

theorem extra_refused :
    Cancel.ExactlyThisManyAccounts ∧ CloseReceipt.ExactlyThisManyAccounts ∧ Request.ExactlyThisManyAccounts := by
  obtain ⟨-, -, -, close, request, cancel, -⟩ := all
  exact ⟨cancel.1.1, close.1.1, request.1.1⟩

theorem cancel_works (d : Cancel) (may : d.Allowed) : d.ok := by
  obtain ⟨-, -, -, -, -, cancel, -⟩ := all
  exact (cancel.1.2 d).mpr may

/-- The owner signed, the request is gone, and nothing else changes. -/
theorem cancel_does (d : Cancel) (ok : d.ok) :
    (d.receipt.before.owner = d.owner.key ∧ d.owner.signed ∧ d.receipt.before.pendingWithdrawShares ≠ 0) ∧
    d.receipt.after = { d.receipt.before with
      pendingWithdrawShares := 0, withdrawUnlockSlot := 0, exitCapPayout := 0, startSlot := d.c.slot } ∧
    d.OnlyChanges [d.receipt.key] ∧ d.receipt.OnlyDataChanges ∧ d.calls = [] := by
  obtain ⟨-, -, -, -, -, cancel, -⟩ := all
  obtain ⟨-, -, -, -, may⟩ := (cancel.1.2 d).mp ok
  obtain ⟨only, data, -, none⟩ := cancel.2.2.1 d ok
  exact ⟨may, cancel.2.1 d ok, only, data, none⟩

theorem request_works (d : Request) (may : d.Allowed) : d.ok := by
  obtain ⟨-, -, -, -, request, -⟩ := all
  exact (request.1.2 d).mpr may

/-- The owner signed for their receipt, no request was open, the shares asked for are pending, and nothing else
changes. -/
theorem request_does (d : Request) (ok : d.ok) :
    (d.receipt.before.owner = d.owner.key ∧ d.owner.signed ∧ d.receipt.before.pendingWithdrawShares = 0) ∧
    d.receipt.after.pendingWithdrawShares = d.amount ∧
    d.receipt.after.withdrawUnlockSlot.toNat = d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat ∧
    d.receipt.after.exitCapPayout.toNat = d.worth ∧ d.receipt.after.shares = d.receipt.before.shares ∧
    d.OnlyChanges [d.receipt.key] ∧ d.receipt.OnlyDataChanges ∧ d.calls = [] := by
  obtain ⟨-, -, -, -, request, -⟩ := all
  have may := (request.1.2 d).mp ok
  obtain ⟨new, slot, limit⟩ := request.2.1 d ok
  obtain ⟨only, data, -, none⟩ := request.2.2.1 d ok
  refine ⟨⟨may.1.2.2.2.2.2.2.2.1, may.1.2.2.2.1, may.2.2.2.2.2.2.2.1⟩, ?_, slot, limit, ?_, only, data, none⟩
  · rw [new]
  · rw [new]

theorem close_works (d : CloseReceipt) (may : d.Allowed) : d.ok := by
  obtain ⟨-, -, -, close, -⟩ := all
  exact (close.1.2 d).mpr may

/-- The owner signed, the receipt was empty, it is gone, and its lamports are the owner's. -/
theorem close_does (d : CloseReceipt) (ok : d.ok) :
    (d.receipt.before.owner = d.owner.key ∧ d.owner.signed ∧ d.receipt.before.shares = 0) ∧ d.receipt.Closed ∧
    d.owner.committed = { d.owner.old with lamports := d.owner.old.lamports + d.receipt.old.lamports } ∧
    d.OnlyChanges [d.receipt.key, d.owner.key] ∧ d.calls = [] := by
  obtain ⟨-, -, -, close, -⟩ := all
  obtain ⟨-, -, -, -, -, owner, signed, empty, -⟩ := (close.1.2 d).mp ok
  exact ⟨⟨owner, signed, empty⟩, close.2.1 d ok⟩

theorem unknown_refused : Program.OnlyListed := by
  obtain ⟨-, -, -, -, -, -, -, -, listed, -⟩ := all
  exact listed

end Queue

theorem refused_changes_nothing {op : UInt8} {n : Nat} (d : Attempt Percolator.InsuranceModule.dispatch op n)
    (no : ¬ d.ok) : d.after = d.c :=
  d.refused no

section Bytes
open Percolator.Verify.TypedCertifiedInsuranceModule
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- Whatever the operation: a run that succeeds is what the checked program file does. -/
theorem bytes_succeed (obs : CheckedCursorRuntimeObligations art Percolator.InsuranceModule.dispatch lowerPriv x s)
    (ok : Percolator.InsuranceModule.dispatch x.ptr s = .ok () post) : CheckedCursorMachineOutcome art x 0 post :=
  checked_cursor_refines_dispatch_ok art obs ok

/-- A run that is refused is refused by the checked program file. -/
theorem bytes_refuse {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art Percolator.InsuranceModule.dispatch lowerPriv x s)
    (refused : Percolator.InsuranceModule.dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedCursorMachineOutcome art x norm post ∧ norm ≠ 0 :=
  checked_cursor_refines_dispatch_err art obs refused

end Bytes

/-- The bundle used above is proved. -/
theorem proved : InsurancePromises := Percolator.Insurance.Proofs.insurance_promises

end OldQueueRows
