import LeanSVM.Verify.PromiseSyntax
import Percolator.InsuranceModule
import ExitImplS
import Percolator.Insurance.Impl.Records

/-! Promises of Op 5 `CancelWithdraw`. -/

set_option autoImplicit false

namespace Percolator.Insurance.New
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule

svm_call Cancel accounts InsuranceModule.Cancel entry InsuranceModule.dispatchH opcode 5 records receipt : Rec.Receipt

/-- Who may cancel, and when: exactly two different accounts, a writable receipt of this program, its owner signed, and
    there is a request. No market, no pool, no price and no waiting time is asked for. -/
def Cancel.Allowed (d : Cancel) : Prop :=
  d.metas.length = 2 ∧ d.Distinct ∧
  IsRecord d.receipt.old d.pid Rec.Receipt.size Rec.Receipt.marker ∧ d.receipt.writable ∧
  d.receipt.before.owner = d.owner.key ∧ d.owner.signed ∧
  d.receipt.before.pendingWithdrawShares ≠ 0

/-- 1. A cancellation succeeds exactly when it is allowed. So nobody else can cancel for you, and nothing can stop you. -/
def Cancel.OnlyAndAlwaysIfAllowed : Prop := Cancel.ExactlyThisManyAccounts ∧ ∀ d : Cancel, d.ok ↔ d.Allowed

/-- 2. The request is gone, and a new one has to wait the full time again. `startSlot` becomes now: whoever cancels
    loses the reward time that was not claimed yet. Shares, pool, owner and the slot of the last deposit stay. -/
def Cancel.RequestIsGone : Prop := ∀ d : Cancel, d.ok → d.receipt.after = { d.receipt.before with
  pendingWithdrawShares := 0, withdrawRequestSlot := 0, withdrawUnlockSlot := 0, exitCapPayout := 0
  startSlot := d.c.slot }

/-- 3. Nothing else changes: no money moves, no program is called, and of the receipt only the data changes. It is still
    a receipt. Bytes of it that no field names (4 to 7) are not compared. -/
def Cancel.NothingElse : Prop := ∀ d : Cancel, d.ok →
  d.OnlyChanges [d.receipt.key] ∧ d.receipt.OnlyDataChanges ∧
  IsRecord d.receipt.new d.pid Rec.Receipt.size Rec.Receipt.marker ∧ d.calls = []

/-- 4. There is an example that works, of a receipt with shares. -/
def Cancel.Works : Prop := ∃ d : Cancel, d.ok ∧ d.receipt.before.shares ≠ 0

def Cancel.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ RequestIsGone ∧ NothingElse ∧ Works
end Percolator.Insurance.New
