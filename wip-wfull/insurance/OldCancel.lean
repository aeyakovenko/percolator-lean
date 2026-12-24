import Percolator.Insurance.Audit.InsuranceCpi
import LeanSVM.Verify.Transaction

/-! Promises of Op 5 `CancelWithdraw`. -/

namespace Percolator.Insurance.Old
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-- One attempted CancelWithdraw: any chain, program id, signers, data and called program. Accounts may repeat. Not
    covered: a cancellation that another program makes for you, and what the rest of the transaction does. -/
structure Cancel where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
  (receipt owner : TxAccMeta)
  bounds : AgaveTxBounds c [receipt, owner] sg ix
  isCancel : 0 < ix.size ∧ byteArrayRead ix 0 = 5

namespace Cancel
variable (d : Cancel)
def metas := [d.receipt, d.owner]
def ok : Prop := insCpiOkL d.c d.pid d.metas d.sg d.ix d.cpi d.linked = true
def after : Chain := runInsCpiL d.c d.pid d.metas d.sg d.ix d.cpi d.linked
def receiptAt (c : Chain) := InsReceiptView.readBytes (c.acctOrEmpty d.receipt.key).data

/-- 1. A cancellation that succeeds has exactly two accounts, so `Cancel` covers every one that a transaction makes
    directly. Data after the first byte is ignored. -/
def NothingLeftOut : Prop := ∀ c pid ms sg ix cpi linked, AgaveTxBounds c ms sg ix →
  0 < ix.size → byteArrayRead ix 0 = 5 → insCpiOkL c pid ms sg ix cpi linked = true → ms.length = 2

/-- 2. Only the owner can cancel: the owner signed, and the receipt is a receipt of this program that names them. -/
def OnlyTheOwner : Prop := ∀ d : Cancel, d.ok → d.owner.key ∈ d.sg ∧
  RecBound d.c d.pid d.receipt.key (d.receiptAt d.c).pool d.owner.key

/-- 3. There was a request. It is gone, and a new one has to wait the full time again. The receipt keeps its shares,
    its pool, its owner and the slot of its last deposit, from which a waiting time after deposits is counted.
    `startSlot` becomes now. WARNING, read in the Incentives code, not proved here: only Incentives uses it. It counts
    the time for rewards from there, so the time in the queue earns nothing, and whoever cancels loses the reward time
    that was not submitted yet. -/
def RequestIsGone : Prop := ∀ d : Cancel, d.ok → (d.receiptAt d.c).pending ≠ 0 ∧
  d.receiptAt d.after = { d.receiptAt d.c with
    pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := d.c.slot }

/-- 4. Of the receipt only the data changes, not its length. It keeps its lamports, and it has some. Padding is not
    compared. -/
def ReceiptStays : Prop := ∀ d : Cancel, d.ok →
  let old := d.c.acctOrEmpty d.receipt.key
  let new := d.after.acctOrEmpty d.receipt.key
  new = { old with data := new.data } ∧ new.data.size = old.data.size ∧ old.lamports ≠ 0

/-- 5. Every other address stays exactly as it was, whether it holds an account or not. No money moves. Only an account
    without lamports can be gone: the runtime removes it. -/
def NothingElseChanges : Prop := ∀ (d : Cancel) k, d.ok → k ≠ d.receipt.key →
  d.after.accts k = d.c.accts k ∨ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none

/-- 6. Whoever has a request can always cancel it: only their signature and their writable receipt are needed. No
    market, no pool, no price and no waiting time can stand in the way. -/
def OwnerCanAlwaysCancel : Prop := ∀ d : Cancel,
  metaIsWritable d.metas d.receipt.key = true → d.owner.key ∈ d.sg → d.receipt.key ≠ d.owner.key →
  RecBound d.c d.pid d.receipt.key (d.receiptAt d.c).pool d.owner.key →
  (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0 → (d.receiptAt d.c).pending ≠ 0 → d.ok

/-- 7. There is an example that works. -/
def Works : Prop := ∃ d : Cancel, d.ok ∧ (d.receiptAt d.c).shares ≠ 0

def Promises : Prop :=
  NothingLeftOut ∧ OnlyTheOwner ∧ RequestIsGone ∧ ReceiptStays ∧ NothingElseChanges ∧ OwnerCanAlwaysCancel ∧ Works
end Cancel
end Percolator.Insurance.Old
