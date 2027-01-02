import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionStepFacts
import Percolator.BufferPools.Audit.BufferPoolsClose
import Percolator.BufferPools.Audit.BufferPoolsDeposit
import Percolator.BufferPools.Audit.BufferPoolsForfeit
import Percolator.BufferPools.Audit.BufferPoolsHistory
import Percolator.BufferPools.Audit.BufferPoolsInitPool
import Percolator.BufferPools.Audit.BufferPoolsRequest
import Percolator.BufferPools.Audit.BufferPoolsWithdraw
import Percolator.BufferPools.Audit.ShareValue

/-!
# All promises of the BufferPools program

One list for each operation, that there is no other operation, what holds over any history, and when the value of a
share can fall.

From these it follows that no receipt earns in the Incentives program for time before its shares were there: every
instruction that adds shares, or that makes requested shares earn again, starts `startSlot` anew
(`nobody_earns_earlier` in `Proofs/EarningPromises.lean`).
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify

/-- The first bytes the program accepts today: `InitPool` and `Withdraw` have one for each kind of pool (0 and 7, 2 and
    8), then `Deposit` 1, `CloseReceipt` 3, `Request` 4, `Cancel` 5 and `Forfeit` 6. -/
def opcodes : List UInt8 := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- A call that succeeds has instruction data, and its first byte is in the list. So an empty instruction and any other
    first byte are refused, whatever the accounts and the signers are. -/
def OnlyListed : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran BufferPoolsModule.dispatch c ms sg ix pid c' →
    0 < ix.size ∧ byteArrayRead ix 0 ∈ opcodes

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt BufferPoolsModule.dispatch op n) (dep : Deployment) (c : Chain) (entry : TxEntry)
    (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- Every call of the program in a history that succeeds is one of the operations on these pages, with all the accounts that it
takes. So the sentences about them say everything that the program can do. No data, another first byte or too few
accounts are refused. -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
  (data : ByteArray) (calls : List CpiCall), dep.entrypoint = BufferPoolsModule.dispatch →
  EntryStep dep c (.ours ms signers data calls) c' →
  let entry : TxEntry := .ours ms signers data calls
  (∃ kind, ∃ d : InitPoolCall kind, Ran d dep c entry c') ∨ (∃ d : Deposit, Ran d dep c entry c') ∨
  (∃ kind, ∃ d : Withdraw kind, Ran d dep c entry c') ∨ (∃ d : CloseReceipt, Ran d dep c entry c') ∨
  (∃ d : Request, Ran d dep c entry c') ∨ (∃ d : Cancel, Ran d dep c entry c') ∨
  (∃ d : Forfeit, Ran d dep c entry c')

def BufferPoolsPromises : Prop :=
  InitPoolCall.Promises ∧ Deposit.Promises ∧ Withdraw.Promises ∧ CloseReceipt.Promises ∧ Request.Promises ∧
  Cancel.Promises ∧ Forfeit.Promises ∧ OnlyListed ∧ EveryCallIsDescribed ∧ HistoryPromises ∧
  ShareValue.Promises

end Percolator.BufferPools.Audit
