import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionStepFacts
import Percolator.Reward.Audit.ClaimQuote
import Percolator.Reward.Audit.Collect
import Percolator.Reward.Audit.InitReward
import Percolator.Reward.Audit.SettleEpoch
import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Audit.SubmitBid

/-!
# The reward program has no other operations

Each operation has its own file with its own statements; these two are about the program as a whole.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.Program
open LeanSVM LeanSVM.Verify

/-- The first bytes the program accepts today: `InitReward`, `StartEpoch`, `SubmitBid`, `SettleEpoch`, `ClaimQuote`,
    `Collect`. -/
def opcodes : List UInt8 := [0, 1, 2, 3, 4, 5]

/-- A call that succeeds has instruction data, and its first byte is in the list. So an empty instruction and any
other first byte are refused, whatever the accounts and the signers are. -/
def OnlyListed : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran Percolator.Reward.Handlers.dispatch c ms sg ix pid c' →
  0 < ix.size ∧ byteArrayRead ix 0 ∈ opcodes

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt Percolator.Reward.Handlers.dispatch op n) (dep : Deployment) (c : Chain) (entry : TxEntry)
    (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- Every call of the program in a history that succeeds is one of the six operations, with all the accounts that it
takes. So the sentences about them say everything that the program can do. No data, another first byte or too few
accounts are refused. -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
  (data : ByteArray) (calls : List CpiCall), dep.entrypoint = Percolator.Reward.Handlers.dispatch →
  EntryStep dep c (.ours ms signers data calls) c' →
  let entry : TxEntry := .ours ms signers data calls
  (∃ d : InitReward.Call, Ran d dep c entry c') ∨ (∃ d : StartEpoch.Call, Ran d dep c entry c') ∨
  (∃ d : SubmitBid.Call, Ran d dep c entry c') ∨ (∃ d : SettleEpoch.Call, Ran d dep c entry c') ∨
  (∃ d : ClaimQuote.Call, Ran d dep c entry c') ∨ (∃ d : Collect.Call, Ran d dep c entry c')

end Percolator.Reward.Audit.Program
