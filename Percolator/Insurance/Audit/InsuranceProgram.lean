import LeanSVM.Verify.TransactionStepFacts
import Percolator.InsuranceModule

/-!
# The Insurance program: an instruction it does not list is refused

Each operation has its own file with its own statements; this one is about the table of `InsuranceModule.dispatch` as a
whole.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Audit.Program
open LeanSVM LeanSVM.Verify Percolator

/-- The first bytes the program accepts today: `InitPool` and `Withdraw` have one for each kind of pool (0 and 7, 2 and
8), then `Deposit` 1, `CloseReceipt` 3, `Request` 4, `Cancel` 5 and `Forfeit` 6. -/
def opcodes : List UInt8 := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- A call that succeeds has instruction data, and its first byte is in the list. So an empty instruction and any
other first byte are refused, whatever the accounts and the signers are. -/
def OnlyListed : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran InsuranceModule.dispatch c ms sg ix pid c' →
    0 < ix.size ∧ byteArrayRead ix 0 ∈ opcodes

end Percolator.Insurance.Audit.Program
