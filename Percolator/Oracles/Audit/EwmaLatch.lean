import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.EwmaOracle

/-!
# Percolator.Oracles.Audit.EwmaLatch

What no later transaction can undo.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaLatch

open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle

/-- The account at `key` is an oracle of the program `pid` that has left the live state, with `price`
as its settle price. -/
def Latched (pid key : Pubkey) (price : UInt64) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = EwoOff.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data EwoOff.magic.toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead a.data EwoOff.state.toNat ≠ STATE_LIVE ∧
    byteArrayReadU64 a.data EwoOff.settledPrice.toNat = price

/-- **A settle price is final.** Once an oracle has left the live state, no history changes its
settle price or makes it live again: not cranks, not further settlements, not other programs, not
the passing of time. Accounts that run out of lamports may vanish at any point of the history.

The history here has no `InitEwmaOracle` (first data byte 0) of this program; that instruction
refuses an account that already is an oracle, which is not yet part of this statement. -/
def SettlePriceIsFinal : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (price : UInt64),
    HistoryPath (EntryStep d) c history c' →
    (∀ e ∈ history, e.Allowed fun _ _ ix => byteArrayRead ix 0 ≠ 0) →
    Latched d.progId key price c → Latched d.progId key price c'

end Percolator.Oracles.Audit.EwmaLatch
