import LeanSVM.Verify.DispatchRows
import Percolator.Vault.Impl.VaultDeposit
import Percolator.Vault.Impl.VaultSetMatcher
import Percolator.Vault.Impl.VaultWithdraw
import LeanSVM.Verify.ExactAccounts

/-!
# Percolator.Vault.Impl.VaultDispatch

The program's entry: the handler of the first data byte. Only the ops listed here are served so far.
-/
set_option autoImplicit false

namespace Percolator.PercolatorVault.V3

open LeanSVM LeanSVM.Verify

/-- Op 1 names the AMM context. Op 2 deposits, Op 3 withdraws some shares and Op 10 all of them. Op 5 queues shares
    for withdrawal, Op 6 cancels the request. -/
def rows : CheckedDispatch.OpcodeRows :=
  [(1, CheckedDispatch.exactly 5 Queue.setMatcherEntry Err.invalidArgument), (2, Deposit.depositEntry),
    (3, Withdraw.withdrawEntry), (5, Queue.requestEntry), (6, Queue.cancelEntry),
    (10, Withdraw.withdrawAllEntry)]

def entry (input : Ptr) : SolanaM Unit := CheckedDispatch.dispatchRows rows Err.invalidInstructionData input

end Percolator.PercolatorVault.V3
