import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Insurance.Impl.Records

/-!
# Percolator.Insurance.Impl.CancelDsl

Op 5 `CancelWithdraw`, as one declared handler.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify (Query)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open Percolator.InsuranceModule.Rec

accounts Cancel := receipt, owner

open Cancel LeanSVM.Verify.Query in
/-- Op 5 (`CancelWithdraw`): take back a queued withdrawal, if there is one. `startSlot` restarts, so that the time
    in the queue earns no rewards.
    Accounts: `receipt (W), owner (S)`. Ix data: `[5]`. More than two accounts are refused. -/
@[inline] def cancel : VerifiedHandlerEv (Fin 2) 1 Unit Unit where
  target := receipt
  specs := [(receipt, Receipt.account { writable := true }), (owner, { signer := true })]
  read := do
    check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
    check ((← Receipt.q.pendingWithdrawShares receipt) != 0) IErr.withdrawNotRequested
  compute := fun _ _ => return ()
  fields := fun _ slot _ => Receipt.set
    [.pendingWithdrawShares 0, .withdrawRequestSlot 0, .withdrawUnlockSlot 0, .exitCapPayout 0, .startSlot slot]
  event := fun _ slot _ => some ⟨EVT_INS_CANCEL_WITHDRAW, slot, 0, 0, 0⟩

def cancelEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancel LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
