import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Insurance.Impl.Layout

/-!
# Percolator.Insurance.Impl.CancelDsl

Op 5 `CancelWithdraw`, as one declared handler.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify (Query)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent

accounts Cancel := receipt, owner

open Cancel LeanSVM.Verify.Query in
/-- Op 5 (`CancelWithdraw`): take back a queued withdrawal, if there is one. `startSlot` restarts, so that the time
    in the queue earns no rewards.
    Accounts: `receipt (W), owner (S)`. Ix data: `[5]`. More than two accounts are refused. -/
@[inline] def cancel : VerifiedHandlerEv (Fin 2) 1 Unit Unit where
  target := receipt
  specs := [
    (receipt, { writable := true, owner := .program, minSize := InsRecOff.size, exactSize := some InsRecOff.size,
                tag := some (InsRecOff.magic, MAGIC_INS_RECPT), errTag := PErr.invalidMagic }),
    (owner, { signer := true })]
  read := do
    check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
    check ((← word receipt InsRecOff.pendingWithdrawShares) != 0) IErr.withdrawNotRequested
  -- `return ()`, spelled out until `dsl_entry` accepts that (lean-svm#212).
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ slot _ =>
    .put InsRecOff.pendingWithdrawShares 0 <| .put InsRecOff.withdrawRequestSlot 0 <|
    .put InsRecOff.withdrawUnlockSlot 0 <| .put InsRecOff.exitCapPayout 0 <| .put InsRecOff.startSlot slot .nil
  event := fun _ slot _ => some ⟨EVT_INS_CANCEL_WITHDRAW, slot, 0, 0, 0⟩

def cancelEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancel LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
