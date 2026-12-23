import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DispatchRows
import Percolator.InsuranceModule
set_option autoImplicit false
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.InsuranceModule.Rec
open Percolator.Core.Rec (Market)

open Request in
/-- Op 4 (`RequestWithdraw`): ask to withdraw `amount` shares once the pool's waiting time is over.
    Accounts: `pool, receipt (W), owner (S), mkt`. Ix data: `[4, amount:u64]`. More than four accounts are refused. -/
@[inline] def requestH (_ : UInt64) : Handler 1 (Fin Request.count) 9 RequestRead RequestPlan where
  targets := fun _ => receipt
  specs := [(pool, Pool.account {}), (receipt, Receipt.account { writable := true }), (owner, { signer := true }),
    (mkt, { minSize := Market.size, tag := some (0, Market.marker), errTag := PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := requestRead
  compute := requestPlan
  fields := fun _ a slot b => Receipt.set
    [.pendingWithdrawShares a.amount, .withdrawRequestSlot slot, .withdrawUnlockSlot b.unlock, .exitCapPayout b.limit]
  event := fun a slot b => ⟨EVT_INS_REQ_WITHDRAW, a.amount, b.unlock, b.limit, slot⟩

open Cancel LeanSVM.Verify.Query in
/-- Op 5 (`CancelWithdraw`): take back a queued withdrawal, if there is one. `startSlot` restarts, so that the time
    in the queue earns no rewards.
    Accounts: `receipt (W), owner (S)`. Ix data: `[5]`. More than two accounts are refused. -/
@[inline] def cancelH (_ : UInt64) : Handler 1 (Fin Cancel.count) 1 Unit Unit where
  targets := fun _ => receipt
  specs := [(receipt, Receipt.account { writable := true }), (owner, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
    check ((← Receipt.q.pendingWithdrawShares receipt) != 0) IErr.withdrawNotRequested
  compute := fun _ _ => return ()
  fields := fun _ _ slot _ => Receipt.set
    [.pendingWithdrawShares 0, .withdrawRequestSlot 0, .withdrawUnlockSlot 0, .exitCapPayout 0, .startSlot slot]
  event := fun _ slot _ => ⟨EVT_INS_CANCEL_WITHDRAW, slot, 0, 0, 0⟩

open Forfeit in
/-- Op 6 (`Forfeit`): burn all shares of a receipt while they are worth nothing, so that it can be closed.
    Accounts: `pool (W), receipt (W), owner (S), mkt`. Ix data: `[6]`. More than four accounts are refused. -/
@[inline] def forfeitH (_ : UInt64) : Handler 2 (Fin Forfeit.count) 1 ForfeitRead UInt64 where
  targets := fun i => if i = 0 then pool else receipt
  specs := [(pool, Pool.account { writable := true }), (receipt, Receipt.account { writable := true }),
    (owner, { signer := true })]
  distinct := [(pool, receipt)]
  errAlias := PErr.aliasedAccounts
  read := forfeitRead
  compute := forfeitPlan
  fields := fun i _ _ total => if i = 0 then Pool.set [.totalShares total] else
    Receipt.set [.shares 0, .minShares 0, .pendingWithdrawShares 0, .withdrawRequestSlot 0, .withdrawUnlockSlot 0,
      .exitCapPayout 0]
  event := fun a slot total => ⟨EVT_INS_FORFEIT, a.shares, total, slot, 0⟩

def requestEntryH (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly requestH LeanSVM.getClockSlot PErr.aliasedAccounts input
def cancelEntryH (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancelH LeanSVM.getClockSlot PErr.aliasedAccounts input
def forfeitEntryH (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly forfeitH LeanSVM.getClockSlot PErr.aliasedAccounts input

theorem cancelEntryH_eq : cancelEntryH = CheckedDispatch.exactly 2
    (Handler.entry cancelH LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 2 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

def rowsH : CheckedDispatch.OpcodeRows := [(4, requestEntryH), (5, cancelEntryH), (6, forfeitEntryH)]
def dispatchH (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rowsH PErr.invalidInstruction input)
theorem tableH : dispatchH = CheckedDispatch.dispatchRows rowsH PErr.invalidInstruction := rfl
end Percolator.InsuranceModule
