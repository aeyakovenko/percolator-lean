import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslGenericEntry
import Percolator.Core.Records
import Percolator.Insurance.Impl.Helpers
import Percolator.Insurance.Impl.Records

/-!
# Percolator.Insurance.Impl.RequestDsl

Op 4 `RequestWithdraw`, as one declared handler: `requestRead` checks the pool, the receipt and the market,
`requestPlan` computes the limit and the slot from which the shares can leave.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify (Query)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open Percolator.InsuranceModule.Rec
open Percolator.Core.Rec (Market)

accounts Request := pool, receipt, owner, mkt

structure RequestRead where
  amount : UInt64
  delay : UInt64
  total : UInt64
  kind : UInt8
  insurance : UInt64
  /-- Insurance cash that is lent to winners at the moment. -/
  lent : UInt64
  buffer : UInt64

structure RequestPlan where
  limit : UInt64
  unlock : UInt64

open Request LeanSVM.Verify.Query in
@[inline] def requestRead : Query (Fin 4) 9 RequestRead := do
  check (← same (Receipt.q.pool receipt) (.account pool)) IErr.poolMismatch
  check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
  check (← same (.account mkt) (Pool.q.market pool)) IErr.mktMismatch
  check (← same (.owner mkt) (Pool.q.percolatorProg pool)) IErr.progMismatch
  check ((← Market.q.marketId mkt) == (← Pool.q.marketId pool)) PErr.marketMismatch
  let delay ← Pool.q.withdrawDelaySlots pool
  check (delay > 0) PErr.invalidParams
  check ((← Receipt.q.pendingWithdrawShares receipt) == 0) IErr.withdrawAlreadyPending
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  check (amount <= (← Receipt.q.shares receipt)) PErr.insufficientFunds
  return { amount, delay
           kind := ← Pool.q.poolKind pool
           total := ← Pool.q.totalShares pool
           insurance := ← Market.q.insurance mkt
           lent := ← Market.q.insFronted mkt
           buffer := ← Market.q.buffer mkt }

open LeanSVM.Verify.Query in
/-- The limit is the shares' part of the pool's money, with what is lent, rounded down. A limit of 0 is refused.
    `satAdd`: a sum that does not fit in 64 bits must not block requests. -/
@[inline] def requestPlan (a : RequestRead) (slot : UInt64) : Scalar RequestPlan := do
  let money ← Scalar.ite (a.kind == 0) (Scalar.satAdd a.insurance a.lent) (return a.buffer)
  let limit ← Scalar.mulDiv a.amount money a.total
  Scalar.require (limit > 0) IErr.poolWipedOut
  let unlock ← Scalar.add slot a.delay
  return { limit, unlock }

open Request in
/-- Op 4 (`RequestWithdraw`): ask to withdraw `amount` shares once the pool's waiting time is over.
    Accounts: `pool, receipt (W), owner (S), mkt`. Ix data: `[4, amount:u64]`. More than four accounts are refused. -/
@[inline] def request : VerifiedHandlerEv (Fin 4) 9 RequestRead RequestPlan where
  target := receipt
  specs := [
    (pool, { owner := .program, minSize := Pool.size, tag := some (0, Pool.marker), errTag := PErr.invalidMagic }),
    (receipt, Receipt.account { writable := true }),
    (owner, { signer := true }),
    (mkt, { minSize := Market.size, tag := some (0, Market.marker), errTag := PErr.invalidMagic })]
  read := requestRead
  compute := requestPlan
  fields := fun a slot b => Receipt.set
    [.pendingWithdrawShares a.amount, .withdrawRequestSlot slot, .withdrawUnlockSlot b.unlock, .exitCapPayout b.limit]
  event := fun a slot b => some ⟨EVT_INS_REQ_WITHDRAW, a.amount, b.unlock, b.limit, slot⟩

def requestEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly request LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
