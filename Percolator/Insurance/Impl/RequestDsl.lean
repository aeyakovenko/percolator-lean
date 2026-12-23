import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslGenericEntry
import Percolator.Insurance.Impl.Helpers

/-!
# Percolator.Insurance.Impl.RequestDsl

Op 4 `RequestWithdraw`, as one declared handler: `requestRead` checks the pool, the receipt and the market,
`requestPlan` computes the limit and the slot from which the shares can leave.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify (Query)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent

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
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  check (← same (.owner mkt) (.field pool InsPoolOff.percolatorProg)) IErr.progMismatch
  check ((← word mkt MktOff.marketId) == (← word pool InsPoolOff.marketId)) PErr.marketMismatch
  let delay ← word pool InsPoolOff.withdrawDelaySlots
  check (delay > 0) PErr.invalidParams
  check ((← word receipt InsRecOff.pendingWithdrawShares) == 0) IErr.withdrawAlreadyPending
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  check (amount <= (← word receipt InsRecOff.shares)) PErr.insufficientFunds
  return { amount, delay
           kind := ← byte pool InsPoolOff.poolKind
           total := ← word pool InsPoolOff.totalShares
           insurance := ← word mkt MktOff.insurance
           lent := ← word mkt MktOff.insFronted
           buffer := ← word mkt MktOff.buffer }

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
    (pool, { owner := .program, minSize := InsPoolOff.size,
             tag := some (InsPoolOff.magic, MAGIC_INS_POOL), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := InsRecOff.size, exactSize := some InsRecOff.size,
                tag := some (InsRecOff.magic, MAGIC_INS_RECPT), errTag := PErr.invalidMagic }),
    (owner, { signer := true }),
    (mkt, { minSize := MktOff.size, tag := some (MktOff.magic, MAGIC_MARKET), errTag := PErr.invalidMagic })]
  read := requestRead
  compute := requestPlan
  fields := fun a slot b =>
    .put InsRecOff.pendingWithdrawShares a.amount <| .put InsRecOff.withdrawRequestSlot slot <|
    .put InsRecOff.withdrawUnlockSlot b.unlock <| .put InsRecOff.exitCapPayout b.limit .nil
  event := fun a slot b => some ⟨EVT_INS_REQ_WITHDRAW, a.amount, b.unlock, b.limit, slot⟩

def requestEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly request LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
