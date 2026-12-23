import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslMultiWrite
import Percolator.Core.Records
import Percolator.Insurance.Impl.Records
import Percolator.Insurance.Impl.Helpers

/-!
# Percolator.Insurance.Impl.ForfeitDsl

Op 6 `Forfeit`, as one declared handler: give up shares that are worth nothing.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify (Query)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.InsuranceModule.Rec
open Percolator.Core.Rec (Market)

accounts Forfeit := pool, receipt, owner, mkt

structure ForfeitRead where
  shares : UInt64
  total : UInt64
  /-- The money behind the pool as `RequestWithdraw` counts it, with what is lent. 0 when the pool's market is gone. -/
  money : UInt64

open Forfeit LeanSVM.Verify.Query in
@[inline] def forfeitRead : Query (Fin 4) 1 ForfeitRead := do
  check (← same (Receipt.q.pool receipt) (.account pool)) IErr.poolMismatch
  check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
  check (← same (.account mkt) (Pool.q.market pool)) IErr.mktMismatch
  let shares ← Receipt.q.shares receipt
  let total ← Pool.q.totalShares pool
  check (shares > 0) PErr.insufficientFunds
  check (shares <= total) PErr.nonzeroState
  let kind ← Pool.q.poolKind pool
  let money ← branch ((← same (.owner mkt) (Pool.q.percolatorProg pool)) && (← size mkt) >= Market.size)
    (do
      branch ((← tag mkt 0) == Market.marker &&
          (← Market.q.marketId mkt) == (← Pool.q.marketId pool))
        (branch (kind == 0) (do satAdd (← Market.q.insurance mkt) (← Market.q.insFronted mkt))
          (Market.q.buffer mkt))
        (Pure.pure 0))
    (Pure.pure 0)
  return { shares, total, money }

open LeanSVM.Verify.Query in
/-- The shares' part of the money must be 0, rounded down as `RequestWithdraw` does it. Returns the pool's new total. -/
@[inline] def forfeitPlan (a : ForfeitRead) (_ : UInt64) : Scalar UInt64 := do
  let worth ← Scalar.mulDiv a.shares a.money a.total
  Scalar.require (worth == 0) IErr.sharesWorthSomething
  Scalar.sub a.total a.shares

open Forfeit in
/-- Op 6 (`Forfeit`): burn all shares of a receipt while they are worth nothing, so that it can be closed.
    Accounts: `pool (W), receipt (W), owner (S), mkt`. Ix data: `[6]`. More than four accounts are refused. -/
@[inline] def forfeit : VerifiedHandlerNEv 2 (Fin 4) 1 ForfeitRead UInt64 :=
  .mk2 pool receipt [
    (pool, { writable := true, owner := .program, minSize := Pool.size, tag := some (0, Pool.marker),
             errTag := PErr.invalidMagic }),
    (receipt, Receipt.account { writable := true }),
    (owner, { signer := true })]
    [(pool, receipt)] forfeitRead forfeitPlan
    (fun _ _ total => Pool.set [.totalShares total])
    (fun _ _ _ => Receipt.set [.shares 0, .minShares 0, .pendingWithdrawShares 0, .withdrawRequestSlot 0,
      .withdrawUnlockSlot 0, .exitCapPayout 0])
    (fun a slot total => some ⟨EVT_INS_FORFEIT, a.shares, total, slot, 0⟩)

def forfeitEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly forfeit LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
