import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslMultiWrite
import Percolator.Insurance.Impl.Helpers

/-!
# Percolator.Insurance.Impl.ForfeitDsl

Op 6 `Forfeit`, as one declared handler: give up shares that are worth nothing.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify (Query)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

accounts Forfeit := pool, receipt, owner, mkt

structure ForfeitRead where
  shares : UInt64
  total : UInt64
  /-- The money behind the pool as `RequestWithdraw` counts it, with what is lent. 0 when the pool's market is gone. -/
  money : UInt64

open Forfeit LeanSVM.Verify.Query in
@[inline] def forfeitRead : Query (Fin 4) 1 ForfeitRead := do
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  let shares ← word receipt InsRecOff.shares
  let total ← word pool InsPoolOff.totalShares
  check (shares > 0) PErr.insufficientFunds
  check (shares <= total) PErr.nonzeroState
  let kind ← byte pool InsPoolOff.poolKind
  let money ← branch ((← same (.owner mkt) (.field pool InsPoolOff.percolatorProg)) && (← size mkt) >= MktOff.size)
    (do
      branch ((← tag mkt MktOff.magic) == MAGIC_MARKET &&
          (← word mkt MktOff.marketId) == (← word pool InsPoolOff.marketId))
        (branch (kind == 0) (do satAdd (← word mkt MktOff.insurance) (← word mkt MktOff.insFronted))
          (word mkt MktOff.buffer))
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
    (pool, { writable := true, owner := .program, minSize := InsPoolOff.size,
             tag := some (InsPoolOff.magic, MAGIC_INS_POOL), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := InsRecOff.size, exactSize := some InsRecOff.size,
                tag := some (InsRecOff.magic, MAGIC_INS_RECPT), errTag := PErr.invalidMagic }),
    (owner, { signer := true })]
    [(pool, receipt)] forfeitRead forfeitPlan
    (fun _ _ total => .put InsPoolOff.totalShares total .nil)
    (fun _ _ _ =>
      .put InsRecOff.shares 0 <| .put InsRecOff.minShares 0 <| .put InsRecOff.pendingWithdrawShares 0 <|
      .put InsRecOff.withdrawRequestSlot 0 <| .put InsRecOff.withdrawUnlockSlot 0 <|
      .put InsRecOff.exitCapPayout 0 .nil)
    (fun a slot total => some ⟨EVT_INS_FORFEIT, a.shares, total, slot, 0⟩)

def forfeitEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly forfeit LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
