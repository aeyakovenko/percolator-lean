import Percolator.Vault.Impl.Layout
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.QueryTrailingDecode
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry

/-!
# Percolator.Vault.Impl.VaultQueue

Op 5 queues a withdrawal and Op 6 cancels it. They move no money and call no program.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.VerifiedHandler (VerifiedHandler2 AccountSpec guardedRead checkSpecs checkDistinct)
open LeanSVM.Verify.DslPubkeyQuery (readKey)
open Percolator Percolator.PercolatorVault

def vaultSpec {ι : Type} : AccountSpec ι :=
  { writable := true, owner := .program, minSize := PvOff.size,
    tag := some (PvOff.magic, MAGIC_PVAULT), errTag := PErr.invalidMagic }

def receiptSpec {ι : Type} : AccountSpec ι :=
  { writable := true, owner := .program, minSize := PvRecOff.size,
    tag := some (PvRecOff.magic, MAGIC_PVREC), errTag := PErr.invalidMagic }

/-- A vault and a receipt of it that belongs to the signer. Accounts 0, 1, 2 of both operations. -/
@[inline] def ownReceipt {ι : Type} {l : Nat} (vault receipt owner : ι) : Query ι l Unit := do
  check ((← size vault) == PvOff.size) Err.invalidAccountData
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  check (← same (.field receipt PvRecOff.owner) (.account owner)) PErr.ownerMismatch

/-- Share-slots earned up to now: queued shares earn nothing. -/
@[inline] def accrued (cum shares pending slot last : UInt64) : UInt64 :=
  satAdd64 cum (satMul64 (if shares >= pending then shares - pending else 0)
    (if slot > last then slot - last else 0))

/-! ## Op 5 RequestWithdraw -/

def marketSpec : AccountSpec (Option (Fin 5)) :=
  { owner := .account (some 4), minSize := Market.size, tag := some (MktOff.magic, MAGIC_MARKET),
    errTag := PErr.invalidMagic }

/-- The eight positions of the portfolio `acct`. -/
@[inline] def legs {ι : Type} (acct : ι) : SlotTable ι :=
  .mk' acct PflOff.headerSize.toNat PflOff.legStride.toNat 8

/-- An open position was refreshed in this slot against its market, and an active market has this slot's
    price. The market is looked up among the accounts after the fifth. -/
@[inline] def freshLeg {l : Nat} (now : UInt64) (i : Fin 8) : Query (Fin 5) l Unit := do
  let active ← (legs (3 : Fin 5)).byte i LegOff.active.toNat
  let side ← (legs (3 : Fin 5)).byte i LegOff.side.toNat
  if active != 0 && side != SIDE_FLAT then
    check ((← (legs (3 : Fin 5)).word i LegOff.lastRefreshSlot.toNat) == now) PErr.stalePortfolioLeg
    check ((← (legs (3 : Fin 5)).byte i LegOff.bankruptMark.toNat) == 0) PErr.insufficientMargin
    findTrailing ((legs 3).key i LegOff.market.toNat) PErr.stalePortfolioLeg PErr.aliasedAccounts
      marketSpec do
      check ((← size none) == Market.size) Err.invalidAccountData
      let leg := legs (some (3 : Fin 5))
      let kSide ← word none (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      check ((← leg.word i LegOff.entryK.toNat) == kSide) PErr.stalePortfolioLeg
      let oracle ← word none MktOff.lastOracleSlot
      check ((← byte none MktOff.status) != STATUS_ACTIVE || oracle == now) PErr.oracleStale
      check (oracle != now || (← leg.byte i LegOff.postOracle.toNat) == 1) PErr.stalePortfolioLeg
  else
    Pure.pure ()

structure Request where
  asked : UInt64
  minCap : UInt64
  shares : UInt64
  total : UInt64
  delay : UInt64
  pending : UInt64
  queued : UInt64
  last : UInt64
  cum : UInt64
  free : UInt64
  locked : UInt64

structure Queued where
  unlock : UInt64
  cap : UInt64
  queued : UInt64
  cum : UInt64

/-- `now` is the clock slot, read before the accounts. Accounts: vault, receipt, owner, portfolio, core. -/
def request (now : UInt64) : VerifiedHandler2 (Fin 5) 17 Request Queued where
  first := 0
  second := 1
  specs := [(0, vaultSpec), (1, receiptSpec), (2, { signer := true }),
    (3, { owner := .account 4, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
          errTag := PErr.invalidMagic })]
  distinct := [(0, 1)]
  errAlias := PErr.aliasedAccounts
  read := do
    ownReceipt 0 1 2
    check (← same (.account 4) (.field 0 PvOff.percProg)) VErr.progMismatch
    check (← same (.account 3) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
    check ((← size 3) == PflOff.size) Err.invalidAccountData
    let asked ← arg 1
    let minCap ← arg 9
    let shares ← word 1 PvRecOff.shares
    let total ← word 0 PvOff.totalShares
    check (asked > 0 && asked <= shares && shares <= total && total - asked >= DEAD_PV_SHARES)
      PErr.insufficientFunds
    let pending ← word 1 PvRecOff.pendingWithdrawShares
    check (pending == 0) VErr.withdrawAlreadyPending
    (legs (3 : Fin 5)).allSlots (freshLeg now)
    let delay ← word 0 PvOff.withdrawDelaySlots
    let queued ← word 0 PvOff.totalPendingShares
    let last ← word 1 PvRecOff.lastAccrualSlot
    let cum ← word 1 PvRecOff.cumShareSlots
    let free ← word 3 PflOff.capital
    let locked ← word 3 PflOff.totalLockedMm
    return ⟨asked, minCap, shares, total, delay, pending, queued, last, cum, free, locked⟩
  compute := fun a slot => do
    let unlock ← Scalar.add slot a.delay
    let value ← Scalar.add a.free a.locked
    let cap ← Scalar.mulDiv a.asked value a.total
    Scalar.require (cap >= a.minCap) VErr.minSharesNotMet
    let queued ← Scalar.add a.queued a.asked
    return ⟨unlock, cap, queued, accrued a.cum a.shares a.pending slot a.last⟩
  fields₁ := fun _ _ b => .put PvOff.totalPendingShares b.queued .nil
  fields₂ := fun a slot b =>
    .put PvRecOff.cumShareSlots b.cum <|
    .put PvRecOff.lastAccrualSlot slot <|
    .put PvRecOff.pendingWithdrawShares a.asked <|
    .put PvRecOff.withdrawRequestSlot slot <|
    .put PvRecOff.withdrawUnlockSlot b.unlock <|
    .put PvRecOff.exitCapPayout b.cap .nil
  event := fun a slot b => ⟨EVT_PV_REQ_WITHDRAW, a.asked, b.unlock, b.cap, slot⟩

/-! ## Op 6 CancelWithdraw -/

structure Cancel where
  pending : UInt64
  queued : UInt64
  shares : UInt64
  last : UInt64
  cum : UInt64

/-- Accounts: vault, receipt, owner. -/
def cancel : VerifiedHandler2 (Fin 3) 1 Cancel (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, vaultSpec), (1, receiptSpec), (2, { signer := true })]
  distinct := [(0, 1)]
  errAlias := PErr.aliasedAccounts
  read := do
    ownReceipt 0 1 2
    let pending ← word 1 PvRecOff.pendingWithdrawShares
    let queued ← word 0 PvOff.totalPendingShares
    let shares ← word 1 PvRecOff.shares
    let last ← word 1 PvRecOff.lastAccrualSlot
    let cum ← word 1 PvRecOff.cumShareSlots
    return ⟨pending, queued, shares, last, cum⟩
  compute := fun a slot => do
    let queued ← Scalar.sub a.queued a.pending
    return (queued, accrued a.cum a.shares a.pending slot a.last)
  fields₁ := fun _ _ b => .put PvOff.totalPendingShares b.1 .nil
  fields₂ := fun _ slot b =>
    .put PvRecOff.cumShareSlots b.2 <|
    .put PvRecOff.lastAccrualSlot slot <|
    .put PvRecOff.pendingWithdrawShares 0 <|
    .put PvRecOff.withdrawRequestSlot 0 <|
    .put PvRecOff.withdrawUnlockSlot 0 <|
    .put PvRecOff.exitCapPayout 0 <|
    .put PvRecOff.startSlot slot .nil
  event := fun a slot b => ⟨EVT_PV_CANCEL_WITHDRAW, a.pending, b.1, slot, 0⟩

/-! ## Entries -/

/-- Markets of the open positions follow the five declared accounts. -/
def requestEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [request, freshLeg, legs, marketSpec, vaultSpec, receiptSpec, ownReceipt, accrued,
    withPrefixTrailing, findTrailing, withTrailing, Cursor.extend, VerifiedHandler2.run, VerifiedHandler2.toUpdate2,
    guardedRead, checkSpecs, checkDistinct, Query.Update2.run, AccountSpec.check, Writes.put, Writes.nil,
    SlotTable.allSlots, SlotTable.foldSlots, foldList]
    (withPrefixTrailing 5 input PErr.aliasedAccounts fun cur => do
      let now ← getClockSlot
      (request now).run (Pure.pure now) cur)

def cancelEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry cancel getClockSlot PErr.aliasedAccounts input

end Percolator.PercolatorVault.Queue
