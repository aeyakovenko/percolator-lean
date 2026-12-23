import Percolator.Vault.Impl.VaultPayout
import Percolator.Vault.Impl.VaultPrice
import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.DslPdaStoredBump

/-!
# Percolator.Vault.Impl.VaultWithdraw

Op 3 takes some of a receipt's shares out. A second operation takes all of them and closes the receipt.
What is due is paid through one Core withdrawal, signed for the vault's address; a payout of nothing makes no call.
 Each active market's mark has reached its feed (`VaultPrice`).
 Nothing dispatches these entries yet.
-/
namespace Percolator.PercolatorVault.Withdraw

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue Percolator.PercolatorVault.Payout

/-- The vault's signing address: `"pvlt"`, the vault and the bump stored in its record. Account 6. -/
def authority : PdaCheck (Fin 11) where
  tag     := 0x746C7670
  seed1   := .account 0
  account := 6

structure Taking where
  stored : Stored
  last : UInt64
  cum : UInt64
  request : UInt64
  minShares : UInt64

/-- A date of a request, gone with the request. Not inlined: two choices on one condition do not certify. -/
@[noinline] def kept (pending date : UInt64) : UInt64 := if pending == 0 then 0 else date
@[noinline] def least64 (a b : UInt64) : UInt64 := if a <= b then a else b

/-- Accounts: vault, receipt, owner, destination, dex, portfolio, authority, mint, dex vault, token program, Core.
    The markets of the open positions follow. `whole`: the burn takes every share of the receipt. -/
def withdraw (len : UInt64) (whole : Bool) (amounts : Query (Fin 11) len.toNat (UInt64 × UInt64)) (now : UInt64) :
    VerifiedHandlerN 2 (Fin 11) len Taking Paid where
  targets := fun i => if i = 0 then 0 else 1
  specs := [(0, vaultSpec), (1, receiptSpec), (2, { writable := true, signer := true }),
    (5, { owner := .account 10, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
          errTag := PErr.invalidMagic })]
  distinct := [(0, 1), (1, 2)]
  errAlias := PErr.aliasedAccounts
  read := do
    exactSize 0 Price.vaultSize
    exactSize 1 PvRecOff.size
    check (← same (.field 1 PvRecOff.vault) (.account 0)) VErr.vaultMismatch
    check (← same (.field 1 PvRecOff.owner) (.account 2)) PErr.ownerMismatch
    check (← same (.account 10) (.field 0 PvOff.percProg)) VErr.progMismatch
    check (← same (.account 4) (.field 0 PvOff.dex)) PErr.dexMismatch
    check (← same (.account 5) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
    check (← same (.account 6) (.field 5 PflOff.owner)) PErr.ownerMismatch
    exactSize 5 PflOff.size
    let (burn, least) ← amounts
    let shares ← word 1 PvRecOff.shares
    -- Op 10 is the one way to take everything.
    check ((burn == shares) == whole) PErr.invalidParams
    let deposited ← word 1 PvRecOff.lastDepositSlot
    -- A close that asks for nothing is not held back by the positions; `compute` then pays nothing.
    (legs (5 : Fin 11)).allSlots fun i => do
      let on := !whole || least != 0
      let active ← (legs (5 : Fin 11)).byte i LegOff.active.toNat
      let side ← (legs (5 : Fin 11)).byte i LegOff.side.toNat
      check (deposited < now || active == 0 || side == SIDE_FLAT) VErr.lockupActive
      if on && active != 0 && side != SIDE_FLAT then
        check ((← (legs (5 : Fin 11)).word i LegOff.lastRefreshSlot.toNat) == now) PErr.stalePortfolioLeg
        check ((← (legs (5 : Fin 11)).byte i LegOff.bankruptMark.toNat) == 0) PErr.insufficientMargin
        findTrailing ((legs (5 : Fin 11)).key i LegOff.market.toNat) PErr.stalePortfolioLeg PErr.aliasedAccounts
          { owner := .account (some 10), minSize := Market.size, tag := some (MktOff.magic, MAGIC_MARKET),
            errTag := PErr.invalidMagic } do
          exactSize none Market.size
          let leg := legs (some (5 : Fin 11))
          let kSide ← word none (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          check ((← leg.word i LegOff.entryK.toNat) == kSide) PErr.stalePortfolioLeg
          let oracle ← word none MktOff.lastOracleSlot
          check ((← byte none MktOff.status) != STATUS_ACTIVE || oracle == now) PErr.oracleStale
          check (oracle != now || (← leg.byte i LegOff.postOracle.toNat) == 1) PErr.stalePortfolioLeg
          if (← byte none MktOff.status) == STATUS_ACTIVE then
            Price.reached (some 0) none now
          else
            Pure.pure ()
      else
        Pure.pure ()
    return {
      stored := {
        burn, least, shares
        pending := ← word 1 PvRecOff.pendingWithdrawShares
        cap := ← word 1 PvRecOff.exitCapPayout
        unlock := ← word 1 PvRecOff.withdrawUnlockSlot
        deposited
        total := ← word 0 PvOff.totalShares
        queued := ← word 0 PvOff.totalPendingShares
        delay := ← word 0 PvOff.withdrawDelaySlots
        lockup := ← word 0 PvOff.lockupSlots
        free := ← word 5 PflOff.capital
        locked := ← word 5 PflOff.totalLockedMm
        margin := ← word 5 PflOff.totalIm
        -- asked above, position by position
        positions := false }
      last := ← word 1 PvRecOff.lastAccrualSlot
      cum := ← word 1 PvRecOff.cumShareSlots
      request := ← word 1 PvRecOff.withdrawRequestSlot
      minShares := ← word 1 PvRecOff.minShares }
  compute := fun a slot => do
    let paid ← pay a.stored slot
    Scalar.require (a.stored.least != 0 || paid.payout == 0) VErr.minSharesNotMet
    return paid
  fields := fun i a slot b =>
    if i = 0 then
      .put PvOff.totalShares b.total <|
      .put PvOff.totalPendingShares b.queued .nil
    else
      .put PvRecOff.shares b.shares <|
      .put PvRecOff.pendingWithdrawShares b.pending <|
      .put PvRecOff.exitCapPayout b.cap <|
      .put PvRecOff.withdrawUnlockSlot (kept b.pending a.stored.unlock) <|
      .put PvRecOff.withdrawRequestSlot (kept b.pending a.request) <|
      .put PvRecOff.minShares (least64 a.minShares b.shares) <|
      .put PvRecOff.cumShareSlots (accrued a.cum a.stored.shares a.stored.pending slot a.last) <|
      .put PvRecOff.lastAccrualSlot slot .nil
  event := fun a slot b => ⟨EVT_PV_WITHDRAW, a.stored.burn, b.payout, b.shares, slot⟩

/-- Op 3 names the shares and the least payout. -/
@[inline] def someAmounts : Query (Fin 11) (17 : UInt64).toNat (UInt64 × UInt64) := do
  return (← arg 1, ← arg 9)

/-- Op 10 names only the least payout: it takes whatever the receipt holds. -/
@[inline] def allAmounts : Query (Fin 11) (9 : UInt64).toNat (UInt64 × UInt64) := do
  return (← word 1 PvRecOff.shares, ← arg 1)

/-- Core's withdrawal (Op 7) of the payout from the vault's portfolio to account 3, with the passed accounts after. -/
def coreWithdraw : BoundCpiSpecExt (Fin 11) Taking Paid :=
  { BoundCpiSpecExt.unsigned (.account 10) 10 1744 16
      (fun _ _ b => IxBytes.u8 7 (IxBytes.u64 b.payout IxBytes.nil))
      (fun _ _ _ =>
        BoundEntries.cons 4 true false <| BoundEntries.cons 5 true false <| BoundEntries.cons 6 false true <|
        BoundEntries.cons 3 true false <| BoundEntries.cons 7 false false <| BoundEntries.cons 8 true false <|
        BoundEntries.cons 9 false false BoundEntries.nil)
    with passed := some 16 }

/-- Op 3: some shares stay. -/
def withdrawEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry (authority.storedBump 0 PvOff.pdaBump) (withdraw 17 false someAmounts) coreWithdraw (fun _ _ b => b.payout != 0)
    PErr.aliasedAccounts (input := input))

/-- Every share goes, and the receipt's rent to the owner. -/
def withdrawAllEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry (authority.storedBump 0 PvOff.pdaBump) (withdraw 9 true allAmounts) 1 2 coreWithdraw
    (fun _ _ b => b.payout != 0) PErr.aliasedAccounts (input := input))

end Percolator.PercolatorVault.Withdraw
