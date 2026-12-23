import Percolator.Vault.Impl.VaultQueue
import Percolator.Matchers.Impl.OracleAmmBase
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslBoundCpiExt

/-!
# Percolator.Vault.Impl.VaultPause

Op 7 Pause. Accounts: vault, portfolio, authority, matcher program, matcher context, then the markets of the open
positions. Writes the slot into the vault and tells the vault's AMM to stop. Nothing dispatches to it yet.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.VerifiedHandler (AccountSpec)
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher

structure Pause where
  pending : UInt64
  total : UInt64
  free : UInt64
  locked : UInt64
  margin : UInt64
  /-- A liquidation AMM's `paused` byte is 1: it never quotes, so it is not called. -/
  liquidation : Bool
  /-- Bump of the vault's authority, which signs the call to the AMM. -/
  bump : UInt8

def pauseSpecs : List (Fin 5 × AccountSpec (Fin 5)) :=
  [(0, vaultSpec),
    (1, { minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO), errTag := PErr.invalidMagic }),
    (4, { writable := true, owner := .account 3, minSize := AmmOff.size,
          tag := some (AmmOff.magic, MAGIC_MRET) })]

/-- The portfolio is the vault's and its authority is account 2; the matcher and its context are the ones they
    name. -/
@[inline] def ownAmm {l : Nat} : Query (Fin 5) l Unit := do
  exactSize 0 PvOff.size
  check (← same (.owner 1) (.field 0 PvOff.percProg)) VErr.progMismatch
  check (← same (.account 1) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
  exactSize 1 PflOff.size
  check (← same (.field 1 PflOff.owner) (.account 2)) VErr.pflMismatch
  check (← same (.account 3) (.field 0 PvOff.allowedMatcherProg)) VErr.progMismatch
  check (← same (.account 4) (.field 1 PflOff.matcherCtx)) VErr.pflMismatch
  exactSize 4 AmmOff.size

/-- A market of Core, looked up among the accounts after the fifth. Its owner is checked against the vault's. -/
def positionMarketSpec : AccountSpec (Option (Fin 5)) :=
  { minSize := Market.size, tag := some (MktOff.magic, MAGIC_MARKET), errTag := PErr.invalidMagic }

/-- Position `i` of the portfolio holds nothing unbooked of one sign: with `gains`, no gain of a market that is not
    resolved; otherwise no loss. A market books by moving its index K; a position is booked at the K it records. -/
@[inline] def booked {l : Nat} (gains : Bool) (i : Fin 8) : Query (Fin 5) l Unit := do
  let active ← (legs (1 : Fin 5)).byte i LegOff.active.toNat
  let side ← (legs (1 : Fin 5)).byte i LegOff.side.toNat
  if active != 0 && side != SIDE_FLAT then
    findTrailing ((legs 1).key i LegOff.market.toNat) PErr.stalePortfolioLeg PErr.aliasedAccounts
      positionMarketSpec do
      check (← same (.owner none) (.field (some 0) PvOff.percProg)) VErr.progMismatch
      requireLamports none
      exactSize none Market.size
      let k ← word none (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      let entry ← (legs (some (1 : Fin 5))).word i LegOff.entryK.toNat
      let resolved := (← byte none MktOff.status) == STATUS_RESOLVED
      check (if gains then resolved || k <= entry else entry <= k) PErr.stalePortfolioLeg
  else
    Pure.pure ()

def pauseRead : Query (Fin 5) 1 Pause := do
  ownAmm
  let pending ← word 0 PvOff.totalPendingShares
  check (pending != 0) PErr.insufficientFunds
  check ((← word 0 PvOff.ammExitEpoch) == 0) VErr.capExceeded
  (legs (1 : Fin 5)).allSlots (booked true)
  let total ← word 0 PvOff.totalShares
  let free ← word 1 PflOff.capital
  let locked ← word 1 PflOff.totalLockedMm
  let margin ← word 1 PflOff.totalIm
  let paused ← byte 4 AmmOff.paused
  let bump ← byte 0 PvOff.pdaBump
  return ⟨pending, total, free, locked, margin, paused == 1, bump⟩

/-- The queued shares, at their value now, are more than the free cash, or paying them would leave margin above a
    fifth of the remaining equity. Slot 0 is refused: a 0 in the vault means "not paused". -/
def pauseCompute (a : Pause) (slot : UInt64) : Scalar Unit := do
  Scalar.require (slot != 0) PErr.insufficientFunds
  let value ← Scalar.add a.free a.locked
  let queued ← Scalar.mulDiv a.pending value a.total
  let rest ← Scalar.sub value queued
  Scalar.require (a.free < queued || rest / 5 < a.margin) PErr.insufficientFunds

/-- Stop quoting: the AMM's Op 3, signed by the vault's authority. -/
def stopCall : BoundCpiSpecExt (Fin 5) Pause Unit :=
  .signed (.field 0 PvOff.allowedMatcherProg) 3 256 16
    (fun _ _ _ => IxBytes.u8 3 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 4 true false
      (BoundEntries.cons 1 false false (BoundEntries.cons 2 false true BoundEntries.nil)))
    (fun a _ _ => { tag := TAG_PV_AUTH, seed1 := some (.account 0), bump := a.bump })

def pause (_now : UInt64) : Handler 1 (Fin 5) 1 Pause Unit where
  targets := fun _ => 0
  specs := pauseSpecs
  errAlias := PErr.aliasedAccounts
  read := pauseRead
  compute := pauseCompute
  fields := fun _ _ slot _ => Writes.put PvOff.ammExitEpoch slot Writes.nil
  event := fun a slot _ => ⟨7, a.pending, slot, 0, 0⟩
  after := fun a slot b p => if !a.liquidation then stopCall.toAfter a slot b p else Pure.pure ()

def pauseEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry pause getClockSlot PErr.aliasedAccounts input

end Percolator.PercolatorVault.Queue
