import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.ConstructiveChainAuto

/-!
# Percolator.Vault.Proofs.VaultQueueRun

Ops 5 and 6 run on concrete accounts: a request with one open position and its market, the cancel after it, and
the refusals for a stale position and a missing market.
-/
namespace Percolator.PercolatorVault.Queue.Run

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue

private def prog : Pubkey := ⟨1, 0, 0, 0⟩
private def core : Pubkey := ⟨2, 0, 0, 0⟩
private def vault : Pubkey := ⟨3, 0, 0, 0⟩
private def receipt : Pubkey := ⟨4, 0, 0, 0⟩
private def owner : Pubkey := ⟨5, 0, 0, 0⟩
private def pfl : Pubkey := ⟨6, 0, 0, 0⟩
private def market : Pubkey := ⟨7, 0, 0, 0⟩
private def stranger : Pubkey := ⟨8, 0, 0, 0⟩

private def bytes (size : UInt64) (fields : List (UInt64 × List UInt8)) : ByteArray :=
  fields.foldl (fun b f => (f.2.zipIdx).foldl (fun b v => b.set! (f.1.toNat + v.2) v.1) b)
    ⟨Array.replicate size.toNat 0⟩

private def u64 (v : UInt64) : List UInt8 := u64ToLeBytes v
private def u32 (v : UInt32) : List UInt8 := (u64ToLeBytes v.toUInt64).take 4
private def key (k : Pubkey) : List UInt8 := u64 k.w0 ++ u64 k.w1 ++ u64 k.w2 ++ u64 k.w3

/-- A vault of 10000 shares with a delay of 5; a receipt of 2000; a portfolio worth 50000 with one long position
    refreshed in slot `refreshed`; its active market with a price of slot 100. -/
private def chain (refreshed : UInt64 := 100) : Chain :=
  let leg := PflOff.headerSize
  let acct (k o : Pubkey) (data : ByteArray) : ChainAcct := { key := k, lamports := 1, owner := o, data }
  let accounts : List ChainAcct :=
    [acct vault prog (bytes PvOff.fullSize [(PvOff.magic, u32 MAGIC_PVAULT), (PvOff.percProg, key core),
      (PvOff.vaultPortfolio, key pfl), (PvOff.totalShares, u64 10000), (PvOff.withdrawDelaySlots, u64 5)]),
    acct receipt prog (bytes PvRecOff.size [(PvRecOff.magic, u32 MAGIC_PVREC), (PvRecOff.vault, key vault),
      (PvRecOff.owner, key owner), (PvRecOff.shares, u64 2000)]),
    acct pfl core (bytes PflOff.size [(PflOff.magic, u32 MAGIC_PORTFOLIO), (PflOff.capital, u64 40000),
      (PflOff.totalLockedMm, u64 10000), (leg + LegOff.active, [1]), (leg + LegOff.side, [SIDE_LONG]),
      (leg + LegOff.lastRefreshSlot, u64 refreshed), (leg + LegOff.market, key market),
      (leg + LegOff.entryK, u64 7), (leg + LegOff.postOracle, [1])]),
    acct market core (bytes Market.size [(MktOff.magic, u32 MAGIC_MARKET), (MktOff.status, [STATUS_ACTIVE]),
      (MktOff.kLong, u64 7), (MktOff.lastOracleSlot, u64 100)])]
  { accts := fun k => accounts.find? (·.key == k)
    keysConsistent := fun k a found => by simpa using List.find?_some found
    slot := 100 }

private def requestAccounts (markets : List Pubkey) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨pfl, false⟩, ⟨core, false⟩] ++
    markets.map fun m => ⟨m, false⟩
private def cancelAccounts : List TxAccMeta := [⟨vault, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩]

/-- Ask for 1000 shares, at least 5000. -/
private def requestIx : ByteArray := ⟨(([5] : List UInt8) ++ u64 1000 ++ u64 5000).toArray⟩

/-- The error of a run, `none` if it succeeded. -/
private def error (c : Chain) (markets : List Pubkey) (sg : List Pubkey := [owner]) : Option UInt64 :=
  match requestEntry ACC_MEM_LO (serializeTx c (requestAccounts markets) sg requestIx prog) with
  | .ok _ _ => none
  | .err e _ => some e

private def requested : Chain :=
  executeChainTxn chain prog (fun p s => requestEntry p s) (requestAccounts [market]) [owner] requestIx
private def cancelled : Chain :=
  executeChainTxn requested prog (fun p s => cancelEntry p s) cancelAccounts [owner] ⟨#[6]⟩

private def cancelError (accounts : List TxAccMeta) : Option UInt64 :=
  match cancelEntry ACC_MEM_LO (serializeTx requested accounts [owner] ⟨#[6]⟩ prog) with
  | .ok _ _ => none
  | .err e _ => some e

private def word (c : Chain) (k : Pubkey) (off : UInt64) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty k).data off.toNat

/-! The request succeeds: 1000 shares queued, cap 5000, due in slot 105. -/
#guard error chain [market] = none
#guard word requested receipt PvRecOff.pendingWithdrawShares = 1000
#guard word requested receipt PvRecOff.exitCapPayout = 5000
#guard word requested receipt PvRecOff.withdrawUnlockSlot = 105
#guard word requested vault PvOff.totalPendingShares = 1000

/-! Cancel undoes the queue and restarts the reward time. -/
#guard word cancelled receipt PvRecOff.pendingWithdrawShares = 0
#guard word cancelled receipt PvRecOff.exitCapPayout = 0
#guard word cancelled receipt PvRecOff.startSlot = 100
#guard word cancelled vault PvOff.totalPendingShares = 0

/-! Refusals. -/
#guard error chain [] = some PErr.stalePortfolioLeg
#guard error (chain 99) [market] = some PErr.stalePortfolioLeg
#guard error chain [market] [] = some Err.missingRequiredSignature
#guard error requested [market] = some VErr.withdrawAlreadyPending
#guard cancelError cancelAccounts = none
#guard cancelError (cancelAccounts ++ [⟨market, false⟩]) = some Err.invalidArgument

/-! The best attacks: a stranger signs for themselves and names your receipt, to queue your shares or to cancel
    your request. -/
private def asStranger (accounts : List TxAccMeta) : List TxAccMeta :=
  accounts.map fun m => if m.key == owner then ⟨stranger, false⟩ else m
#guard (match requestEntry ACC_MEM_LO (serializeTx chain (asStranger (requestAccounts [market])) [stranger]
    requestIx prog) with
  | .ok _ _ => none
  | .err e _ => some e) = some PErr.ownerMismatch
#guard (match cancelEntry ACC_MEM_LO (serializeTx requested (asStranger cancelAccounts) [stranger] ⟨#[6]⟩ prog) with
  | .ok _ _ => none
  | .err e _ => some e) = some PErr.ownerMismatch

end Percolator.PercolatorVault.Queue.Run
