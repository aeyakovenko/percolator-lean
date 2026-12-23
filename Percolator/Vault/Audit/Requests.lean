import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Math
import Percolator.Core.Records
import Percolator.Vault.Records
import Percolator.Vault.Impl.VaultDispatch

/-!
# Percolator.Vault.Audit.Requests

Queueing shares for withdrawal (Op 5) and cancelling the request (Op 6).

A request records what the shares are worth now as a cap, and a date. Until then the shares stay in the vault and earn
no rewards. Cancelling removes the request. Only the owner can do either, no money moves, no other program is called,
and only the vault's queued total and the owner's receipt change. Both succeed whenever their conditions are met.

Each sentence is about every call of the program's entry whose data starts with the op's byte and that passes at least
the accounts listed; further accounts are `passed`.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Requests

open LeanSVM LeanSVM.Math LeanSVM.Verify
open Percolator.PercolatorVault.V3 (entry)
open Percolator.Core

/-! ## The records -/

def vaultMagic : UInt32 := 0x544C5650
def receiptMagic : UInt32 := 0x524C5650
def portfolioMagic : UInt32 := 0x4F4C4650
def marketMagic : UInt32 := 0x50544B4D
/-- Shares nobody can withdraw. -/
def deadShares : Nat := 1000
def sideFlat : UInt8 := 0
def sideLong : UInt8 := 1
/-- The status of a market that trades. -/
def active : UInt8 := 0

/-! ## A position and its market -/

/-- Position `i` of a portfolio. -/
def leg (p : ByteArray) (i : Nat) : Rec.Leg :=
  Rec.Leg.readBytesAt p (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat i)

def Open (p : ByteArray) (i : Nat) : Prop := (leg p i).active ≠ 0 ∧ (leg p i).side ≠ sideFlat

/-- The index the market has booked for the side of the position. -/
def index (l : Rec.Leg) (m : Rec.Market) : UInt64 := if l.side = sideLong then m.kLong else m.kShort

/-- Position `i` is up to date: refreshed in this slot, not marked bankrupt, and its market, a market of `core` among
    the accounts passed, has its index booked in the position, a price of this slot booked too, and, if it trades,
    this slot's price. -/
def Ready (p : ByteArray) (i : Nat) (slot : UInt64) (core : Pubkey)
    (passed : List (AttemptAccount ByteArray)) : Prop :=
  let l := leg p i
  l.lastRefreshSlot = slot ∧ l.bankruptMark = 0 ∧
  ∃ a ∈ passed, a.key = l.market ∧ IsRecord a.old core Rec.Market.size marketMagic ∧
    let m := Rec.Market.readBytes a.old.data
    l.entryK = index l m ∧ (m.lastOracleSlot = slot → l.postOracle = 1) ∧
    (m.status = active → m.lastOracleSlot = slot)

/-! ## Op 5, request a withdrawal -/

accounts RequestAcc := vault, receipt, owner, portfolio, core

svm_call Request accounts RequestAcc entry entry opcode 5 records vault : Rec.Vault, receipt : Rec.Receipt,
  portfolio : Rec.Portfolio

namespace Request
variable (d : Request)

/-- The shares asked for, and the least cap the owner accepts. -/
def asked : UInt64 := byteArrayReadU64 d.ix 1
def minCap : UInt64 := byteArrayReadU64 d.ix 9

/-- The portfolio's free cash and locked margin. -/
def value : Nat := d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat

/-- What the shares asked for are worth now, rounded down. -/
def cap : Nat := d.asked.toNat * d.value / d.vault.before.totalShares.toNat

def Allowed : Prop :=
  let v := d.vault.before
  let r := d.receipt.before
  17 ≤ d.ix.size ∧ d.owner.signed ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 352 vaultMagic ∧ IsRecord d.receipt.old d.pid 152 receiptMagic ∧
  IsRecord d.portfolio.old d.core.key 976 portfolioMagic ∧ r.vault = d.vault.key ∧ r.owner = d.owner.key ∧
  v.percProg = d.core.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  0 < d.asked ∧ d.asked ≤ r.shares ∧ deadShares ≤ v.totalShares.toNat - d.asked.toNat ∧
  r.pendingWithdrawShares = 0 ∧ d.minCap.toNat ≤ d.cap ∧
  (∀ i < 8, Open d.portfolio.old.data i → Ready d.portfolio.old.data i d.c.slot d.core.key (d.passed id)) ∧
  -- The books add up, and the sums fit.
  r.shares ≤ v.totalShares ∧ v.totalPendingShares.toNat + d.asked.toNat < 2 ^ 64 ∧ d.value < 2 ^ 64 ∧
  d.c.slot.toNat + v.withdrawDelaySlots.toNat < 2 ^ 64

def OnlyIf : Prop := ∀ d : Request, d.ok → d.Allowed

def Works : Prop := ∀ d : Request, d.Distinct → d.Allowed → d.ok

/-- The request records the shares, the cap and the dates, and credits reward time to the shares that were not queued.
    The vault's queued total grows by the shares. No money moves, nothing is called, nothing else changes. -/
def Effect : Prop := ∀ d : Request, d.ok →
  let v := d.vault.before
  let v' := d.vault.after
  let r := d.receipt.before
  let r' := d.receipt.after
  r'.pendingWithdrawShares = d.asked ∧ r'.exitCapPayout.toNat = d.cap ∧ r'.withdrawRequestSlot = d.c.slot ∧
  r'.withdrawUnlockSlot.toNat = d.c.slot.toNat + v.withdrawDelaySlots.toNat ∧
  r'.cumShareSlots.toNat = min (2 ^ 64 - 1)
    (r.cumShareSlots.toNat + r.shares.toNat * (d.c.slot.toNat - r.lastAccrualSlot.toNat)) ∧
  r'.lastAccrualSlot = d.c.slot ∧
  r'.magic = r.magic ∧ r'.reserved = r.reserved ∧ r'.vault = r.vault ∧ r'.owner = r.owner ∧ r'.shares = r.shares ∧
  r'.lastDepositSlot = r.lastDepositSlot ∧ r'.startSlot = r.startSlot ∧ r'.minShares = r.minShares ∧
  v'.totalPendingShares.toNat = v.totalPendingShares.toNat + d.asked.toNat ∧
  v' = { v with totalPendingShares := v'.totalPendingShares } ∧
  d.receipt.OnlyDataChanges ∧ d.vault.OnlyDataChanges ∧
  d.calls = [] ∧ d.OnlyChanges [d.vault.key, d.receipt.key]

end Request

/-! ## Op 6, cancel the request -/

accounts CancelAcc := vault, receipt, owner

svm_call Cancel accounts CancelAcc entry entry opcode 6 records vault : Rec.Vault, receipt : Rec.Receipt

namespace Cancel
variable (d : Cancel)

/-- Also with nothing queued; it then only restarts the reward time. -/
def Allowed : Prop :=
  d.metas.length = 3 ∧ d.owner.signed ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 352 vaultMagic ∧ IsRecord d.receipt.old d.pid 152 receiptMagic ∧
  d.receipt.before.vault = d.vault.key ∧ d.receipt.before.owner = d.owner.key ∧
  -- The books add up.
  d.receipt.before.pendingWithdrawShares ≤ d.vault.before.totalPendingShares

def OnlyIf : Prop := ∀ d : Cancel, d.ok → d.Allowed

def Works : Prop := ∀ d : Cancel, d.Distinct → d.Allowed → d.ok

/-- The request, its cap and its dates are removed, the reward time is credited to the shares that were not queued and
    starts again, and the vault's queued total falls by the queued shares. No money moves, nothing is called, nothing
    else changes. -/
def Effect : Prop := ∀ d : Cancel, d.ok →
  let v := d.vault.before
  let v' := d.vault.after
  let r := d.receipt.before
  let r' := d.receipt.after
  r'.pendingWithdrawShares = 0 ∧ r'.exitCapPayout = 0 ∧ r'.withdrawRequestSlot = 0 ∧ r'.withdrawUnlockSlot = 0 ∧
  r'.startSlot = d.c.slot ∧ r'.lastAccrualSlot = d.c.slot ∧
  r'.cumShareSlots.toNat = min (2 ^ 64 - 1) (r.cumShareSlots.toNat +
    (r.shares.toNat - r.pendingWithdrawShares.toNat) * (d.c.slot.toNat - r.lastAccrualSlot.toNat)) ∧
  r'.magic = r.magic ∧ r'.reserved = r.reserved ∧ r'.vault = r.vault ∧ r'.owner = r.owner ∧ r'.shares = r.shares ∧
  r'.lastDepositSlot = r.lastDepositSlot ∧ r'.minShares = r.minShares ∧
  v'.totalPendingShares.toNat = v.totalPendingShares.toNat - r.pendingWithdrawShares.toNat ∧
  v' = { v with totalPendingShares := v'.totalPendingShares } ∧
  d.receipt.OnlyDataChanges ∧ d.vault.OnlyDataChanges ∧
  d.calls = [] ∧ d.OnlyChanges [d.vault.key, d.receipt.key]

end Cancel

end Percolator.Vault.Audit.Requests
