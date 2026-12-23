import Percolator.Vault.Audit.Requests

/-! Op 2, deposit: proposed text. One predicate for a new receipt (the program's account, first word zero, which signs
once) and for one with nothing queued. The price is the stored value per share; a deposit is taken only while every open
position is booked and none holds a gain not yet paid to the portfolio, so that value is all there is. -/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Deposits

open LeanSVM LeanSVM.Math LeanSVM.Verify
open Percolator.PercolatorVault.V3 (entry)
open Percolator.Core
open Percolator.Vault.Audit.Requests

/-- NOT DEFINED YET: the mark of the market has reached what its feed said when looked at, in this slot. It needs the
    oracle adapter's record on main. -/
opaque MarkReached (passed : List (AttemptAccount ByteArray)) (slot : UInt64) (market : Rec.Market) : Prop

/-- Up to date in the sense of Request, the mark of a trading market has reached the feed, and no gain is unpaid. -/
def Booked (p : ByteArray) (i : Nat) (slot : UInt64) (core : Pubkey)
    (passed : List (AttemptAccount ByteArray)) : Prop :=
  Ready p i slot core passed ∧ (leg p i).posPnl = 0 ∧
  ∀ a ∈ passed, a.key = (leg p i).market →
    let m := Rec.Market.readBytes a.old.data
    m.status = active → MarkReached passed slot m

accounts DepositAcc := vault, receipt, owner, source, dex, portfolio, mint, dexVault, token, core

svm_call Deposit accounts DepositAcc entry entry opcode 2 records vault : Rec.Vault, receipt : Rec.Receipt,
  portfolio : Rec.Portfolio

namespace Deposit
variable (d : Deposit)

/-- What is paid in, and the fewest shares the owner accepts for it. -/
def amount : UInt64 := byteArrayReadU64 d.ix 1
def least : UInt64 := byteArrayReadU64 d.ix 9

def value : Nat := d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat

/-- The shares the receipt gets. The first deposit leaves `deadShares` of its own to nobody. -/
def minted : Nat :=
  if d.vault.before.totalShares = 0 then d.amount.toNat - deadShares
  else d.amount.toNat * d.vault.before.totalShares.toNat / d.value

/-- The receipt is not one yet: it signs for itself. -/
def Fresh : Prop := d.receipt.before.magic = 0 ∧ d.receipt.signed

/-- The receipt is the owner's, of this vault, with nothing queued. -/
def Held : Prop :=
  d.receipt.before.magic = receiptMagic ∧ d.receipt.before.vault = d.vault.key ∧
  d.receipt.before.owner = d.owner.key ∧ d.receipt.before.pendingWithdrawShares = 0

def Allowed : Prop :=
  let v := d.vault.before
  let p := d.portfolio.old.data
  17 ≤ d.ix.size ∧ d.owner.signed ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 320 vaultMagic ∧ IsRecord d.portfolio.old d.core.key 976 portfolioMagic ∧
  v.percProg = d.core.key ∧ v.dex = d.dex.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  -- The vault's AMM is named already (Op 1 names it once), so a depositor knows who prices the trades (NEW).
  d.portfolio.before.matcherCtx ≠ default ∧
  d.receipt.old.owner = d.pid ∧ d.receipt.old.data.size = 152 ∧ d.receipt.old.lamports ≠ 0 ∧ (d.Fresh ∨ d.Held) ∧
  -- A paused vault takes no deposit (NEW; today's code takes it).
  v.ammExitEpoch = 0 ∧
  0 < d.amount ∧
  (∀ i < 8, Open p i → Booked p i d.c.slot d.core.key (d.passed id)) ∧
  -- No position, open or closed, holds a gain not yet paid to the portfolio (a claim not yet collected).
  (∀ i < 8, legByte p i 0 ≠ 0 → (leg p i).posPnl = 0) ∧
  (v.depositCap = 0 ∨ d.value + d.amount.toNat ≤ v.depositCap.toNat) ∧
  -- The first deposit is at least the vault's minimum and more than the dead shares. A later one needs a value: a
  -- vault whose value is 0 takes no deposit.
  (v.totalShares = 0 → v.minDeposit ≤ d.amount ∧ deadShares < d.amount.toNat) ∧
  (v.totalShares ≠ 0 → 0 < d.value) ∧ 0 < d.minted ∧ d.least.toNat ≤ d.minted ∧
  d.value + d.amount.toNat < 2 ^ 64 ∧ v.totalShares.toNat + d.minted < 2 ^ 64

def OnlyIf : Prop := ∀ d : Deposit, d.ok → d.Allowed

/-- NOT DEFINED YET: Core and the token program accept the one call. -/
opaque CoreAccepts (d : Deposit) : Prop

def Works : Prop := ∀ d : Deposit, CoreAccepts d → d.Distinct → d.Allowed → d.ok

/-- The money goes from the owner's token account into Core, booked to the vault's portfolio, by one call of Core's
    deposit (its operation 6), with the owner's signature. -/
def PaysIntoCore : Prop := ∀ d : Deposit, d.ok → ∃ made, d.calls = [made] ∧
  made.Is d.core.key
    [(d.dex.key, true, false), (d.portfolio.key, true, false), (d.owner.key, false, true),
     (d.source.key, true, false), (d.mint.key, false, false), (d.dexVault.key, true, false),
     (d.token.key, false, false)]
    (6 :: u64ToLeBytes d.amount)

/-- Those in the vault lose no value per share, and the newcomer pays at most one share more than the shares are
    worth. -/
def FairPrice : Prop := ∀ d : Deposit, d.ok → d.vault.before.totalShares ≠ 0 →
  d.value * (d.vault.before.totalShares.toNat + d.minted) ≤
    (d.value + d.amount.toNat) * d.vault.before.totalShares.toNat ∧
  d.amount.toNat * d.vault.before.totalShares.toNat < (d.minted + 1) * d.value

/-- The receipt gets the shares; its lockup and reward time start again. The vault's total grows by them, the first
    time also by the dead shares and by the cash that was there. -/
def Books : Prop := ∀ d : Deposit, d.ok →
  let v := d.vault.before
  let v' := d.vault.after
  let r := d.receipt.before
  let r' := d.receipt.after
  let had : Nat := if r.magic = 0 then 0 else r.shares.toNat
  r'.magic = receiptMagic ∧ r'.vault = d.vault.key ∧ r'.owner = d.owner.key ∧
  r'.shares.toNat = had + d.minted ∧ r'.lastDepositSlot = d.c.slot ∧ r'.startSlot = d.c.slot ∧
  r'.lastAccrualSlot = d.c.slot ∧
  r'.minShares.toNat = (if had = 0 then had + d.minted else min r.minShares.toNat (had + d.minted)) ∧
  r'.cumShareSlots.toNat = (if r.magic = 0 then 0 else
    min (2 ^ 64 - 1) (r.cumShareSlots.toNat + r.shares.toNat * (d.c.slot.toNat - r.lastAccrualSlot.toNat))) ∧
  -- A new receipt starts empty, whatever its bytes were; a held one keeps its request fields.
  r'.reserved = (if r.magic = 0 then 0 else r.reserved) ∧
  r'.pendingWithdrawShares = (if r.magic = 0 then 0 else r.pendingWithdrawShares) ∧
  r'.withdrawUnlockSlot = (if r.magic = 0 then 0 else r.withdrawUnlockSlot) ∧
  r'.withdrawRequestSlot = (if r.magic = 0 then 0 else r.withdrawRequestSlot) ∧
  r'.exitCapPayout = (if r.magic = 0 then 0 else r.exitCapPayout) ∧
  v'.totalShares.toNat = (if v.totalShares = 0 then d.value + d.amount.toNat else v.totalShares.toNat + d.minted) ∧
  v'.totalDeposited.toNat = min (2 ^ 64 - 1) (v.totalDeposited.toNat + d.amount.toNat) ∧
  v' = { v with totalShares := v'.totalShares, totalDeposited := v'.totalDeposited } ∧
  d.receipt.OnlyDataChanges ∧ d.vault.OnlyDataChanges ∧
  d.OnlyChanges [d.vault.key, d.receipt.key, d.source.key, d.dex.key, d.portfolio.key, d.dexVault.key]

def Effect : Prop := PaysIntoCore ∧ FairPrice ∧ Books

end Deposit
end Percolator.Vault.Audit.Deposits
