import Percolator.Vault.Audit.Requests
import Percolator.Vault.Impl.VaultWithdraw

/-! Withdraw, proposed text for the two operations of `Impl/VaultWithdraw`: some shares (opcode 3), or every share of
the receipt, which is then closed (opcode 10). TO ADD: the mark rule (`Impl/VaultPrice`).

OPEN for the Vault swap, NOT PROVED: in every reachable state, if an active market has a price other than 0 and its
price slot is s, its adapter wrote
that price in slot s, and the feed publication it used was then not older than the adapter's maxFeedAge and not wider
than maxConfBps. PRICE SENTENCE (to write) carries the hypothesis of wrepro's uniqueness sentence, visibly: lean-svm's
PdaTargetSeedUnique for the market's oracleAuth with the seeds of the adapter that has it ("Assumes that nobody finds
other seeds with the same hash for this address"). Both of wrepro's sentences come with InitAdapter's dispatch.

DEPENDS on the Core version whose CreateMarket leaves markPrice at 0 (wpin). -/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Withdraws

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.PercolatorVault.Withdraw (withdrawEntry withdrawAllEntry)
open Percolator.Core
open Percolator.Vault.Audit.Requests

def authoritySeeds (vault : Pubkey) : List UInt8 := [0x70, 0x76, 0x6c, 0x74] ++ pubkeyToBytes vault

accounts WithdrawAcc := vault, receipt, owner, dest, dex, portfolio, authority, mint, dexVault, token, core

/- One call of either operation: `whole` takes every share and closes the receipt. -/
svm_call Call (whole : Bool) accounts WithdrawAcc entry (if whole then withdrawAllEntry else withdrawEntry)
  opcode (if whole then 10 else 3) records vault : Rec.Vault, receipt : Rec.Receipt, portfolio : Rec.Portfolio

namespace Call
variable {whole : Bool} (d : Call whole)

/-- The shares to burn and the least payout the owner accepts. -/
def burn : UInt64 := if whole then d.receipt.before.shares else byteArrayReadU64 d.ix 1
def least : UInt64 := byteArrayReadU64 d.ix (if whole then 1 else 9)

/-- What the shares are worth together: the portfolio's free cash and locked margin. -/
def value : Nat := d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat

/-- The queued shares the burn uses up. -/
def taken : Nat := min d.burn.toNat d.receipt.before.pendingWithdrawShares.toNat

/-- What is paid: the shares' part; on a delayed vault no more than that part of the request's cap. -/
def payout : Nat :=
  let r := d.receipt.before
  let part := d.burn.toNat * d.value / d.vault.before.totalShares.toNat
  if d.vault.before.withdrawDelaySlots = 0 then part
  else min part (d.burn.toNat * r.exitCapPayout.toNat / r.pendingWithdrawShares.toNat)

def capUsed : Nat :=
  let r := d.receipt.before
  if r.pendingWithdrawShares = 0 then 0 else d.taken * r.exitCapPayout.toNat / r.pendingWithdrawShares.toNat

def HasPositions : Prop := ∃ i < 8, Open d.portfolio.old.data i

/-- The accounts are the ones of this vault and this receipt. -/
def Addressed : Prop :=
  (if whole then 9 else 17) ≤ d.ix.size ∧ d.owner.signed ∧ d.owner.writable ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 320 vaultMagic ∧ IsRecord d.receipt.old d.pid 152 receiptMagic ∧
  IsRecord d.portfolio.old d.core.key 976 portfolioMagic ∧
  d.receipt.before.vault = d.vault.key ∧ d.receipt.before.owner = d.owner.key ∧
  d.vault.before.percProg = d.core.key ∧ d.vault.before.dex = d.dex.key ∧
  d.vault.before.vaultPortfolio = d.portfolio.key ∧ d.portfolio.before.owner = d.authority.key ∧
  IsProgramAddress (authoritySeeds d.vault.key) d.vault.before.pdaBump d.pid d.authority.key

/-- Rules of both operations. -/
def Rules : Prop :=
  let v := d.vault.before
  let r := d.receipt.before
  d.Addressed ∧
  0 < d.burn ∧ d.burn ≤ r.shares ∧ deadShares ≤ v.totalShares.toNat - d.burn.toNat ∧
  r.lastDepositSlot.toNat + v.lockupSlots.toNat ≤ d.c.slot.toNat ∧
  (d.HasPositions → r.lastDepositSlot < d.c.slot) ∧
  (v.withdrawDelaySlots ≠ 0 → d.burn ≤ r.pendingWithdrawShares ∧ r.withdrawUnlockSlot ≤ d.c.slot) ∧
  d.payout ≤ d.portfolio.before.capital.toNat ∧ d.least.toNat ≤ d.payout ∧
  (d.payout ≠ 0 → d.portfolio.before.totalIm.toNat * 5 ≤ d.value - d.payout ∧
    (∀ i < 8, Open d.portfolio.old.data i → Ready d.portfolio.old.data i d.c.slot d.core.key (d.passed id)) ∧
    -- Core's call takes at most 16 further accounts.
    (d.passed id).length ≤ 16) ∧
  -- The books add up, and the sum fits.
  r.shares ≤ v.totalShares ∧ d.taken ≤ v.totalPendingShares.toNat ∧ d.value < 2 ^ 64

/-- Some shares stay, and the owner asks for at least one unit. Or all go: asking for nothing is then allowed, and
    succeeds only if nothing is paid. -/
def Allowed : Prop :=
  d.Rules ∧
  if whole then (d.least = 0 → d.payout = 0) ∧
    -- The rent fits on the owner (ASSUMED of all SOL; the program refuses otherwise).
    d.owner.old.lamports.toNat + d.receipt.old.lamports.toNat < 2 ^ 64
  else d.burn ≠ d.receipt.before.shares ∧ 0 < d.least

def OnlyIf : Prop := ∀ (whole : Bool) (d : Call whole), d.ok → d.Allowed

/-- NOT DEFINED YET: Core accepts the one call (to be read off the works theorem). -/
opaque CoreAccepts {whole : Bool} (d : Call whole) : Prop

def Works : Prop := ∀ (whole : Bool) (d : Call whole), (0 < d.payout → CoreAccepts d) → d.Distinct → d.Allowed → d.ok

/-- Exactly what is due leaves, through one call: Core's withdraw (operation 7), signed for the vault's address, to the
    account named, with the passed accounts. A withdrawal that pays nothing makes no call. -/
def PaysThroughCore : Prop := ∀ (whole : Bool) (d : Call whole), d.ok →
  (d.payout = 0 → d.calls = []) ∧
  (0 < d.payout → ∃ made, d.calls = [made] ∧ made.Is d.core.key
    ([(d.dex.key, true, false), (d.portfolio.key, true, false), (d.authority.key, false, true),
      (d.dest.key, true, false), (d.mint.key, false, false), (d.dexVault.key, true, false),
      (d.token.key, false, false)] ++ (d.passed id).map fun a => (a.key, false, false))
    (7 :: u64ToLeBytes (UInt64.ofNat d.payout)))

/-- The burnt shares leave the vault, the queued ones among them the queue. Nothing else of the vault changes. -/
def Books : Prop := ∀ (whole : Bool) (d : Call whole), d.ok →
  let v := d.vault.before
  let v' := d.vault.after
  v'.totalShares.toNat = v.totalShares.toNat - d.burn.toNat ∧
  v'.totalPendingShares.toNat = v.totalPendingShares.toNat - d.taken ∧
  v' = { v with totalShares := v'.totalShares, totalPendingShares := v'.totalPendingShares } ∧
  d.vault.OnlyDataChanges

/-- Shares, queue and cap go down, an emptied request is cleared, the earned share-slots are added up. -/
def ReceiptKeeps : Prop := ∀ d : Call false, d.ok →
  let r := d.receipt.before
  let r' := d.receipt.after
  r'.shares.toNat = r.shares.toNat - d.burn.toNat ∧
  r'.pendingWithdrawShares.toNat = r.pendingWithdrawShares.toNat - d.taken ∧
  r'.exitCapPayout.toNat = r.exitCapPayout.toNat - d.capUsed ∧
  r'.withdrawUnlockSlot = (if r'.pendingWithdrawShares = 0 then 0 else r.withdrawUnlockSlot) ∧
  r'.withdrawRequestSlot = (if r'.pendingWithdrawShares = 0 then 0 else r.withdrawRequestSlot) ∧
  r'.minShares = (if r.minShares ≤ r'.shares then r.minShares else r'.shares) ∧
  r'.cumShareSlots.toNat = min (2 ^ 64 - 1) (r.cumShareSlots.toNat +
    (r.shares.toNat - r.pendingWithdrawShares.toNat) * (d.c.slot.toNat - r.lastAccrualSlot.toNat)) ∧
  r'.lastAccrualSlot = d.c.slot ∧
  r' = { r with shares := r'.shares, pendingWithdrawShares := r'.pendingWithdrawShares,
                exitCapPayout := r'.exitCapPayout, withdrawUnlockSlot := r'.withdrawUnlockSlot,
                withdrawRequestSlot := r'.withdrawRequestSlot, minShares := r'.minShares,
                cumShareSlots := r'.cumShareSlots, lastAccrualSlot := r'.lastAccrualSlot } ∧
  d.receipt.OnlyDataChanges ∧ d.owner.new = d.owner.old

/-- All shares gone: the receipt is closed and its rent goes to the owner. -/
def ReceiptCloses : Prop := ∀ d : Call true, d.ok →
  d.receipt.Closed ∧ d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.receipt.old.lamports.toNat ∧
  d.owner.new = { d.owner.old with lamports := d.owner.new.lamports }

/-- No account but these changes (the portfolio and Core's and the token's accounts change by the call). -/
def NothingElse : Prop := ∀ (whole : Bool) (d : Call whole), d.ok →
  let ours := [d.vault.key, d.receipt.key] ++ if whole then [d.owner.key] else []
  (d.payout = 0 → d.OnlyChanges ours) ∧
  d.OnlyChanges (ours ++ [d.dex.key, d.portfolio.key, d.dest.key, d.dexVault.key])

/-- It takes at most its shares' part: the value per remaining share does not fall. -/
def StayersKeep : Prop := ∀ (whole : Bool) (d : Call whole), d.ok →
  d.value * d.vault.after.totalShares.toNat ≤ (d.value - d.payout) * d.vault.before.totalShares.toNat

def Effect : Prop := PaysThroughCore ∧ Books ∧ ReceiptKeeps ∧ ReceiptCloses ∧ NothingElse ∧ StayersKeep

end Call
end Percolator.Vault.Audit.Withdraws
