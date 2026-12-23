import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.TransactionStepCpi

/-!
# Percolator.Vault.Audit.Queue

What queueing shares for withdrawal (Op 5) and cancelling the request (Op 6) promise the owner and everyone else.

A withdraw request records what the shares are worth now as a cap, and a date. Until then the shares stay in the
vault and earn no rewards. Cancelling removes the request. Only the owner can do either, no money moves, no other
program is called, and no record other than the vault's queued total and the owner's receipt changes. Both succeed
whenever their conditions are met (`RequestWorks`, `CancelWorks`).
-/
namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue (requestEntry cancelEntry)

/-- One successful run of the operation `entry`: any chain, program id, accounts, signers and data. `after` is the
    chain the run left and `calls` the calls it made. Accounts may be passed twice. -/
structure Done (entry : Ptr → SolanaM Unit) where
  (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (after : Chain)
  (calls : List CpiCall)
  bounds : AgaveTxBounds c metas sg ix
  ran : RanCalling entry c metas sg ix pid after calls

/-- The key of the account at position `i`. -/
def Done.key {entry : Ptr → SolanaM Unit} (a : Done entry) (i : Nat) : Pubkey := (a.metas.getD i ⟨default, false⟩).key

def word (c : Chain) (k : Pubkey) (off : UInt64) : UInt64 := byteArrayReadU64 (c.acctOrEmpty k).data off.toNat
def keyAt (c : Chain) (k : Pubkey) (off : UInt64) : Pubkey := byteArrayReadPubkey (c.acctOrEmpty k).data off.toNat
def tagAt (c : Chain) (k : Pubkey) (off : UInt64) : UInt32 := byteArrayReadU32 (c.acctOrEmpty k).data off.toNat

/-- The account is owned by `owner`, has exactly `size` bytes and carries the mark `magic`. -/
def Record (c : Chain) (owner k : Pubkey) (size magicOff : UInt64) (magic : UInt32) : Prop :=
  (c.acctOrEmpty k).owner = owner ∧ (c.acctOrEmpty k).data.size = size.toNat ∧ tagAt c k magicOff = magic

def IsVault (c : Chain) (pid k : Pubkey) : Prop := Record c pid k PvOff.fullSize PvOff.magic MAGIC_PVAULT
def IsReceipt (c : Chain) (pid k : Pubkey) : Prop := Record c pid k PvRecOff.size PvRecOff.magic MAGIC_PVREC

/-- `portfolio` is the one the vault was created with, held by the Core program the vault names. -/
def IsVaultPortfolio (c : Chain) (vault core portfolio : Pubkey) : Prop :=
  core = keyAt c vault PvOff.percProg ∧ portfolio = keyAt c vault PvOff.vaultPortfolio ∧
  Record c core portfolio PflOff.size PflOff.magic MAGIC_PORTFOLIO

/-- What the shares asked for are worth now: their part of the portfolio's free cash and locked margin. -/
def capNow (c : Chain) (vault portfolio : Pubkey) (asked : UInt64) : Nat :=
  asked.toNat * ((word c portfolio PflOff.capital).toNat + (word c portfolio PflOff.totalLockedMm).toNat) /
    (word c vault PvOff.totalShares).toNat

/-! ## Op 5, request. Accounts: vault, receipt, owner, portfolio, core, markets.
    Data: tag, shares, the least cap the owner accepts. -/
abbrev Request := Done requestEntry

def Request.asked (q : Request) : UInt64 := byteArrayReadU64 q.ix 1
def Request.minCap (q : Request) : UInt64 := byteArrayReadU64 q.ix 9
def Request.cap (q : Request) : Nat := capNow q.c (q.key 0) (q.key 3) q.asked

/-- 1. Only you can queue your shares, a positive number of shares you have, and only if nothing is queued yet.
    To change a request you cancel it and ask again. -/
def OnlyYouRequest : Prop := ∀ q : Request,
  IsVault q.c q.pid (q.key 0) ∧ IsReceipt q.c q.pid (q.key 1) ∧
  IsVaultPortfolio q.c (q.key 0) (q.key 4) (q.key 3) ∧
  q.key 2 ∈ q.sg ∧ keyAt q.c (q.key 1) PvRecOff.owner = q.key 2 ∧ keyAt q.c (q.key 1) PvRecOff.vault = q.key 0 ∧
  word q.c (q.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
  0 < q.asked ∧ q.asked ≤ word q.c (q.key 1) PvRecOff.shares

/-- 2. The request records what the shares are worth now as your cap, never less than the least you named, and
    when it is due. -/
def RequestRecords : Prop := ∀ q : Request,
  q.minCap.toNat ≤ q.cap ∧
  word q.after (q.key 1) PvRecOff.pendingWithdrawShares = q.asked ∧
  (word q.after (q.key 1) PvRecOff.exitCapPayout).toNat = q.cap ∧
  (word q.after (q.key 1) PvRecOff.withdrawUnlockSlot).toNat =
    q.c.slot.toNat + (word q.c (q.key 0) PvOff.withdrawDelaySlots).toNat

def byteAt (c : Chain) (k : Pubkey) (off : UInt64) : UInt8 := byteArrayRead (c.acctOrEmpty k).data off.toNat

/-- Where the word `off` of the portfolio's position `i` starts. -/
def positionAt (i : Nat) (off : UInt64) : UInt64 := PflOff.headerSize + PflOff.legStride * UInt64.ofNat i + off

/-- 3. You can queue only on an up-to-date portfolio: every open position was refreshed in this slot and is not marked
    bankrupt, and the market of each, if it is active, has this slot's price. So the cap is what the shares are worth
    now. -/
def RequestOnlyUpToDate : Prop := ∀ q : Request, ∀ i < 8,
  let field := fun off => positionAt i off
  byteAt q.c (q.key 3) (field LegOff.active) ≠ 0 → byteAt q.c (q.key 3) (field LegOff.side) ≠ SIDE_FLAT →
  let market := keyAt q.c (q.key 3) (field LegOff.market)
  word q.c (q.key 3) (field LegOff.lastRefreshSlot) = q.c.slot ∧ byteAt q.c (q.key 3) (field LegOff.bankruptMark) = 0 ∧
  Record q.c (q.key 4) market Market.size MktOff.magic MAGIC_MARKET ∧
  (byteAt q.c market MktOff.status = STATUS_ACTIVE → word q.c market MktOff.lastOracleSlot = q.c.slot)

/-- What `freshLeg` asks of position `i` of the portfolio, the market accounts passed being `passed`: if it is open, it
    was refreshed in this slot against the market's current funding and price move, it is not marked bankrupt, and its
    market is one of those passed, and has this slot's price if it is active. -/
def PositionReady (c : Chain) (core portfolio : Pubkey) (passed : List Pubkey) (i : Nat) : Prop :=
  let field := fun off => positionAt i off
  let market := keyAt c portfolio (field LegOff.market)
  let side := byteAt c portfolio (field LegOff.side)
  byteAt c portfolio (field LegOff.active) ≠ 0 → side ≠ SIDE_FLAT →
    word c portfolio (field LegOff.lastRefreshSlot) = c.slot ∧ byteAt c portfolio (field LegOff.bankruptMark) = 0 ∧
    market ∈ passed ∧ Record c core market Market.size MktOff.magic MAGIC_MARKET ∧
    (c.acctOrEmpty market).lamports ≠ 0 ∧
    word c portfolio (field LegOff.entryK) = word c market (if side = SIDE_LONG then MktOff.kLong else MktOff.kShort) ∧
    (byteAt c market MktOff.status = STATUS_ACTIVE → word c market MktOff.lastOracleSlot = c.slot) ∧
    (word c market MktOff.lastOracleSlot ≠ c.slot ∨ byteAt c portfolio (field LegOff.postOracle) = 1)

/-- 3b. You can always queue shares you have, on an up-to-date portfolio, as long as the vault keeps its dead shares
    (`DEAD_PV_SHARES`, which nobody can withdraw) and no sum overflows. Pass each market of an open position once,
    after the five accounts. -/
def RequestWorks : Prop := ∀ (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray), LocalTxSetup c metas sg ix pid →
  let key := fun i => (metas.getD i ⟨default, false⟩).key
  let asked := byteArrayReadU64 ix 1
  let shares := word c (key 1) PvRecOff.shares
  let total := word c (key 0) PvOff.totalShares
  5 ≤ metas.length → (∀ m ∈ metas.take 2, m.isWritable = true) → 17 ≤ ix.size → key 2 ∈ sg →
  IsVault c pid (key 0) → IsReceipt c pid (key 1) → IsVaultPortfolio c (key 0) (key 4) (key 3) →
  (c.acctOrEmpty (key 0)).lamports ≠ 0 → (c.acctOrEmpty (key 1)).lamports ≠ 0 →
  (c.acctOrEmpty (key 3)).lamports ≠ 0 →
  keyAt c (key 1) PvRecOff.owner = key 2 → keyAt c (key 1) PvRecOff.vault = key 0 →
  word c (key 1) PvRecOff.pendingWithdrawShares = 0 →
  0 < asked → asked ≤ shares → shares ≤ total → DEAD_PV_SHARES.toNat ≤ total.toNat - asked.toNat →
  (word c (key 3) PflOff.capital).toNat + (word c (key 3) PflOff.totalLockedMm).toNat < 2 ^ 64 →
  capNow c (key 0) (key 3) asked < 2 ^ 64 → (byteArrayReadU64 ix 9).toNat ≤ capNow c (key 0) (key 3) asked →
  c.slot.toNat + (word c (key 0) PvOff.withdrawDelaySlots).toNat < 2 ^ 64 →
  (word c (key 0) PvOff.totalPendingShares).toNat + asked.toNat < 2 ^ 64 →
  (∀ i < 8, PositionReady c (key 4) (key 3) ((metas.drop 5).map (·.key)) i) →
  ∃ after, RanCalling requestEntry c metas sg ix pid after []

/-! ## Op 6, cancel. Accounts: vault, receipt, owner. -/
abbrev Cancel := Done cancelEntry

/-- 4. Only you can cancel your request. -/
def OnlyYouCancel : Prop := ∀ x : Cancel,
  IsVault x.c x.pid (x.key 0) ∧ IsReceipt x.c x.pid (x.key 1) ∧
  x.key 2 ∈ x.sg ∧ keyAt x.c (x.key 1) PvRecOff.owner = x.key 2 ∧ keyAt x.c (x.key 1) PvRecOff.vault = x.key 0

/-- 5. Cancelling removes the request, its cap and its dates, and your reward time starts again. -/
def CancelClears : Prop := ∀ x : Cancel,
  word x.after (x.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
  word x.after (x.key 1) PvRecOff.exitCapPayout = 0 ∧
  word x.after (x.key 1) PvRecOff.withdrawRequestSlot = 0 ∧
  word x.after (x.key 1) PvRecOff.withdrawUnlockSlot = 0 ∧
  word x.after (x.key 1) PvRecOff.startSlot = x.c.slot

/-- 5b. A cancel with nothing queued is allowed (`CancelWorks`, whose last premise then holds by itself). It leaves
    the vault's queued total as it was and restarts your reward time. -/
def CancelWithNothingQueued : Prop := ∀ x : Cancel, word x.c (x.key 1) PvRecOff.pendingWithdrawShares = 0 →
  word x.after (x.key 0) PvOff.totalPendingShares = word x.c (x.key 0) PvOff.totalPendingShares ∧
  word x.after (x.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
  word x.after (x.key 1) PvRecOff.startSlot = x.c.slot

/-- 6. You can always cancel, paused or not. `LocalTxSetup` is what a transaction can carry: bounded sizes and
    different accounts. The last premise, that the vault's queued total includes your queue, is true of every
    receipt if the vault's books add up; that they always do is a promise about all histories (`lean-svm#390`), not
    stated here. -/
def CancelWorks : Prop := ∀ (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray), LocalTxSetup c metas sg ix pid →
  let key := fun i => (metas.getD i ⟨default, false⟩).key
  metas.length = 3 → (∀ m ∈ metas.take 2, m.isWritable = true) → 0 < ix.size →
  key 2 ∈ sg → IsVault c pid (key 0) → IsReceipt c pid (key 1) →
  (c.acctOrEmpty (key 0)).lamports ≠ 0 → (c.acctOrEmpty (key 1)).lamports ≠ 0 →
  keyAt c (key 1) PvRecOff.owner = key 2 → keyAt c (key 1) PvRecOff.vault = key 0 →
  word c (key 1) PvRecOff.pendingWithdrawShares ≤ word c (key 0) PvOff.totalPendingShares →
  ∃ after, RanCalling cancelEntry c metas sg ix pid after []

/-! ## Both -/

/-- E. Queued shares earn no rewards: request and cancel credit the time since the last credit to the shares that
    were not queued, and to no others. -/
def QueuedSharesEarnNothing : Prop := ∀ (entry : Ptr → SolanaM Unit), entry = requestEntry ∨ entry = cancelEntry →
  ∀ a : Done entry,
  (word a.after (a.key 1) PvRecOff.cumShareSlots).toNat = min (2 ^ 64 - 1)
    ((word a.c (a.key 1) PvRecOff.cumShareSlots).toNat +
      ((word a.c (a.key 1) PvRecOff.shares).toNat - (word a.c (a.key 1) PvRecOff.pendingWithdrawShares).toNat) *
        (a.c.slot.toNat - (word a.c (a.key 1) PvRecOff.lastAccrualSlot).toNat)) ∧
  word a.after (a.key 1) PvRecOff.lastAccrualSlot = a.c.slot

/-- The word at `off` overlaps none of the words that start at `written`. -/
def Apart (off : UInt64) (written : List UInt64) : Prop :=
  ∀ w ∈ written, off.toNat + 8 ≤ w.toNat ∨ w.toNat + 8 ≤ off.toNat

def requestWords : List UInt64 :=
  [PvRecOff.cumShareSlots, PvRecOff.lastAccrualSlot, PvRecOff.pendingWithdrawShares, PvRecOff.withdrawRequestSlot,
    PvRecOff.withdrawUnlockSlot, PvRecOff.exitCapPayout]

/-- A request changes no word of your receipt but these: not your shares, the owner, the least shares or the start of
    your reward time. -/
def RequestWritesOnly : Prop := ∀ q : Request, ∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
  Apart off requestWords → word q.after (q.key 1) off = word q.c (q.key 1) off

/-- A cancel writes the same words and the start of your reward time, and no other. -/
def CancelWritesOnly : Prop := ∀ x : Cancel, ∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
  Apart off (PvRecOff.startSlot :: requestWords) → word x.after (x.key 1) off = word x.c (x.key 1) off

/-- AB. Nothing else changes. No other program is called, of the vault only the queued total is written, no money
    moves and no account other than the vault and your receipt changes. The queued total moves by exactly what your
    queue moves. -/
def NothingElseChanges : Prop := ∀ (entry : Ptr → SolanaM Unit), entry = requestEntry ∨ entry = cancelEntry →
  ∀ a : Done entry, a.calls = [] ∧
  (∀ k, k ≠ a.key 0 → k ≠ a.key 1 → a.after.acctOrEmpty k = a.c.acctOrEmpty k) ∧
  (∀ off : UInt64, off.toNat + 8 ≤ PvOff.fullSize.toNat → off.toNat + 8 ≤ PvOff.totalPendingShares.toNat ∨
      PvOff.totalPendingShares.toNat + 8 ≤ off.toNat →
    word a.after (a.key 0) off = word a.c (a.key 0) off) ∧
  (∀ k, (a.after.acctOrEmpty k).lamports = (a.c.acctOrEmpty k).lamports ∧
    (a.after.acctOrEmpty k).owner = (a.c.acctOrEmpty k).owner ∧
    (a.after.acctOrEmpty k).data.size = (a.c.acctOrEmpty k).data.size) ∧
  (word a.after (a.key 0) PvOff.totalPendingShares).toNat +
      (word a.c (a.key 1) PvRecOff.pendingWithdrawShares).toNat =
    (word a.c (a.key 0) PvOff.totalPendingShares).toNat +
      (word a.after (a.key 1) PvRecOff.pendingWithdrawShares).toNat

end Percolator.Vault.Audit.Queue
