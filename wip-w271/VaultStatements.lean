import LeanSVM.Verify.Cpi
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.DslPdaGate
import LeanSVM.Math
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.Transaction
import LeanSVM.Svm.AccountsMacro

/-! DRAFT statements of the Vault's Ops 3, 5, 6, 7, 8 in one form, type check only: `entry` is a stub, nothing is
proved here (5 to 8 have proved promises in an older form, in `Vault/Audit/{Queue,Pause,Reopen}`). Records list only the
fields the sentences read. `value`, `taken`, `payout`, `capUsed` are copies of `Vault.Audit.Payout`.
`CoreAccepts` and `AmmAccepts` wait for the words for signed calls.

What the pause's and the reopen's calls do inside the AMM (`ShutsAtOnce`, `ShutOnlyReduces`) stays in `Audit/Pause`.

Create must establish, and every later op keep: `BooksAreSound`; a vault's bump is that of the one (canonical) signing
address; a vault is `Addressed` (its portfolio and AMM context belong to the programs it names).

All Vault ops. `BooksAreSound`, `UnownedSharesStay` and `ReceiptKept` speak of the whole `entry`, so each op must keep
them, also those without a statement here:

| op | | here |
|---|---|---|
| 0 | create | statement |
| 1 | set matcher | statement |
| 2 | deposit | statement (the only op that makes receipts and adds shares) |
| 3 | withdraw | statement |
| 4 | takeover | statement of the gates and the books; its two calls still to be agreed |
| 5 | request | statement |
| 6 | cancel | statement |
| 7 | pause | statement |
| 8 | reopen | statement |
| 9 | (old) | to be deleted |

`entry` is the program's whole entry, what users call, so every sentence says "data starts with the op byte". The older
proved sentences speak of one handler and any first byte; deriving them, note: with another first byte the program
never reaches that handler.
-/

namespace Draft
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslPdaExt

svm_struct VaultRec where
  magic              : u32    @ 0
  pdaBump            : u8     @ 4
  allowedCount       : u8     @ 5
  percProg           : pubkey @ 8
  dex                : pubkey @ 40
  vaultPortfolio     : pubkey @ 72
  vaultFeeTok        : pubkey @ 104
  lockupSlots        : u64    @ 136
  depositCap         : u64    @ 144
  totalShares        : u64    @ 152
  minDeposit         : u64    @ 160
  allowedMatcherProg : pubkey @ 168
  withdrawDelaySlots : u64    @ 264
  totalDeposited     : u64    @ 272
  totalTakeoverFees  : u64    @ 280
  totalTakeoverCount : u64    @ 288
  totalPendingShares : u64    @ 296
  ammExitEpoch       : u64    @ 304

svm_struct ReceiptRec where
  magic                 : u32    @ 0
  vault                 : pubkey @ 8
  owner                 : pubkey @ 40
  shares                : u64    @ 72
  lastDepositSlot       : u64    @ 80
  pendingWithdrawShares : u64    @ 88
  withdrawUnlockSlot    : u64    @ 96
  startSlot             : u64    @ 104
  withdrawRequestSlot   : u64    @ 112
  exitCapPayout         : u64    @ 120
  minShares             : u64    @ 128
  cumShareSlots         : u64    @ 136
  lastAccrualSlot       : u64    @ 144

svm_struct PortfolioRec where
  magic         : u32    @ 0
  totalLockedMm : u64    @ 16
  dex           : pubkey @ 24
  owner         : pubkey @ 56
  capital       : u64    @ 88
  totalIm       : u64    @ 104
  matcherCtx    : pubkey @ 112

def PVLT : UInt32 := 0x544C5650
def PVLR : UInt32 := 0x524C5650
def PFLO : UInt32 := 0x4F4C4650
def MKTP : UInt32 := 0x50544B4D
def DEAD_SHARES : Nat := 1000
def SIDE_FLAT : UInt8 := 0
def SIDE_LONG : UInt8 := 1
def ACTIVE : UInt8 := 0
def RESOLVED : UInt8 := 2
def MRET : UInt32 := 0x5445524D

svm_struct AmmRec where
  magic           : u32    @ 0
  lpPfl           : pubkey @ 80
  dex             : pubkey @ 112
  baseSpreadBps   : u64    @ 144
  paused          : u8     @ 168
  allowedCount    : u8     @ 169
  confMultBps     : u64    @ 248
  maxUtilBps      : u64    @ 256
  percolatorProg  : pubkey @ 272
  cooldownSlots   : u64    @ 304
  exitRequestSlot : u64    @ 320

svm_struct DexRec where
  magic     : u32    @ 0
  quoteMint : pubkey @ 8
  vaultPda  : pubkey @ 40

def PDEX : UInt32 := 0x58454450

opaque entry : Ptr → SolanaM Unit

/-- The signer of the vault's calls is the program's address for `"pvlt"`, the vault and the bump in its record. -/
def VaultAuthority (pid vault : Pubkey) (bump : UInt8) (authority : Pubkey) : Prop :=
  IsProgramAddress ([0x70, 0x76, 0x6c, 0x74] ++ pubkeyToBytes vault) bump pid authority

/-! ### Words all ops share -/

/-- The words of a record of `size` bytes outside the eight bytes at each of `written` are as they were. -/
def SameWordsBut (old new : ByteArray) (size : Nat) (written : List Nat) : Prop :=
  new.size = old.size ∧ ∀ off : Nat, off + 8 ≤ size → (∀ w ∈ written, off + 8 ≤ w ∨ w + 8 ≤ off) →
    byteArrayReadU64 new off = byteArrayReadU64 old off

/-! The positions of a portfolio. -/
def legByte (p : ByteArray) (i off : Nat) : UInt8 := byteArrayRead p (144 + 104 * i + off)
def legWord (p : ByteArray) (i off : Nat) : UInt64 := byteArrayReadU64 p (144 + 104 * i + off)
def legMarket (p : ByteArray) (i : Nat) : Pubkey := byteArrayReadPubkey p (144 + 104 * i + 16)
def Open (p : ByteArray) (i : Nat) : Prop := legByte p i 0 ≠ 0 ∧ legByte p i 1 ≠ SIDE_FLAT

/-- The market of position `i` is one of the passed accounts, a market of `core`, and `ok` holds of its data. -/
def AtMarket (p : ByteArray) (i : Nat) (core : Pubkey) (passed : List (AttemptAccount ByteArray))
    (ok : ByteArray → Prop) : Prop :=
  ∃ m ∈ passed, m.key = legMarket p i ∧ m.old.owner = core ∧ m.old.lamports ≠ 0 ∧ m.old.data.size = 464 ∧
    byteArrayReadU32 m.old.data 0 = MKTP ∧ ok m.old.data

/-- The index the market has booked for the side of position `i`. -/
def index (p : ByteArray) (i : Nat) (market : ByteArray) : UInt64 :=
  byteArrayReadU64 market (if legByte p i 1 = SIDE_LONG then 256 else 264)

/-- Position `i` is up to date: refreshed in this slot, not bankrupt, the index booked, a price of this slot booked
    too, and an active market has this slot's price. -/
def Ready (p : ByteArray) (i : Nat) (slot : UInt64) (core : Pubkey)
    (passed : List (AttemptAccount ByteArray)) : Prop :=
  AtMarket p i core passed fun m =>
    legWord p i 56 = index p i m ∧ (byteArrayRead m 4 = ACTIVE → byteArrayReadU64 m 88 = slot)

/-- The mark of the market has reached what its feed said when last looked at, in this slot: among `passed` is the
    market's oracle adapter (the market's oracle authority is that adapter's signing address), live, looked at in this
    slot, and the mark is its price. A price too old is not asked about here: the adapter's crank refuses it, and an
    active market has this slot's price. Offsets after wrepro's adapter, which is not landed. -/
def MarkReached (passed : List (AttemptAccount ByteArray)) (slot : UInt64) (market : ByteArray) : Prop :=
  ∃ a ∈ passed, a.old.data.size = 432 ∧
    IsProgramAddress ([0x6f, 0x72, 0x61, 0x63] ++ pubkeyToBytes a.key) (byteArrayRead a.old.data 4) a.old.owner
      (byteArrayReadPubkey market 48) ∧
    byteArrayRead a.old.data 328 = 1 ∧ byteArrayReadU64 a.old.data 368 = slot ∧
    byteArrayReadU64 a.old.data 344 = byteArrayReadU64 market 80

/-- The position is up to date and, in an active market, its mark has reached the feed. So the stored cash and locked
    margin are what the position is worth now, less any gain not yet paid to the portfolio. -/
def Booked (p : ByteArray) (i : Nat) (slot : UInt64) (core : Pubkey)
    (passed : List (AttemptAccount ByteArray)) : Prop :=
  Ready p i slot core passed ∧ AtMarket p i core passed fun m => byteArrayRead m 4 = ACTIVE → MarkReached passed slot m

/-- Core accepts the one call: to be written with the words for signed calls. -/
opaque CoreAccepts {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop

accounts WithdrawAcc := vault, receipt, owner, dest, dex, portfolio, authority, mint, dexVault, token, core

svm_call Withdraw accounts WithdrawAcc entry entry opcode 3 records vault : VaultRec, receipt : ReceiptRec,
  portfolio : PortfolioRec

namespace Withdraw
variable (d : Withdraw)

/-- The shares to burn and the least payout the owner accepts. -/
def burn : UInt64 := byteArrayReadU64 d.ix 1
def least : UInt64 := byteArrayReadU64 d.ix 9

/-- What the shares are worth together. -/
def value : Nat := d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat
/-- The queued shares the burn uses up. -/
def taken : Nat := min d.burn.toNat d.receipt.before.pendingWithdrawShares.toNat
/-- What is paid. -/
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
  17 ≤ d.ix.size ∧ d.owner.signed ∧ d.owner.writable ∧ d.vault.writable ∧
  d.receipt.writable ∧
  IsRecord d.vault.old d.pid 320 PVLT ∧ IsRecord d.receipt.old d.pid 152 PVLR ∧
  IsRecord d.portfolio.old d.core.key 976 PFLO ∧
  d.receipt.before.vault = d.vault.key ∧ d.receipt.before.owner = d.owner.key ∧
  d.vault.before.percProg = d.core.key ∧ d.vault.before.dex = d.dex.key ∧
  d.vault.before.vaultPortfolio = d.portfolio.key ∧ d.portfolio.before.owner = d.authority.key ∧
  VaultAuthority d.pid d.vault.key d.vault.before.pdaBump d.authority.key

/-- What the sums need of the stored books. The program never makes a state without it: `BooksAreSound`. -/
def BooksSuffice : Prop :=
  d.receipt.before.shares ≤ d.vault.before.totalShares ∧ d.taken ≤ d.vault.before.totalPendingShares.toNat

/-- ASSUMED, not proved: a vault's value is an amount of one token, and the lamports of two accounts are part of all
    SOL; neither supply exceeds 64 bits. -/
def SuppliesFit : Prop :=
  d.value < 2 ^ 64 ∧
  (d.burn = d.receipt.before.shares → d.owner.old.lamports.toNat + d.receipt.old.lamports.toNat < 2 ^ 64)

/-- The withdrawal keeps the rules. -/
def Allowed : Prop :=
  let v := d.vault.before
  let r := d.receipt.before
  d.Addressed ∧
  0 < d.burn ∧ d.burn ≤ r.shares ∧
  DEAD_SHARES ≤ v.totalShares.toNat - d.burn.toNat ∧
  r.lastDepositSlot.toNat + v.lockupSlots.toNat ≤ d.c.slot.toNat ∧
  (d.HasPositions → r.lastDepositSlot < d.c.slot) ∧
  (v.withdrawDelaySlots ≠ 0 → d.burn ≤ r.pendingWithdrawShares ∧ r.withdrawUnlockSlot ≤ d.c.slot) ∧
  d.payout ≤ d.portfolio.before.capital.toNat ∧
  d.least.toNat ≤ d.payout ∧ (0 < d.least ∨ d.burn = r.shares) ∧
  -- A burn that pays nothing (only closing the receipt) asks neither the margin rule nor booked positions.
  (d.payout ≠ 0 → d.portfolio.before.totalIm.toNat * 5 ≤ d.value - d.payout ∧
    ∀ i < 8, Open d.portfolio.old.data i →
      Booked d.portfolio.old.data i d.c.slot d.core.key (d.passed id)) ∧
  d.BooksSuffice ∧ d.SuppliesFit

/-- 1. A withdrawal succeeds only if it is allowed. -/
def OnlyIf : Prop := ∀ d : Withdraw, d.ok → d.Allowed
/-- 2. An allowed withdrawal succeeds, paused or not, if Core takes its part (asked only when something is paid) and no
    account is passed twice. -/
def Works : Prop := ∀ d : Withdraw, (0 < d.payout → CoreAccepts d) → d.Distinct → d.Allowed → d.ok

/-! What a successful withdrawal does. -/

/-- 3. Exactly what is due leaves, through one call: Core's withdraw (operation 7), signed by the vault's authority, to
    the account the owner named, with the passed accounts after its seven (Core finds the markets among them). A
    withdrawal that pays nothing makes no call. -/
def PaysThroughCore : Prop := ∀ d : Withdraw, d.ok →
  (d.payout = 0 → d.calls = []) ∧
  (0 < d.payout → ∃ made, d.calls = [made] ∧
    made.Is d.core.key
      ([(d.dex.key, true, false), (d.portfolio.key, true, false), (d.authority.key, false, true),
       (d.dest.key, true, false), (d.mint.key, false, false), (d.dexVault.key, true, false),
       (d.token.key, false, false)] ++ (d.metas.drop 11).map (fun m => (m.key, false, false)))
      (7 :: u64ToLeBytes (UInt64.ofNat d.payout)))

/-- 4. The burnt shares leave the receipt and the vault, the queued ones among them both queues. -/
def Books : Prop := ∀ d : Withdraw, d.ok →
  d.vault.after.totalShares.toNat = d.vault.before.totalShares.toNat - d.burn.toNat ∧
  d.vault.after.totalPendingShares.toNat = d.vault.before.totalPendingShares.toNat - d.taken

/-- 5. A receipt that keeps shares: shares, queue and cap go down, an emptied request is cleared, the earned share-slots
    are added up. Its vault, owner, last deposit and start do not change. -/
def ReceiptKeeps : Prop := ∀ d : Withdraw, d.ok → d.burn ≠ d.receipt.before.shares →
  let r := d.receipt.before
  let r' := d.receipt.after
  r'.shares.toNat = r.shares.toNat - d.burn.toNat ∧
  r'.pendingWithdrawShares.toNat = r.pendingWithdrawShares.toNat - d.taken ∧
  r'.exitCapPayout.toNat = r.exitCapPayout.toNat - d.capUsed ∧
  (r'.withdrawUnlockSlot, r'.withdrawRequestSlot) =
    (if r'.pendingWithdrawShares = 0 then (0, 0) else (r.withdrawUnlockSlot, r.withdrawRequestSlot)) ∧
  r'.minShares = (if r.minShares ≤ r'.shares then r.minShares else r'.shares) ∧
  r'.cumShareSlots.toNat = min (2 ^ 64 - 1)
    (r.cumShareSlots.toNat + (r.shares.toNat - r.pendingWithdrawShares.toNat) *
      (d.c.slot.toNat - r.lastAccrualSlot.toNat)) ∧
  r'.lastAccrualSlot = d.c.slot ∧
  r'.magic = r.magic ∧ r'.vault = r.vault ∧ r'.owner = r.owner ∧ r'.startSlot = r.startSlot ∧
  r'.lastDepositSlot = r.lastDepositSlot ∧ d.receipt.OnlyDataChanges ∧ d.owner.new = d.owner.old

/-- 6. A receipt left without shares is closed and its rent goes to the owner. -/
def ReceiptCloses : Prop := ∀ d : Withdraw, d.ok → d.burn = d.receipt.before.shares →
  d.receipt.Closed ∧ d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.receipt.old.lamports.toNat ∧
  d.owner.new = { d.owner.old with lamports := d.owner.new.lamports }

/-- 7. Nothing else changes: in the vault only the two totals, and no other account than those here (the portfolio and
    Core's accounts change by the call). -/
def NothingElse : Prop := ∀ d : Withdraw, d.ok →
  (d.payout = 0 → d.OnlyChanges [d.vault.key, d.receipt.key, d.owner.key]) ∧
  d.OnlyChanges [d.vault.key, d.receipt.key, d.owner.key, d.dex.key, d.portfolio.key, d.dest.key, d.dexVault.key] ∧
  SameWordsBut d.vault.old.data d.vault.new.data 320 [152, 296] ∧
  d.vault.new.lamports = d.vault.old.lamports ∧ d.vault.new.owner = d.vault.old.owner

/-- 8. It takes at most its shares' part: the value per remaining share does not fall. -/
def StayersKeep : Prop := ∀ d : Withdraw, d.ok →
  d.value * d.vault.after.totalShares.toNat ≤ (d.value - d.payout) * d.vault.before.totalShares.toNat

def Effect : Prop := PaysThroughCore ∧ Books ∧ ReceiptKeeps ∧ ReceiptCloses ∧ NothingElse ∧ StayersKeep

end Withdraw

/-! ## Op 2, deposit

One predicate for both kinds of deposit: into a new receipt (an account of the program, all zero in its first word,
which signs once) or into one that has nothing queued. The price is the stored value per share; it is asked only while
every open position is booked and none holds a gain not yet paid, so that value is all there is. -/

accounts DepositAcc := vault, receipt, owner, source, dex, portfolio, mint, dexVault, token, core

svm_call Deposit accounts DepositAcc entry entry opcode 2 records vault : VaultRec, receipt : ReceiptRec,
  portfolio : PortfolioRec

namespace Deposit
variable (d : Deposit)

/-- What is paid in, and the fewest shares the owner accepts for it. -/
def amount : UInt64 := byteArrayReadU64 d.ix 1
def least : UInt64 := byteArrayReadU64 d.ix 9
def value : Nat := d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat
/-- The shares the receipt gets. The first deposit leaves `DEAD_SHARES` of its own to nobody. -/
def minted : Nat :=
  if d.vault.before.totalShares = 0 then d.amount.toNat - DEAD_SHARES
  else d.amount.toNat * d.vault.before.totalShares.toNat / d.value
/-- The receipt is not one yet: it signs for itself. -/
def Fresh : Prop := byteArrayReadU32 d.receipt.old.data 0 = 0 ∧ d.receipt.signed
/-- The receipt is the owner's, of this vault, with nothing queued. -/
def Held : Prop :=
  IsRecord d.receipt.old d.pid 152 PVLR ∧ d.receipt.before.vault = d.vault.key ∧
  d.receipt.before.owner = d.owner.key ∧ d.receipt.before.pendingWithdrawShares = 0

def Allowed : Prop :=
  let v := d.vault.before
  let p := d.portfolio.old.data
  17 ≤ d.ix.size ∧ d.owner.signed ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 320 PVLT ∧ v.percProg = d.core.key ∧ v.dex = d.dex.key ∧
  v.vaultPortfolio = d.portfolio.key ∧ IsRecord d.portfolio.old d.core.key 976 PFLO ∧
  d.receipt.old.owner = d.pid ∧ d.receipt.old.data.size = 152 ∧ d.receipt.old.lamports ≠ 0 ∧ (d.Fresh ∨ d.Held) ∧
  0 < d.amount ∧
  (∀ i < 8, Open p i → Booked p i d.c.slot d.core.key (d.passed id) ∧ legWord p i 64 = 0) ∧
  (v.depositCap = 0 ∨ d.value + d.amount.toNat ≤ v.depositCap.toNat) ∧
  -- The first deposit is at least the vault's minimum and more than the dead shares. A later one needs a value: a
  -- vault whose value is 0 takes no deposit.
  (v.totalShares = 0 → v.minDeposit ≤ d.amount ∧ DEAD_SHARES < d.amount.toNat) ∧
  (v.totalShares ≠ 0 → 0 < d.value) ∧ 0 < d.minted ∧ d.least.toNat ≤ d.minted ∧
  -- Supplies and share count fit.
  d.value + d.amount.toNat < 2 ^ 64 ∧ v.totalShares.toNat + d.minted < 2 ^ 64

def OnlyIf : Prop := ∀ d : Deposit, d.ok → d.Allowed
def Works : Prop := ∀ d : Deposit, CoreAccepts d → d.Distinct → d.Allowed → d.ok

/-- The money goes from the owner's token account into Core, booked to the vault's portfolio, by one call of Core's
    deposit (its operation 6), with the owner's signature. -/
def PaysIntoCore : Prop := ∀ d : Deposit, d.ok → ∃ made, d.calls = [made] ∧
  made.Is d.core.key
    [(d.dex.key, true, false), (d.portfolio.key, true, false), (d.owner.key, false, true),
     (d.source.key, true, false), (d.mint.key, false, false), (d.dexVault.key, true, false),
     (d.token.key, false, false)]
    (6 :: u64ToLeBytes d.amount)

/-- The price is fair to both sides: those in the vault lose no value per share, and the newcomer pays at most one
    share more than the shares are worth. -/
def FairPrice : Prop := ∀ d : Deposit, d.ok → d.vault.before.totalShares ≠ 0 →
  d.value * (d.vault.before.totalShares.toNat + d.minted) ≤
    (d.value + d.amount.toNat) * d.vault.before.totalShares.toNat ∧
  d.amount.toNat * d.vault.before.totalShares.toNat < (d.minted + 1) * d.value

/-- The receipt gets the shares; its lockup and reward time start again. The vault's total grows by them, the first
    time also by the dead shares and by the cash that was there. Nothing else changes (Core's accounts and the token
    accounts change by the call). -/
def Books : Prop := ∀ d : Deposit, d.ok →
  let v := d.vault.before
  let r := d.receipt.before
  let r' := d.receipt.after
  let had := if byteArrayReadU32 d.receipt.old.data 0 = 0 then 0 else r.shares.toNat
  r'.magic = PVLR ∧ r'.vault = d.vault.key ∧ r'.owner = d.owner.key ∧ r'.pendingWithdrawShares = 0 ∧
  r'.shares.toNat = had + d.minted ∧ r'.lastDepositSlot = d.c.slot ∧ r'.startSlot = d.c.slot ∧
  r'.lastAccrualSlot = d.c.slot ∧
  r'.minShares.toNat = (if had = 0 then had + d.minted else min r.minShares.toNat (had + d.minted)) ∧
  r'.cumShareSlots.toNat = (if byteArrayReadU32 d.receipt.old.data 0 = 0 then 0 else
    min (2 ^ 64 - 1) (r.cumShareSlots.toNat + r.shares.toNat * (d.c.slot.toNat - r.lastAccrualSlot.toNat))) ∧
  d.vault.after.totalShares.toNat =
    (if v.totalShares = 0 then d.value + d.amount.toNat else v.totalShares.toNat + d.minted) ∧
  d.vault.after.totalDeposited.toNat = min (2 ^ 64 - 1) (v.totalDeposited.toNat + d.amount.toNat) ∧
  SameWordsBut d.vault.old.data d.vault.new.data 320 [152, 272] ∧
  d.receipt.OnlyDataChanges ∧ d.vault.OnlyDataChanges ∧
  d.OnlyChanges [d.vault.key, d.receipt.key, d.owner.key, d.source.key, d.dex.key, d.portfolio.key, d.dexVault.key]

def Effect : Prop := PaysIntoCore ∧ FairPrice ∧ Books

end Deposit

/-! ## Op 5, request a withdrawal -/

accounts RequestAcc := vault, receipt, owner, portfolio, core

svm_call Request accounts RequestAcc entry entry opcode 5 records vault : VaultRec, receipt : ReceiptRec,
  portfolio : PortfolioRec

namespace Request
variable (d : Request)

def asked : UInt64 := byteArrayReadU64 d.ix 1
def minCap : UInt64 := byteArrayReadU64 d.ix 9
/-- What the shares asked for are worth now. -/
def cap : Nat :=
  d.asked.toNat * (d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat) /
    d.vault.before.totalShares.toNat

def Allowed : Prop :=
  let v := d.vault.before
  let r := d.receipt.before
  17 ≤ d.ix.size ∧ d.owner.signed ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 320 PVLT ∧ IsRecord d.receipt.old d.pid 152 PVLR ∧
  IsRecord d.portfolio.old d.core.key 976 PFLO ∧ r.vault = d.vault.key ∧ r.owner = d.owner.key ∧
  v.percProg = d.core.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  0 < d.asked ∧ d.asked ≤ r.shares ∧ DEAD_SHARES ≤ v.totalShares.toNat - d.asked.toNat ∧
  r.pendingWithdrawShares = 0 ∧ d.minCap.toNat ≤ d.cap ∧
  (∀ i < 8, Open d.portfolio.old.data i → Ready d.portfolio.old.data i d.c.slot d.core.key (d.passed id)) ∧
  -- Books (see `BooksAreSound`), supplies and the clock fit.
  r.shares ≤ v.totalShares ∧ v.totalPendingShares.toNat + d.asked.toNat < 2 ^ 64 ∧
  d.portfolio.before.capital.toNat + d.portfolio.before.totalLockedMm.toNat < 2 ^ 64 ∧
  d.c.slot.toNat + v.withdrawDelaySlots.toNat < 2 ^ 64

def OnlyIf : Prop := ∀ d : Request, d.ok → d.Allowed
def Works : Prop := ∀ d : Request, d.Distinct → d.Allowed → d.ok

/-- The request records the shares, the cap and the dates, and credits reward time to the shares that were not queued;
    the vault's queue grows by the shares. No money moves, nothing is called, nothing else changes. -/
def Effect : Prop := ∀ d : Request, d.ok →
  let r := d.receipt.before
  let r' := d.receipt.after
  r'.pendingWithdrawShares = d.asked ∧ r'.exitCapPayout.toNat = d.cap ∧ r'.withdrawRequestSlot = d.c.slot ∧
  r'.withdrawUnlockSlot.toNat = d.c.slot.toNat + d.vault.before.withdrawDelaySlots.toNat ∧
  r'.cumShareSlots.toNat = min (2 ^ 64 - 1)
    (r.cumShareSlots.toNat + r.shares.toNat * (d.c.slot.toNat - r.lastAccrualSlot.toNat)) ∧
  r'.lastAccrualSlot = d.c.slot ∧
  d.vault.after.totalPendingShares.toNat = d.vault.before.totalPendingShares.toNat + d.asked.toNat ∧
  SameWordsBut d.receipt.old.data d.receipt.new.data 152 [88, 96, 112, 120, 136, 144] ∧
  SameWordsBut d.vault.old.data d.vault.new.data 320 [296] ∧
  d.receipt.OnlyDataChanges ∧ d.vault.OnlyDataChanges ∧
  d.calls = [] ∧ d.OnlyChanges [d.vault.key, d.receipt.key]

end Request

/-! ## Op 6, cancel the request -/

accounts CancelAcc := vault, receipt, owner

svm_call Cancel accounts CancelAcc entry entry opcode 6 records vault : VaultRec, receipt : ReceiptRec

namespace Cancel
variable (d : Cancel)

/-- Also with nothing queued; it then only restarts the reward time. -/
def Allowed : Prop :=
  0 < d.ix.size ∧ d.metas.length = 3 ∧ d.owner.signed ∧ d.vault.writable ∧ d.receipt.writable ∧
  IsRecord d.vault.old d.pid 320 PVLT ∧ IsRecord d.receipt.old d.pid 152 PVLR ∧
  d.receipt.before.vault = d.vault.key ∧ d.receipt.before.owner = d.owner.key ∧
  -- Books (see `BooksAreSound`).
  d.receipt.before.pendingWithdrawShares ≤ d.vault.before.totalPendingShares

def OnlyIf : Prop := ∀ d : Cancel, d.ok → d.Allowed
def Works : Prop := ∀ d : Cancel, d.Distinct → d.Allowed → d.ok

def Effect : Prop := ∀ d : Cancel, d.ok →
  let r := d.receipt.before
  let r' := d.receipt.after
  r'.pendingWithdrawShares = 0 ∧ r'.exitCapPayout = 0 ∧ r'.withdrawRequestSlot = 0 ∧ r'.withdrawUnlockSlot = 0 ∧
  r'.startSlot = d.c.slot ∧ r'.lastAccrualSlot = d.c.slot ∧
  r'.cumShareSlots.toNat = min (2 ^ 64 - 1) (r.cumShareSlots.toNat +
    (r.shares.toNat - r.pendingWithdrawShares.toNat) * (d.c.slot.toNat - r.lastAccrualSlot.toNat)) ∧
  d.vault.after.totalPendingShares.toNat =
    d.vault.before.totalPendingShares.toNat - r.pendingWithdrawShares.toNat ∧
  SameWordsBut d.receipt.old.data d.receipt.new.data 152 [88, 96, 104, 112, 120, 136, 144] ∧
  SameWordsBut d.vault.old.data d.vault.new.data 320 [296] ∧
  d.receipt.OnlyDataChanges ∧ d.vault.OnlyDataChanges ∧
  d.calls = [] ∧ d.OnlyChanges [d.vault.key, d.receipt.key]

end Cancel

/-! ## Ops 7 and 8, pause and reopen -/

accounts PauseAcc := vault, portfolio, authority, amm, context

svm_call Pause accounts PauseAcc entry entry opcode 7 records vault : VaultRec, portfolio : PortfolioRec,
  context : AmmRec
svm_call Reopen accounts PauseAcc entry entry opcode 8 records vault : VaultRec, portfolio : PortfolioRec,
  context : AmmRec

/-- The accounts are the vault's portfolio, its authority, and the AMM and context the two records name. -/
def OwnAmm (pid : Pubkey) (vault portfolio authority amm context : AttemptAccount ByteArray) : Prop :=
  let v := VaultRec.readBytes vault.old.data
  let p := PortfolioRec.readBytes portfolio.old.data
  IsRecord vault.old pid 320 PVLT ∧ vault.writable ∧ v.vaultPortfolio = portfolio.key ∧
  IsRecord portfolio.old v.percProg 976 PFLO ∧ p.owner = authority.key ∧ v.allowedMatcherProg = amm.key ∧
  p.matcherCtx = context.key ∧ IsRecord context.old amm.key 1856 MRET ∧ context.writable

/-- Paying everybody who waits would take more than the free cash, or leave the margin over a fifth. -/
def Short (v : VaultRec) (p : PortfolioRec) : Prop :=
  let value := p.capital.toNat + p.totalLockedMm.toNat
  let waiting := v.totalPendingShares.toNat * value / v.totalShares.toNat
  p.capital.toNat < waiting ∨ (value - waiting) / 5 < p.totalIm.toNat

/-- The sums of `Short` fit: books (see `BooksAreSound`) and supply. -/
def SumsFit (v : VaultRec) (p : PortfolioRec) : Prop :=
  0 < v.totalShares ∧ v.totalPendingShares ≤ v.totalShares ∧ p.capital.toNat + p.totalLockedMm.toNat < 2 ^ 64

/-- AMM accepts the one call: to be written with the words for signed calls. -/
opaque AmmAccepts {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop

namespace Pause
variable (d : Pause)

/-- A liquidation vault's AMM never quotes. -/
def NeverQuotes : Prop := d.context.before.paused = 1

def Allowed : Prop :=
  let v := d.vault.before
  let p := d.portfolio.old.data
  0 < d.ix.size ∧ OwnAmm d.pid (d.account PauseAcc.vault id) (d.account PauseAcc.portfolio id)
    (d.account PauseAcc.authority id) (d.account PauseAcc.amm id) (d.account PauseAcc.context id) ∧
  (¬ d.NeverQuotes → VaultAuthority d.pid d.vault.key v.pdaBump d.authority.key) ∧
  v.ammExitEpoch = 0 ∧ v.totalPendingShares ≠ 0 ∧ d.c.slot ≠ 0 ∧ Short v d.portfolio.before ∧
  -- No market that is not resolved has booked a gain the portfolio has not.
  (∀ i < 8, Open p i → AtMarket p i v.percProg (d.passed id) fun m =>
    byteArrayRead m 4 = RESOLVED ∨ index p i m ≤ legWord p i 56) ∧
  SumsFit v d.portfolio.before

def OnlyIf : Prop := ∀ d : Pause, d.ok → d.Allowed
def Works : Prop := ∀ d : Pause, (¬ d.NeverQuotes → AmmAccepts d) → d.Distinct → d.Allowed → d.ok

def Effect : Prop := ∀ d : Pause, d.ok →
  d.vault.after.ammExitEpoch = d.c.slot ∧ SameWordsBut d.vault.old.data d.vault.new.data 320 [304] ∧
  d.vault.OnlyDataChanges ∧ d.OnlyChanges [d.vault.key, d.context.key] ∧
  (d.NeverQuotes → d.calls = [] ∧ d.OnlyChanges [d.vault.key]) ∧
  (¬ d.NeverQuotes → ∃ made, d.calls = [made] ∧ made.Is d.amm.key
    [(d.context.key, true, false), (d.portfolio.key, false, false), (d.authority.key, false, true)] [3])

end Pause

namespace Reopen
variable (d : Reopen)

/-- The AMM has been told to stop and has not been told to go on. -/
def Stopping : Prop := d.context.before.exitRequestSlot ≠ 0

/-- `extra` slots have passed since every request made before the pause became due. -/
def Waited (extra : Nat) : Prop :=
  d.vault.before.ammExitEpoch.toNat +
    max d.vault.before.withdrawDelaySlots.toNat d.vault.before.lockupSlots.toNat + extra ≤ d.c.slot.toNat

def Allowed : Prop :=
  let v := d.vault.before
  let p := d.portfolio.old.data
  0 < d.ix.size ∧ OwnAmm d.pid (d.account PauseAcc.vault id) (d.account PauseAcc.portfolio id)
    (d.account PauseAcc.authority id) (d.account PauseAcc.amm id) (d.account PauseAcc.context id) ∧
  (d.Stopping → VaultAuthority d.pid d.vault.key v.pdaBump d.authority.key) ∧
  v.ammExitEpoch ≠ 0 ∧ v.ammExitEpoch ≤ d.c.slot ∧
  -- Nobody waits; or about a day has passed; or about 5 minutes, and the vault can pay, on an up-to-date portfolio.
  (v.totalPendingShares = 0 ∨ d.Waited 216000 ∨
    (d.Waited 750 ∧ ¬ Short v d.portfolio.before ∧ SumsFit v d.portfolio.before ∧
      ∀ i < 8, Open p i → Ready p i d.c.slot v.percProg (d.passed id)))

def OnlyIf : Prop := ∀ d : Reopen, d.ok → d.Allowed
def Works : Prop := ∀ d : Reopen, (d.Stopping → AmmAccepts d) → d.Distinct → d.Allowed → d.ok

def Effect : Prop := ∀ d : Reopen, d.ok →
  d.vault.after.ammExitEpoch = 0 ∧ SameWordsBut d.vault.old.data d.vault.new.data 320 [304] ∧
  d.vault.OnlyDataChanges ∧ d.OnlyChanges [d.vault.key, d.context.key] ∧
  (¬ d.Stopping → d.calls = [] ∧ d.OnlyChanges [d.vault.key]) ∧
  (d.Stopping → ∃ made, d.calls = [made] ∧ made.Is d.amm.key
    [(d.context.key, true, false), (d.portfolio.key, false, false), (d.authority.key, false, true)] [4])

end Reopen

/-! ## Op 0, create a vault

The vault's account is the creator's own keypair, which signs. Its parameters and the AMM program are fixed here for
good. The program finds the signing address itself (the canonical one) and stores its bump. -/

accounts CreateAcc := vault, dex, portfolio, authority, feeToken, core, amm

svm_call Create accounts CreateAcc entry entry opcode 0 records vault : VaultRec, dex : DexRec

namespace Create
variable (d : Create)

/-- How many markets the vault may hold, and market `i` of the list. -/
def markets : Nat := (byteArrayRead d.ix 1).toNat
def market (i : Nat) : UInt64 := byteArrayReadU64 d.ix (28 + 8 * i)
def lockup : UInt64 := byteArrayReadU64 d.ix 4
def cap : UInt64 := byteArrayReadU64 d.ix 12
def minDeposit : UInt64 := byteArrayReadU64 d.ix 20
def delay : UInt64 := byteArrayReadU64 d.ix (28 + 8 * d.markets)
def seeds : List UInt8 := [0x70, 0x76, 0x6c, 0x74] ++ pubkeyToBytes d.vault.key

/-- The fee account: an empty token account of the DEX's quote mint that only the vault's signing address controls. -/
def CleanFeeAccount (a : ByteArray) : Prop :=
  a.size = 165 ∧ byteArrayRead a 108 = 1 ∧ byteArrayReadU64 a 64 = 0 ∧
  byteArrayReadPubkey a 0 = d.dex.before.quoteMint ∧ byteArrayReadPubkey a 32 = d.authority.key ∧
  byteArrayReadU32 a 72 = 0 ∧ byteArrayReadU32 a 128 = 0

def Allowed : Prop :=
  36 + 8 * d.markets ≤ d.ix.size ∧ 1 ≤ d.markets ∧ d.markets ≤ 8 ∧
  d.vault.signed ∧ d.vault.writable ∧ d.dex.writable ∧ d.portfolio.writable ∧
  d.vault.old.owner = d.pid ∧ d.vault.old.data.size = 320 ∧ d.vault.old.lamports ≠ 0 ∧
  byteArrayReadU32 d.vault.old.data 0 = 0 ∧
  d.lockup ≤ 216000 ∧ d.delay ≤ 1512000 ∧ 1000000 ≤ d.minDeposit ∧ (d.cap = 0 ∨ d.minDeposit ≤ d.cap) ∧
  d.amm.old.executable ∧ d.amm.key ≠ d.core.key ∧ IsRecord d.dex.old d.core.key 136 PDEX ∧
  d.CleanFeeAccount d.feeToken.old.data ∧ d.feeToken.key ≠ d.dex.before.vaultPda ∧
  AtCanonical d.seeds d.pid d.authority.key

def OnlyIf : Prop := ∀ d : Create, d.ok → d.Allowed
def Works : Prop := ∀ d : Create, CoreAccepts d → d.Distinct → d.Allowed → d.ok

/-- The new record has the named accounts and parameters and no shares, queue or pause, its bump is the canonical one,
    and the one call has Core open a portfolio for the signing address (operation 5). -/
def Effect : Prop := ∀ d : Create, d.ok →
  let v := d.vault.after
  v.magic = PVLT ∧ tryFindPda d.seeds (pubkeyToBytes d.pid) = some (pubkeyToBytes d.authority.key, v.pdaBump) ∧
  v.percProg = d.core.key ∧ v.dex = d.dex.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  v.vaultFeeTok = d.feeToken.key ∧ v.allowedMatcherProg = d.amm.key ∧ v.allowedCount = byteArrayRead d.ix 1 ∧
  (∀ i < d.markets, byteArrayReadU64 d.vault.new.data (200 + 8 * i) = d.market i) ∧
  v.lockupSlots = d.lockup ∧ v.depositCap = d.cap ∧ v.minDeposit = d.minDeposit ∧ v.withdrawDelaySlots = d.delay ∧
  v.totalShares = 0 ∧ v.totalPendingShares = 0 ∧ v.ammExitEpoch = 0 ∧ v.totalDeposited = 0 ∧
  d.vault.OnlyDataChanges ∧
  (∃ made, d.calls = [made] ∧ made.Is d.core.key
    [(d.dex.key, true, false), (d.portfolio.key, true, false), (d.authority.key, false, true)] [5]) ∧
  d.OnlyChanges [d.vault.key, d.dex.key, d.portfolio.key]

end Create

/-! ## Op 1, name the vault's AMM context, once -/

accounts SetMatcherAcc := vault, portfolio, authority, core, context

svm_call SetMatcher accounts SetMatcherAcc entry entry opcode 1 records vault : VaultRec, portfolio : PortfolioRec,
  context : AmmRec

namespace SetMatcher
variable (d : SetMatcher)

/-- Each market the context quotes has a standard feed (not a custom one) with confidence at most 5% and a price age
    from 1 to 300 slots. To be written on the context's market slots. -/
opaque FeedsOk (context : ByteArray) : Prop

/-- The context quotes only markets of the vault's list. -/
def MarketsListed : Prop :=
  1 ≤ d.context.before.allowedCount.toNat ∧ d.context.before.allowedCount.toNat ≤ 8 ∧
  ∀ j < d.context.before.allowedCount.toNat, ∃ i < d.vault.before.allowedCount.toNat,
    byteArrayReadU64 d.context.old.data (176 + 8 * j) = byteArrayReadU64 d.vault.old.data (200 + 8 * i)

def Allowed : Prop :=
  let v := d.vault.before
  let a := d.context.before
  0 < d.ix.size ∧ d.vault.signed ∧ d.vault.writable ∧ d.portfolio.writable ∧
  IsRecord d.vault.old d.pid 320 PVLT ∧ v.percProg = d.core.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  IsRecord d.portfolio.old d.core.key 976 PFLO ∧ d.portfolio.before.matcherCtx = default ∧
  IsRecord d.context.old v.allowedMatcherProg 1856 MRET ∧ a.percolatorProg = v.percProg ∧ a.dex = v.dex ∧
  a.lpPfl = v.vaultPortfolio ∧ d.MarketsListed ∧ FeedsOk d.context.old.data ∧
  1 ≤ a.baseSpreadBps ∧ 10000 ≤ a.confMultBps ∧ 1 ≤ a.maxUtilBps ∧ a.maxUtilBps ≤ 20000 ∧
  -- Decided: a pause must take effect at once.
  a.cooldownSlots = 0 ∧
  VaultAuthority d.pid d.vault.key v.pdaBump d.authority.key

def OnlyIf : Prop := ∀ d : SetMatcher, d.ok → d.Allowed
def Works : Prop := ∀ d : SetMatcher, CoreAccepts d → d.Distinct → d.Allowed → d.ok

/-- One call, signed by the vault's address: Core binds the context to the portfolio (operation 22). The vault's own
    record does not change. -/
def Effect : Prop := ∀ d : SetMatcher, d.ok →
  (∃ made, d.calls = [made] ∧ made.Is d.core.key
    [(d.portfolio.key, true, false), (d.authority.key, false, true), (d.context.key, false, false)] [22]) ∧
  d.OnlyChanges [d.portfolio.key]

end SetMatcher

/-! ## Op 4, take over a position to be liquidated

Only for a liquidation vault (its AMM never quotes). Anybody may call it. -/

accounts TakeoverAcc :=
  vault, context, dex, market, victim, feeToken, mint, dexVault, token, portfolio, authority, core, feed

svm_call Takeover accounts TakeoverAcc entry entry opcode 4 records vault : VaultRec, context : AmmRec,
  portfolio : PortfolioRec

namespace Takeover
variable (d : Takeover)

/-- The market's mark is this slot's and the feed is close enough to it that the fee pays for the difference. OPEN:
    today's rule reads the feed (gap at most half the fee rate); or `MarkReached`, as for withdraw and deposit. -/
opaque PriceClose (market context feed : ByteArray) (slot : UInt64) : Prop

/-- What must hold before the call. Core decides whether the position may be liquidated at all. -/
def Gates : Prop :=
  let v := d.vault.before
  let a := d.context.before
  9 ≤ d.ix.size ∧ IsRecord d.vault.old d.pid 320 PVLT ∧ v.percProg = d.core.key ∧ v.dex = d.dex.key ∧
  v.vaultPortfolio = d.portfolio.key ∧ v.vaultFeeTok = d.feeToken.key ∧
  IsRecord d.portfolio.old d.core.key 976 PFLO ∧ d.portfolio.before.matcherCtx = d.context.key ∧
  IsRecord d.context.old v.allowedMatcherProg 1856 MRET ∧ a.percolatorProg = v.percProg ∧ a.dex = v.dex ∧
  a.paused = 1 ∧ IsRecord d.market.old d.core.key 464 MKTP ∧
  (∃ i < v.allowedCount.toNat,
    byteArrayReadU64 d.market.old.data 8 = byteArrayReadU64 d.vault.old.data (200 + 8 * i)) ∧
  PriceClose d.market.old.data d.context.old.data d.feed.old.data d.c.slot ∧
  VaultAuthority d.pid d.vault.key v.pdaBump d.authority.key

def OnlyIf : Prop := ∀ d : Takeover, d.ok → d.Gates

/-- Afterwards margin is at most a tenth of the vault's value (stricter than the fifth a withdrawal may leave). Only
    the vault's two counters are written: no share, queue or receipt. Still to write, with Core's Op 12 and 6: that at
    most the asked quantity is taken, and that the whole fee goes into the vault's portfolio. -/
def Effect : Prop := ∀ d : Takeover, d.ok →
  d.portfolio.after.totalIm.toNat ≤
    (d.portfolio.after.capital.toNat + d.portfolio.after.totalLockedMm.toNat) / 10 ∧
  SameWordsBut d.vault.old.data d.vault.new.data 320 [280, 288] ∧ d.vault.OnlyDataChanges

end Takeover

/-! ## The books, over histories

To be proved op by op as the Vault ops are ported (3, 5, 6, 7, 8 and create). -/

/-- `k` holds a receipt of this vault. -/
def ReceiptOf (c : Chain) (pid vault k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid 152 PVLR ∧ byteArrayReadPubkey (c.acctOrEmpty k).data 8 = vault

def word (c : Chain) (k : Pubkey) (off : Nat) : Nat := (byteArrayReadU64 (c.acctOrEmpty k).data off).toNat

/-- All the receipts of the vault, each once. -/
def Receipts (c : Chain) (pid vault : Pubkey) (ks : List Pubkey) : Prop :=
  ks.Nodup ∧ ∀ k, k ∈ ks ↔ ReceiptOf c pid vault k

/-- The shares the receipts hold together. -/
def held (c : Chain) (ks : List Pubkey) : Nat := (ks.map fun k => word c k 72).sum

/-- In every state the program can reach: a vault's queue is the sum of its receipts' queued shares, no receipt queues
    more than it holds, and either nobody has deposited yet or the shares nobody owns are at least the dead shares. -/
def BooksAreSound : Prop := ∀ (dep : Deployment) (c : Chain) (vault : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty vault) dep.progId 320 PVLT →
  ∃ ks, Receipts c dep.progId vault ks ∧ (ks.map fun k => word c k 88).sum = word c vault 296 ∧
    (∀ k ∈ ks, word c k 88 ≤ word c k 72) ∧
    ((word c vault 152 = 0 ∧ held c ks = 0) ∨ held c ks + DEAD_SHARES ≤ word c vault 152)

/-- The shares nobody owns are not always just the dead shares: the FIRST deposit also leaves unowned whatever cash the
    vault's portfolio already had (anybody can put cash there before it; the price of the first shares is then still 1).
    So their number is not a constant of the program. From then on it never changes: no owner's shares get lost, and no
    share is added without an owner. -/
def UnownedSharesStay : Prop := ∀ (dep : Deployment) (c c' : Chain) (between : List TxEntry)
    (vault : Pubkey) (ks ks' : List Pubkey), Reached entry dep c → HistoryPath (EntryStep dep) c between c' →
  IsRecord (c.acctOrEmpty vault) dep.progId 320 PVLT → word c vault 152 ≠ 0 →
  Receipts c dep.progId vault ks → Receipts c' dep.progId vault ks' →
  held c ks ≤ word c vault 152 ∧ held c' ks' ≤ word c' vault 152 ∧
  word c' vault 152 - held c' ks' = word c vault 152 - held c ks

/-- So in those states no op is refused for a reason in the books that its signer cannot see. For a receipt: its shares
    are part of the total, over the dead shares (`Withdraw.BooksSuffice`, `Request.Allowed`); its queued shares are part
    of the queue (`Withdraw`, `Cancel`); with nothing queued yet, the queue still has room for all of them (`Request`).
    For the vault: the queue is part of the total (`SumsFit` of `Pause` and `Reopen`). -/
def NoHiddenRefusal : Prop := ∀ (dep : Deployment) (c : Chain) (vault k : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty vault) dep.progId 320 PVLT → ReceiptOf c dep.progId vault k →
  let shares := word c k 72
  let queued := word c k 88
  let total := word c vault 152
  let queue := word c vault 296
  shares ≤ total ∧ (0 < shares → shares + DEAD_SHARES ≤ total) ∧ queued ≤ queue ∧
  (queued = 0 → queue + shares ≤ total) ∧ queue ≤ total ∧ (queue ≠ 0 → 0 < total)

/-! ### The history sentences on small states, checked by hand

Cash `k` in the portfolio before the first deposit of `a` (first receipt: `a - 1000` shares):

| state | total | queue | receipts | `BooksAreSound` | `UnownedSharesStay` | `NoHiddenRefusal` |
|---|---|---|---|---|---|---|
| no vault yet | | | | nothing to say | nothing to say | nothing to say |
| just created | 0 | 0 | none | first case | asks nothing (total 0) | no receipt |
| first deposit | k + a | 0 | a - 1000 | (a - 1000) + 1000 <= k + a | unowned k + 1000 | 0 queued, fits |
| all have left | k + 1000 | 0 | none | 0 + 1000 <= k + 1000 | unowned still k + 1000 | no receipt |

After all have left a later deposit of `b` gets `b * total / value` shares, rounded down: the standing price, while the
dead shares are still worth something. At value 0 (losses took all) Op 2 of today's code refuses every deposit, and
the vault stays closed unless somebody gives its portfolio cash. Op 2's statement must say both.

### Only you can touch your receipt -/

/-- Whatever anybody does, in any op of this program or of another one: unless the owner signed that instruction, a
    receipt stays a receipt, with the same vault, owner, shares, queued shares, due date and cap. -/
def ReceiptKept : Prop := ∀ (dep : Deployment) (c c' : Chain) (e : TxEntry) (k : Pubkey), Reached entry dep c →
  EntryStep dep c e c' → IsRecord (c.acctOrEmpty k) dep.progId 152 PVLR →
  (∀ ms sg ix calls, e = .ours ms sg ix calls → byteArrayReadPubkey (c.acctOrEmpty k).data 40 ∉ sg) →
  IsRecord (c'.acctOrEmpty k) dep.progId 152 PVLR ∧
  byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = byteArrayReadPubkey (c.acctOrEmpty k).data 8 ∧
  byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = byteArrayReadPubkey (c.acctOrEmpty k).data 40 ∧
  word c' k 72 = word c k 72 ∧ word c' k 88 = word c k 88 ∧ word c' k 96 = word c k 96 ∧ word c' k 120 = word c k 120

end Draft
