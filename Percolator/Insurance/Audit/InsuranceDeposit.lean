import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceStart
import LeanSVM.Verify.Transaction

/-! Promises of Op 1 `Deposit`, and of a failed call to any opcode. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule

/-- One attempted Deposit: any chain, program id, signers, data and called program. Accounts may repeat.
    ASSUMED (`rules`): the rules that Solana enforces on every program, not trust in the called one. Not covered: a
    deposit that another program makes for you, and what the rest of the transaction does. -/
structure Deposit where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
  (pool receipt owner dex mkt src mint vault token core : TxAccMeta)
  bounds : AgaveTxBounds c [pool, receipt, owner, dex, mkt, src, mint, vault, token, core] sg ix
  rules : CpiPolicyNested pid cpi ∧ PinnedUnlinked linked
  isDeposit : 0 < ix.size ∧ byteArrayRead ix 0 = 1

namespace Deposit
variable (d : Deposit)
def metas := [d.pool, d.receipt, d.owner, d.dex, d.mkt, d.src, d.mint, d.vault, d.token, d.core]
def ok : Prop := insCpiOkL d.c d.pid d.metas d.sg d.ix d.cpi d.linked = true
def after : Chain := runInsCpiL d.c d.pid d.metas d.sg d.ix d.cpi d.linked
def amount : Nat := (byteArrayReadU64 d.ix 1).toNat
def minShares : Nat := (byteArrayReadU64 d.ix 9).toNat
def poolAt (c : Chain) := InsPoolView.readBytes (c.acctOrEmpty d.pool.key).data
def receiptAt (c : Chain) := InsReceiptView.readBytes (c.acctOrEmpty d.receipt.key).data
def market := Market.readBytes (d.c.acctOrEmpty d.mkt.key).data
/-- The market's cash behind this pool before the call: its insurance (kind 0) or its buffer (kind 1). -/
def cash : Nat := (if (d.poolAt d.c).kind = 0 then d.market.insurance else d.market.buffer).toNat
def total (c : Chain) : Nat := (d.poolAt c).totalShares.toNat
def shares (c : Chain) : Nat := (d.receiptAt c).shares.toNat
/-- The new shares: pro rata, rounded down. The first depositor gets one per unit, less 1000. -/
def minted : Nat := if d.total d.c = 0 then d.amount - 1000 else d.amount * d.total d.c / d.cash
/-- The pool's new total. The first deposit locks 1000 shares, and one for each unit of cash that was there before. -/
def newTotal : Nat := if d.total d.c = 0 then d.cash + d.amount else d.total d.c + d.minted
/-- The new shares' part of the cash, once `amount` has arrived there. -/
def worth : Nat := d.minted * (d.cash + d.amount) / d.newTotal
/-- The receipt is marked as unused. -/
def unused : Prop := (d.receiptAt d.c).magic = 0
/-- The calls to other programs that a successful run made, in order, each as it was when it was made. -/
def calls (calls : List CpiCall) : Prop :=
  ∃ post, dispatch ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
    linkedCalleeProgs := d.linked } = .ok () post ∧ post.cpiCalls = calls

/-- 1. A deposit that succeeds has exactly ten accounts and at least 17 bytes of data, so `Deposit` covers every one
    that a transaction makes directly. -/
def NothingLeftOut : Prop := ∀ c pid ms sg ix cpi linked, AgaveTxBounds c ms sg ix →
  0 < ix.size → byteArrayRead ix 0 = 1 → insCpiOkL c pid ms sg ix cpi linked = true → ms.length = 10 ∧ 17 ≤ ix.size

/-- 2. The new shares are at least one and at least the minimum asked for, and the pool's total grows to match. Nothing
    else in the pool changes. With a minimum of 0, rounding can cost up to the price of a share plus one unit. -/
def FairPrice : Prop := ∀ d : Deposit, d.ok →
  0 < d.minted ∧ d.minShares ≤ d.minted ∧ (d.total d.c ≠ 0 → 0 < d.cash) ∧ d.total d.after = d.newTotal ∧
  d.poolAt d.after = { d.poolAt d.c with totalShares := (d.poolAt d.after).totalShares }

/-- 3. Valued pro rata at once, the new shares are never worth more than was paid, and the price of an old share does
    not fall. The first depositor gives up 1000. A later one loses only rounding: less than one unit plus the cash per
    share. This assumes that `amount` arrives in the market (see 6). Whether and when you can withdraw is Withdraw's
    promise. -/
def OnlyRoundingIsLost : Prop := ∀ d : Deposit, d.ok →
  d.worth ≤ d.amount ∧ (d.total d.c = 0 → d.worth + 1000 = d.amount) ∧
  (d.total d.c ≠ 0 → d.cash * d.newTotal ≤ (d.cash + d.amount) * d.total d.c ∧
    (d.amount - d.worth) * d.newTotal < d.newTotal + d.cash)

/-- 4. The owner signed, and afterwards the receipt belongs to that owner and this pool and holds the new shares on top
    of its old ones. A receipt that was in use already belonged to them. One marked as unused also signed, and held no
    shares or request. -/
def ReceiptIsTheOwners : Prop := ∀ d : Deposit, d.ok → d.owner.key ∈ d.sg ∧
  RecBound d.after d.pid d.receipt.key d.pool.key d.owner.key ∧ d.shares d.after = d.shares d.c + d.minted ∧
  (¬ d.unused → RecBound d.c d.pid d.receipt.key d.pool.key d.owner.key) ∧
  (d.unused → d.receipt.key ∈ d.sg ∧ let r := d.receiptAt d.c
    r.shares = 0 ∧ r.pending = 0 ∧ r.unlock = 0 ∧ r.requestSlot = 0 ∧ r.exitCap = 0)

/-- 5. The market has the address and the id that the pool recorded, and it is active. For an insurance pool, no
    insurance cash is lent out. Core is not this program itself.
    READ IN THE CODE, NOT PROVED: InitPool checked that the market names this pool as the one that may take the cash
    out, and Core does not change that while the market exists. This needs the real Core: InitPool accepts any program
    as Core, so look at which one the pool names. -/
def RightMarket : Prop := ∀ d : Deposit, d.ok →
  PoolBound d.c d.pid d.pool.key d.core.key d.dex.key d.mkt.key d.mint.key ∧
  insMktMatchesPool d.c d.pool.key d.mkt.key = true ∧
  d.market.status = STATUS_ACTIVE ∧ ((d.poolAt d.c).kind = 0 → d.market.insFronted = 0) ∧
  d.core.key ≠ d.pid

/-- 6. The only call is one to Core, which accepted it: move exactly `amount` from the source to a different vault
    account, for this market. Opcode 8 pays into the insurance and 24 into the buffer. Every account marked
    signer in the call also signed the transaction: only the owner is marked, and the owner signed (4). That the money
    then arrives is Core's promise, not this one: this holds for any program in Core's place, also one that moves
    nothing. -/
def AsksCoreForPayment : Prop := ∀ d : Deposit, d.ok →
  d.src.key ≠ d.vault.key ∧ (d.token.key = splTokenProgId ∨ d.token.key = splToken2022ProgId) ∧
  ∃ call, d.calls [call] ∧ call.Is d.core.key
    [(d.dex.key, true, false), (d.mkt.key, true, false), (d.owner.key, false, true), (d.src.key, true, false),
      (d.mint.key, false, false), (d.vault.key, true, false), (d.token.key, false, false)]
    ((if (d.poolAt d.c).kind = 0 then 8 else 24) :: u64ToLeBytes (byteArrayReadU64 d.ix 1))

/-- 7. The waiting time restarts, also for shares the receipt already held. A queued withdrawal stays as it was: the
    fields not named here keep their value. `minShares` can only go down here, unless the receipt was empty. -/
def WaitingTimeRestarts : Prop := ∀ d : Deposit, d.ok →
  let old := d.receiptAt d.c
  let new := d.receiptAt d.after
  new = { old with
    magic := new.magic, pool := new.pool, owner := new.owner, shares := new.shares
    depositSlot := d.c.slot, startSlot := d.c.slot
    minShares := if old.shares = 0 then new.shares else min old.minShares new.shares }

/-- 8. Of the pool and the receipt only the data may change, not its length. They keep their lamports, and they have
    some, so this instruction does not make them vanish. Padding and trailing bytes are not compared. -/
def AccountsStay : Prop := ∀ d : Deposit, d.ok → ∀ a ∈ [d.pool, d.receipt],
  let old := d.c.acctOrEmpty a.key
  let new := d.after.acctOrEmpty a.key
  new = { old with data := new.data } ∧ new.data.size = old.data.size ∧ old.lamports ≠ 0

/-- 9. Every other account of this program that has lamports, so every other pool and receipt, keeps its owner and data
    and loses no lamports, whatever is called. -/
def NothingElseChanges : Prop := ∀ (d : Deposit) k a, d.ok → k ≠ d.pool.key → k ≠ d.receipt.key →
  d.c.accts k = some a → a.owner = d.pid → a.lamports ≠ 0 →
  let new := d.after.acctOrEmpty k
  new.owner = d.pid ∧ new.data = a.data ∧ a.lamports ≤ new.lamports

/-- For the examples only: in Core's place, a program that accepts every call and moves nothing. The classic SPL Token
    program and System stay as the model has them. -/
def acceptsAll : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)

/-- An example that works, with `acceptsAll` as Core, cash in the market, and somebody else's receipt on the chain. -/
def Example : Prop := d.ok ∧ d.cpi = acceptsAll ∧ d.linked = [] ∧ 0 < d.cash ∧
  ∃ k a owner, k ≠ d.receipt.key ∧ owner ≠ d.owner.key ∧ d.c.accts k = some a ∧ a.lamports ≠ 0 ∧
    RecBound d.c d.pid k d.pool.key owner

/-- An ordinary deposit: an insurance pool that has shares, and a receipt that is in use. -/
def Ordinary : Prop := d.Example ∧ (d.poolAt d.c).kind = 0 ∧ d.market.insuranceAuth = d.pool.key ∧
  d.total d.c ≠ 0 ∧ ¬ d.unused

/-- 10. There is an example of an ordinary deposit that works, and one of a first deposit into a buffer pool, with an
    unused receipt. -/
def Works : Prop := (∃ d : Deposit, d.Ordinary) ∧
  ∃ d : Deposit, d.Example ∧ (d.poolAt d.c).kind = 1 ∧ d.market.bufferAuth = d.pool.key ∧ d.total d.c = 0 ∧ d.unused

/-- 11. An example: an ordinary deposit that works is refused if the only difference is that part of the insurance cash
    is lent out. It is also refused if the vault is its own source, which would look like a payment without one. -/
def Refused : Prop := ∃ d : Deposit, d.Ordinary ∧
  (∃ (c : Chain) (fronted : UInt64) (bounds : AgaveTxBounds c d.metas d.sg d.ix),
    let mkt := d.c.acctOrEmpty d.mkt.key
    let data := HandlerContract.patch mkt.data Market.insFrontedOff.toNat (u64ToLeBytes fronted)
    let lent : Deposit := { d with c, bounds }
    fronted ≠ 0 ∧ c = { d.c with accts := c.accts, keysConsistent := c.keysConsistent } ∧
    c.accts = (fun k => if k = d.mkt.key then some { mkt with data } else d.c.accts k) ∧ ¬ lent.ok) ∧
  ∃ bounds, let self : Deposit := { d with src := { d.src with key := d.vault.key }, bounds }
    ¬ self.ok

def Promises : Prop :=
  NothingLeftOut ∧ FairPrice ∧ OnlyRoundingIsLost ∧ ReceiptIsTheOwners ∧ RightMarket ∧ AsksCoreForPayment ∧
  WaitingTimeRestarts ∧ AccountsStay ∧ NothingElseChanges ∧ Works ∧ Refused
end Deposit

/-- A failed call, to any opcode, changes no account. -/
def FailedCallChangesNothing : Prop :=
  ∀ c pid ms sg ix cpi, insCpiOk c pid ms sg ix cpi = false → (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-- Every proved promise about the opcodes that call Core, and about a failed call to any opcode. -/
@[irreducible] def InsuranceCpiPromises : Prop :=
  Deposit.Promises ∧ Request.Promises ∧ Cancel.Promises ∧ Forfeit.Promises ∧ FailedCallChangesNothing ∧
  WithdrawCashOnlyAndBounds ∧ WithdrawRejectsInvalidCall ∧ WithdrawLive ∧ DelayedExitLive ∧
  DispatchRejectsUnknownOpcode ∧ InsOwnedTypedGenesis ∧ ShareLedgerGenesis ∧ OwnerOnlyReceiptFrame ∧
  EarningStartsNow ∧
  WithdrawCashOnlyAndBoundsNV ∧ WithdrawRejectsInvalidCallNV ∧ WithdrawLiveNV ∧ DelayedExitLiveNV ∧
  DispatchRejectsUnknownOpcodeNV ∧ InsOwnedTypedGenesisNV ∧ ShareLedgerGenesisNV ∧ OwnerOnlyReceiptFrameNV ∧
  EarningStartsNowNV

end Percolator.Insurance.Audit
