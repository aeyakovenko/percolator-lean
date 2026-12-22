import Percolator.Insurance.Audit.InsuranceCpi

/-! Promises of Op 1 `Deposit`, and of a failed call to any opcode. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule

/-- A call to another program: which program, the bytes sent, and each account as `(key, writable, signer)`. -/
structure Call where
  program : Pubkey
  data : List UInt8
  accounts : List (Pubkey × Bool × Bool)

/-- The calls a finished run made, in order. The runtime records a call only when the callee accepted it.
    LIMIT: the record holds pointers, so this reads the memory at the end of the run, not at the time of the call. A
    program that overwrote its call data afterwards would be described wrongly. The handlers here do not do that. -/
def callsOf (post : SvmState) : List Call := post.cpiTrace.map fun inv =>
  { program := readPubkey post inv.progKeyPtr
    data := memReadBytes post.mem inv.dataPtr inv.dataLen.toNat
    accounts := (decodeCpiMetas post.mem inv.metasPtr inv.metasLen.toNat).map fun m =>
      (readPubkey post m.pubkeyPtr, m.isWritable, m.isSigner) }

/-- One attempted Deposit: any chain, program id, signers, data and called program. Accounts may repeat. -/
structure Deposit where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
  (pool receipt owner dex mkt src mint vault token core : TxAccMeta) (rest : List TxAccMeta)
  bounds : AgaveTxBounds c (pool :: receipt :: owner :: dex :: mkt :: src :: mint :: vault :: token :: core :: rest)
    sg ix
  isDeposit : 0 < ix.size ∧ byteArrayRead ix 0 = 1

namespace Deposit
variable (d : Deposit)
def metas := d.pool :: d.receipt :: d.owner :: d.dex :: d.mkt :: d.src :: d.mint :: d.vault :: d.token ::
  d.core :: d.rest
def ok : Prop := insCpiOk d.c d.pid d.metas d.sg d.ix d.cpi = true
def after : Chain := runInsCpi d.c d.pid d.metas d.sg d.ix d.cpi
/-- The pool and the receipt hold lamports before the call. -/
def funded : Prop := (d.c.acctOrEmpty d.pool.key).lamports ≠ 0 ∧ (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0
def amount : Nat := (byteArrayReadU64 d.ix 1).toNat
def minShares : Nat := (byteArrayReadU64 d.ix 9).toNat
def poolAt (c : Chain) := InsPoolView.readBytes (c.acctOrEmpty d.pool.key).data
def receiptAt (c : Chain) := InsReceiptView.readBytes (c.acctOrEmpty d.receipt.key).data
def market := Market.readBytes (d.c.acctOrEmpty d.mkt.key).data
/-- The market's cash behind this pool before the call. -/
def cash : Nat := (if (d.poolAt d.c).kind = 0 then d.market.insurance else d.market.buffer).toNat
def total (c : Chain) : Nat := (d.poolAt c).totalShares.toNat
def shares (c : Chain) : Nat := (d.receiptAt c).shares.toNat
/-- The new shares: pro rata, rounded down. The first depositor gets one per unit, less 1000. -/
def minted : Nat := if d.total d.c = 0 then d.amount - 1000 else d.amount * d.total d.c / d.cash
/-- The pool's new total. The first deposit locks 1000 shares, and one for each unit of cash that was there before. -/
def newTotal : Nat := if d.total d.c = 0 then d.cash + d.amount else d.total d.c + d.minted
/-- The new shares' part of the cash, once `amount` has arrived there. -/
def worth : Nat := d.minted * (d.cash + d.amount) / d.newTotal
/-- The receipt was never used. -/
def unused : Prop := (d.receiptAt d.c).magic = 0
/-- The calls of a successful run. -/
def calls (calls : List Call) : Prop :=
  ∃ post, dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi) = .ok () post ∧
    callsOf post = calls

/-- 1. A deposit that succeeds has all ten accounts and both numbers, so `Deposit` covers every one. -/
def NothingLeftOut : Prop := ∀ c pid ms sg ix cpi, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
  insCpiOk c pid ms sg ix cpi = true → 10 ≤ ms.length ∧ 17 ≤ ix.size

/-- 2. The receipt gets the new shares, at least one and at least the minimum asked for. The pool's total grows
    to match, and nothing else in the pool changes. With a minimum of 0, rounding can cost up
    to the price of a share. -/
def FairPrice : Prop := ∀ d : Deposit, d.ok →
  0 < d.minted ∧ d.minShares ≤ d.minted ∧ (d.total d.c ≠ 0 → 0 < d.cash) ∧
  (d.funded → d.shares d.after = d.shares d.c + d.minted ∧ d.total d.after = d.newTotal ∧
    d.poolAt d.after = { d.poolAt d.c with totalShares := (d.poolAt d.after).totalShares })

/-- 3. Taking the shares out again at once never gives more than was paid, so nobody else loses. The first depositor
    gives up 1000. A later one loses only rounding: less than one unit plus the cash per share, so at most
    one unit while there is no more cash than shares. This assumes that `amount` arrives in the market (see 6). -/
def OnlyRoundingIsLost : Prop := ∀ d : Deposit, d.ok →
  d.worth ≤ d.amount ∧ (d.total d.c = 0 → d.worth + 1000 = d.amount) ∧
  (d.total d.c ≠ 0 → (d.amount - d.worth) * d.newTotal < d.newTotal + d.cash ∧
    (d.cash ≤ d.newTotal → d.amount ≤ d.worth + 1))

/-- 4. The owner signed, and the shares go to a receipt of that owner for this pool. An unused receipt also
    signed, and it was empty. -/
def ReceiptIsTheOwners : Prop := ∀ d : Deposit, d.ok → d.owner.key ∈ d.sg ∧
  (d.c.acctOrEmpty d.receipt.key).owner = d.pid ∧
  (d.c.acctOrEmpty d.receipt.key).data.size = InsRecOff.size.toNat ∧
  (¬ d.unused → RecBound d.c d.pid d.receipt.key d.pool.key d.owner.key) ∧
  (d.unused → d.receipt.key ∈ d.sg ∧ let r := d.receiptAt d.c
    r.shares = 0 ∧ r.pending = 0 ∧ r.unlock = 0 ∧ r.requestSlot = 0 ∧ r.exitCap = 0)

/-- 5. The money is for the market that the pool was made for, while it is active, and no insurance cash is lent out. -/
def RightMarket : Prop := ∀ d : Deposit, d.ok →
  PoolBound d.c d.pid d.pool.key d.core.key d.dex.key d.mkt.key d.mint.key ∧
  insMktMatchesPool d.c d.pool.key d.mkt.key = true ∧
  d.market.status = STATUS_ACTIVE ∧ ((d.poolAt d.c).kind = 0 → d.market.insFronted = 0)

/-- 6. Core is asked once to move exactly `amount` from the source to a different vault account, for this market, and
    it accepted. Only the owner is marked as signer, and the owner signed, so no program address signs.
    That the money then arrives is Core's promise, not this one: this holds for any program in Core's place, also one
    that accepts and moves nothing. -/
def AsksCoreForPayment : Prop := ∀ d : Deposit, d.ok →
  d.src.key ≠ d.vault.key ∧ (d.token.key = splTokenProgId ∨ d.token.key = splToken2022ProgId) ∧
  d.calls [{
    program := (d.poolAt d.c).core
    data := poolDepositOp (d.poolAt d.c).kind :: u64ToLeBytes (byteArrayReadU64 d.ix 1)
    accounts := [((d.poolAt d.c).dex, true, false), ((d.poolAt d.c).market, true, false), (d.owner.key, false, true),
      (d.src.key, true, false), ((d.poolAt d.c).quoteMint, false, false), (d.vault.key, true, false),
      (d.token.key, false, false)] }]

/-- 7. The waiting time restarts, also for shares the receipt already held. A queued withdrawal stays as it was: the
    fields not named here keep their value. `minShares` can only go down here, unless the receipt was empty. -/
def WaitingTimeRestarts : Prop := ∀ d : Deposit, d.ok → d.funded →
  let old := d.receiptAt d.c
  let new := d.receiptAt d.after
  new = { old with
    magic := MAGIC_INS_RECPT, pool := d.pool.key, owner := d.owner.key, shares := new.shares
    depositSlot := d.c.slot, startSlot := d.c.slot
    minShares := if old.shares = 0 then new.shares else min old.minShares new.shares }

/-- 8. The pool and the receipt still belong to this program and keep their length. -/
def AccountsStay : Prop := ∀ d : Deposit, d.ok → d.funded → ∀ a ∈ [d.pool, d.receipt],
  (d.after.acctOrEmpty a.key).owner = d.pid ∧
  (d.after.acctOrEmpty a.key).data.size = (d.c.acctOrEmpty a.key).data.size

/-- 9. No other pool or receipt changes, whatever is called. Shown for transactions that pass no account twice
    (`LocalTxSetup`), for accounts with lamports, and for pools whose Core is not this very program. -/
def NothingElseChanges : Prop := ∀ (d : Deposit) k a, d.ok → LocalTxSetup d.c d.metas d.sg d.ix d.pid →
  d.pid ≠ d.core.key → k ≠ d.pool.key → k ≠ d.receipt.key →
  d.c.accts k = some a → a.owner = d.pid → a.lamports ≠ 0 →
  (d.after.acctOrEmpty k).owner = d.pid ∧ (d.after.acctOrEmpty k).data = a.data

/-- 10. A normal deposit works, and so does a first one into a buffer pool with an unused receipt. The normal one is
    refused while part of the cash is lent out, and also if the vault is its own source, which would look like
    a payment without one. The proof puts a program in Core's place that accepts every call and moves nothing. -/
def DepositWorks : Prop := ∃ normal lent self first : Deposit,
  normal.ok ∧ normal.funded ∧ normal.total normal.c ≠ 0 ∧ (normal.poolAt normal.c).kind = 0 ∧
  (lent.pid, lent.sg, lent.ix, lent.cpi, lent.metas) = (normal.pid, normal.sg, normal.ix, normal.cpi, normal.metas) ∧
  lent.poolAt lent.c = normal.poolAt normal.c ∧ lent.cash = normal.cash ∧
  lent.market.insFronted ≠ 0 ∧ ¬ lent.ok ∧
  (self.c, self.pid, self.sg, self.ix, self.cpi) = (normal.c, normal.pid, normal.sg, normal.ix, normal.cpi) ∧
  self.metas = normal.metas.set 5 { normal.src with key := normal.vault.key } ∧ ¬ self.ok ∧
  first.ok ∧ first.funded ∧ first.unused ∧ first.total first.c = 0 ∧ (first.poolAt first.c).kind = 1

def Promises : Prop :=
  NothingLeftOut ∧ FairPrice ∧ OnlyRoundingIsLost ∧ ReceiptIsTheOwners ∧ RightMarket ∧ AsksCoreForPayment ∧
  WaitingTimeRestarts ∧ AccountsStay ∧ NothingElseChanges ∧ DepositWorks
end Deposit

/-- A failed call, to any opcode, changes no account. -/
def FailedCallChangesNothing : Prop :=
  ∀ c pid ms sg ix cpi, insCpiOk c pid ms sg ix cpi = false → (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-- Every proved promise about the opcodes that call Core, and about a failed call to any opcode. -/
@[irreducible] def InsuranceCpiPromises : Prop :=
  Deposit.Promises ∧ FailedCallChangesNothing ∧ WithdrawCashOnlyAndBounds ∧
  WithdrawRejectsInvalidCall ∧ WithdrawLive ∧ DelayedExitLive ∧ DispatchRejectsUnknownOpcode ∧
  InsOwnedTypedGenesis ∧ ShareLedgerGenesis ∧ OwnerOnlyReceiptFrame ∧
  WithdrawCashOnlyAndBoundsNV ∧ WithdrawRejectsInvalidCallNV ∧ WithdrawLiveNV ∧ DelayedExitLiveNV ∧
  DispatchRejectsUnknownOpcodeNV ∧ InsOwnedTypedGenesisNV ∧ ShareLedgerGenesisNV ∧ OwnerOnlyReceiptFrameNV

end Percolator.Insurance.Audit
