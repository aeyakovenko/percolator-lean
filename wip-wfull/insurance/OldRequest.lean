import Percolator.Insurance.Audit.InsuranceCpi
import LeanSVM.Verify.Transaction

/-! Promises of Op 4 `RequestWithdraw`. -/

namespace Percolator.Insurance.Old
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-- One attempted RequestWithdraw: any chain, program id, signers, data and called program. Accounts may repeat. Not
    covered: a request that another program makes for you, and what the rest of the transaction does. -/
structure Request where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
  (pool receipt owner mkt : TxAccMeta)
  bounds : AgaveTxBounds c [pool, receipt, owner, mkt] sg ix
  isRequest : 0 < ix.size ∧ byteArrayRead ix 0 = 4

namespace Request
variable (d : Request)
def metas := [d.pool, d.receipt, d.owner, d.mkt]
def ok : Prop := insCpiOkL d.c d.pid d.metas d.sg d.ix d.cpi d.linked = true
def after : Chain := runInsCpiL d.c d.pid d.metas d.sg d.ix d.cpi d.linked
def amount : UInt64 := byteArrayReadU64 d.ix 1
def pool0 := InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data
def receiptAt (c : Chain) := InsReceiptView.readBytes (c.acctOrEmpty d.receipt.key).data
def market := Market.readBytes (d.c.acctOrEmpty d.mkt.key).data
/-- The money behind the pool: the market's insurance with the part that is lent out (kind 0, at most the largest
    number of 64 bits), or its buffer. -/
def money : Nat := if d.pool0.kind = 0 then min (d.market.insurance.toNat + d.market.insFronted.toNat) (2 ^ 64 - 1)
  else d.market.buffer.toNat
/-- What the shares are worth now, rounded down. -/
def worth : Nat := d.amount.toNat * d.money / d.pool0.totalShares.toNat
/-- The accounts belong together: the owner's receipt in this pool, and the pool's own market, which still exists. -/
def Bound : Prop := RecBound d.c d.pid d.receipt.key d.pool.key d.owner.key ∧
  PoolBound d.c d.pid d.pool.key d.pool0.core d.pool0.dex d.mkt.key d.pool0.quoteMint ∧
  insMktMatchesPool d.c d.pool.key d.mkt.key = true

/-- 1. A request that succeeds has exactly four accounts and at least 9 bytes of data, so `Request` covers every one
    that a transaction makes directly. Data after the ninth byte is ignored. -/
def NothingLeftOut : Prop := ∀ c pid ms sg ix cpi linked, AgaveTxBounds c ms sg ix →
  0 < ix.size → byteArrayRead ix 0 = 4 → insCpiOkL c pid ms sg ix cpi linked = true → ms.length = 4 ∧ 9 ≤ ix.size

/-- 2. Only the owner can request: the owner signed, and the receipt, the pool and the market belong together. -/
def OnlyTheOwner : Prop := ∀ d : Request, d.ok → d.owner.key ∈ d.sg ∧ d.Bound

/-- 3. At least one share is requested and at most what the receipt holds. The pool has a waiting time, and no other
    request was open: whoever wants to change a request cancels it first. -/
def OneRequestAtATime : Prop := ∀ d : Request, d.ok →
  0 < d.amount ∧ d.amount ≤ (d.receiptAt d.c).shares ∧ 0 < d.pool0.delay ∧ (d.receiptAt d.c).pending = 0

/-- 4. The receipt holds the request, the slot of the request, the slot at which the waiting time ends, and as a limit
    what the shares are worth now, which is not 0. The withdrawal pays at most the limit: gains after the request go to
    the others, while losses until the withdrawal are still yours. Everything else in the receipt stays, also the
    shares. -/
def RequestIsQueued : Prop := ∀ d : Request, d.ok →
  let new := d.receiptAt d.after
  new = { d.receiptAt d.c with
    pending := d.amount, requestSlot := d.c.slot, unlock := new.unlock, exitCap := new.exitCap } ∧
  new.unlock.toNat = d.c.slot.toNat + d.pool0.delay.toNat ∧
  0 < d.pool0.totalShares ∧ new.exitCap.toNat = d.worth ∧ 0 < d.worth

/-- 5. Of the receipt only the data changes, not its length. It keeps its lamports, and it has some. Padding is not
    compared. -/
def ReceiptStays : Prop := ∀ d : Request, d.ok →
  let old := d.c.acctOrEmpty d.receipt.key
  let new := d.after.acctOrEmpty d.receipt.key
  new = { old with data := new.data } ∧ new.data.size = old.data.size ∧ old.lamports ≠ 0

/-- 6. Every other address stays exactly as it was, whether it holds an account or not. No money moves. Only an account
    without lamports can be gone: the runtime removes it. -/
def NothingElseChanges : Prop := ∀ (d : Request) k, d.ok → k ≠ d.receipt.key →
  d.after.accts k = d.c.accts k ∨ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none

/-- 7. Nothing else can stand in the way: a request succeeds if 2 and 3 hold, the four accounts are different, the
    pool and the receipt have lamports, the receipt is writable, the shares are worth something, and the limit and the
    slot fit in 64 bits. The price, the state of the market and other people's requests do not matter. -/
def OwnerCanRequest : Prop := ∀ d : Request, 9 ≤ d.ix.size → d.owner.key ∈ d.sg → d.Bound →
  (d.metas.map TxAccMeta.key).Nodup → metaIsWritable d.metas d.receipt.key = true →
  (d.c.acctOrEmpty d.pool.key).lamports ≠ 0 → (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0 →
  0 < d.amount → d.amount ≤ (d.receiptAt d.c).shares → 0 < d.pool0.delay → (d.receiptAt d.c).pending = 0 →
  0 < d.pool0.totalShares → 0 < d.worth → d.worth < 2 ^ 64 →
  d.c.slot.toNat + d.pool0.delay.toNat < 2 ^ 64 → d.ok

/-- 8. There are examples that work, for an insurance pool with money lent out and for a buffer pool. -/
def Works : Prop := (∃ d : Request, d.ok ∧ d.pool0.kind = 0 ∧ d.market.insFronted ≠ 0) ∧
  ∃ d : Request, d.ok ∧ d.pool0.kind = 1

def Promises : Prop :=
  NothingLeftOut ∧ OnlyTheOwner ∧ OneRequestAtATime ∧ RequestIsQueued ∧ ReceiptStays ∧ NothingElseChanges ∧
  OwnerCanRequest ∧ Works
end Request
end Percolator.Insurance.Old
