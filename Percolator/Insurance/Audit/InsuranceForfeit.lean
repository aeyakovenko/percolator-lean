import Percolator.Insurance.Audit.InsuranceRequest
import LeanSVM.Verify.Transaction

/-! Promises of Op 6 `Forfeit`. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule

/-- One attempted Forfeit: any chain, program id, signers, data and called program. Accounts may repeat. Not covered: a
    Forfeit that another program makes for you, and what the rest of the transaction does. -/
structure Forfeit where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
  (pool receipt owner mkt : TxAccMeta)
  bounds : AgaveTxBounds c [pool, receipt, owner, mkt] sg ix
  isForfeit : 0 < ix.size ∧ byteArrayRead ix 0 = 6

namespace Forfeit
variable (d : Forfeit)
def metas := [d.pool, d.receipt, d.owner, d.mkt]
def ok : Prop := insCpiOkL d.c d.pid d.metas d.sg d.ix d.cpi d.linked = true
def after : Chain := runInsCpiL d.c d.pid d.metas d.sg d.ix d.cpi d.linked
def poolAt (c : Chain) := InsPoolView.readBytes (c.acctOrEmpty d.pool.key).data
def receiptAt (c : Chain) := InsReceiptView.readBytes (c.acctOrEmpty d.receipt.key).data
/-- What all shares of the receipt are worth, measured as `RequestWithdraw` does it: their part of the pool's money,
    rounded down, with what the market has lent out. It is 0 when the pool's market is gone or replaced. -/
def worth : Nat := (d.receiptAt d.c).shares.toNat * (insPoolNav d.c d.pool.key d.mkt.key).toNat /
  (d.poolAt d.c).totalShares.toNat
/-- The accounts belong together: the owner's receipt in this pool, and the address of the pool's market. -/
def Bound : Prop := RecBound d.c d.pid d.receipt.key d.pool.key d.owner.key ∧
  let p := d.poolAt d.c
  PoolBound d.c d.pid d.pool.key p.core p.dex d.mkt.key p.quoteMint

/-- 1. A Forfeit that succeeds has exactly four accounts, so `Forfeit` covers every one that a transaction makes
    directly. Data after the first byte is ignored. -/
def NothingLeftOut : Prop := ∀ c pid ms sg ix cpi linked, AgaveTxBounds c ms sg ix →
  0 < ix.size → byteArrayRead ix 0 = 6 → insCpiOkL c pid ms sg ix cpi linked = true → ms.length = 4

/-- 2. Only the owner can give shares up: the owner signed, and the receipt, the pool and the market address belong
    together. -/
def OnlyTheOwner : Prop := ∀ d : Forfeit, d.ok → d.owner.key ∈ d.sg ∧ d.Bound

/-- 3. Only shares that are worth nothing can be given up: the pool's market is gone or replaced, or their part of the
    pool's money is less than one unit. Money that the market has lent to winners counts as the pool's. -/
def OnlyWorthless : Prop := ∀ d : Forfeit, d.ok → 0 < (d.receiptAt d.c).shares ∧ d.worth = 0

/-- 4. All shares of the receipt are gone, and so is an open request. The receipt can be closed. Nothing is paid.
    Explanation, not proved: in a live market you lose less than one unit for all your shares together. If you were the
    last holder, up to 1,000 units of rounding dust can stay with the 1,000 locked first shares. -/
def ReceiptIsEmpty : Prop := ∀ d : Forfeit, d.ok → d.receiptAt d.after = { d.receiptAt d.c with
  shares := 0, minShares := 0, pending := 0, requestSlot := 0, unlock := 0, exitCap := 0 }

/-- 5. The pool has exactly these shares fewer, and nothing else in it changes. So nobody else's part gets smaller. -/
def PoolHasFewer : Prop := ∀ d : Forfeit, d.ok →
  let old := d.poolAt d.c
  let new := d.poolAt d.after
  new = { old with totalShares := new.totalShares } ∧
  new.totalShares.toNat + (d.receiptAt d.c).shares.toNat = old.totalShares.toNat

/-- 6. Of the pool and the receipt only the data changes, not its length. They keep their lamports, and they have some.
    Padding is not compared. -/
def AccountsStay : Prop := ∀ d : Forfeit, d.ok → ∀ a ∈ [d.pool, d.receipt],
  let old := d.c.acctOrEmpty a.key
  let new := d.after.acctOrEmpty a.key
  new = { old with data := new.data } ∧ new.data.size = old.data.size ∧ old.lamports ≠ 0

/-- 7. Every other address stays exactly as it was, whether it holds an account or not. No money moves. Only an account
    without lamports can be gone: the runtime removes it. -/
def NothingElseChanges : Prop := ∀ (d : Forfeit) k, d.ok → k ≠ d.pool.key → k ≠ d.receipt.key →
  d.after.accts k = d.c.accts k ∨ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none

/-- 8. Nothing else can stand in the way, no waiting time either: it succeeds if 2 and 3 hold, the four accounts are
    different, the pool and the receipt are writable and have lamports, and the receipt does not hold more shares than
    the pool has. So a market that is gone never locks a receipt. -/
def OwnerCanForfeit : Prop := ∀ d : Forfeit, d.owner.key ∈ d.sg → d.Bound →
  (d.metas.map TxAccMeta.key).Nodup →
  (∀ a ∈ [d.pool, d.receipt], metaIsWritable d.metas a.key = true ∧ (d.c.acctOrEmpty a.key).lamports ≠ 0) →
  0 < (d.receiptAt d.c).shares → (d.receiptAt d.c).shares ≤ (d.poolAt d.c).totalShares → d.worth = 0 → d.ok

/-- 9. There are examples that work: with a market that is gone, and with a market that has no insurance left. -/
def Works : Prop := (∃ d : Forfeit, d.ok ∧ d.c.accts d.mkt.key = none) ∧
  ∃ d : Forfeit, d.ok ∧ insMktMatchesPool d.c d.pool.key d.mkt.key = true

/-- The two attempts are by the same owner, on the same accounts, at the same moment. -/
def SameAs (f : Forfeit) (r : Request) : Prop :=
  (r.c, r.pid, r.pool.key, r.receipt.key, r.owner.key, r.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key)

/-- 10. Whoever holds shares in a pool with a waiting time can do exactly one of two things with all of them: request
    them, or forfeit them. So nobody is stuck, and nobody can give up shares that a request would accept.
    `r` and `f` are the two attempts, by the same owner on the same accounts. Each is well formed: the owner signed,
    the accounts are different, writable where needed and have lamports. No request is open. Whoever has one can
    withdraw it later or cancel it. A pool without a waiting time has no requests, there `Withdraw` takes this place. -/
def RequestOrForfeit : Prop := ∀ (f : Forfeit) (r : Request),
  f.SameAs r →
  f.owner.key ∈ f.sg → r.owner.key ∈ r.sg → f.Bound → (f.metas.map TxAccMeta.key).Nodup →
  (∀ a ∈ [f.pool, f.receipt], metaIsWritable f.metas a.key = true ∧ (f.c.acctOrEmpty a.key).lamports ≠ 0) →
  metaIsWritable r.metas r.receipt.key = true → 9 ≤ r.ix.size → r.amount = (f.receiptAt f.c).shares →
  0 < (f.receiptAt f.c).shares → (f.receiptAt f.c).shares ≤ (f.poolAt f.c).totalShares →
  (f.receiptAt f.c).pending = 0 → 0 < (f.poolAt f.c).delay →
  f.c.slot.toNat + (f.poolAt f.c).delay.toNat < 2 ^ 64 → (r.ok ↔ ¬ f.ok)

/-- 11. An example of 10: all insurance is lent out at the moment. The shares can be requested, and not forfeited. -/
def LentIsNotLost : Prop := ∃ (f : Forfeit) (r : Request), f.SameAs r ∧ r.market.insurance = 0 ∧ r.ok ∧ ¬ f.ok

def Promises : Prop :=
  NothingLeftOut ∧ OnlyTheOwner ∧ OnlyWorthless ∧ ReceiptIsEmpty ∧ PoolHasFewer ∧ AccountsStay ∧ NothingElseChanges ∧
  OwnerCanForfeit ∧ Works ∧ RequestOrForfeit ∧ LentIsNotLost
end Forfeit
end Percolator.Insurance.Audit
