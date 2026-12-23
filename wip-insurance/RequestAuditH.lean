import LeanSVM.Verify.PromiseSyntax
import Percolator.InsuranceModule
import ExitImplS
import Percolator.Insurance.Impl.Records
import Percolator.Core.Records

/-! Promises of Op 4 `RequestWithdraw`. -/

set_option autoImplicit false

namespace Percolator.Insurance.New
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool Receipt)

/-- The market `m` is the one that the pool `p` was made for: not closed, and not replaced by a new one at the same
    address. -/
def IsMarketOf (p : Pool) (m : AttemptAccount Core.Rec.Market) : Prop :=
  m.old.owner = p.percolatorProg ∧ Core.Rec.Market.size.toNat ≤ m.old.data.size ∧
  byteArrayReadU32 m.old.data 0 = Core.Rec.Market.marker ∧ m.before.marketId = p.marketId

/-- The money behind the pool: the market's insurance with the part that is lent out (at most the largest number of 64
    bits), or its buffer. -/
def moneyBehind (p : Pool) (m : Core.Rec.Market) : Nat :=
  if p.poolKind = 0 then min (m.insurance.toNat + m.insFronted.toNat) (2 ^ 64 - 1) else m.buffer.toNat

svm_call Request accounts InsuranceModule.Request entry InsuranceModule.dispatchH opcode 4
  records pool : Pool, receipt : Receipt, mkt : Core.Rec.Market

namespace Request
variable (d : Request)
def amount : UInt64 := byteArrayReadU64 d.ix 1
/-- What the requested shares are worth now, rounded down. -/
def worth : Nat := d.amount.toNat * moneyBehind d.pool.before d.mkt.before / d.pool.before.totalShares.toNat

/-- The call is well formed: four different accounts, the owner signed, and their writable receipt, its pool and the
    address of the pool's market belong together. -/
def WellFormed : Prop :=
  d.metas.length = 4 ∧ 9 ≤ d.ix.size ∧ d.Distinct ∧ d.owner.signed ∧ d.receipt.writable ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key

/-- Who may request, and when. The market is there. At least one share is asked for, at most what the receipt holds, and
    the shares are worth something. The pool has a waiting time, and no other request is open: whoever wants to change a
    request cancels it first. The limit and the slot fit in 64 bits. The price, the state of the market and other
    people's requests do not matter. -/
def Allowed : Prop :=
  d.WellFormed ∧ IsMarketOf d.pool.before d.mkt ∧
  0 < d.amount ∧ d.amount ≤ d.receipt.before.shares ∧ d.pool.before.totalShares ≠ 0 ∧ 0 < d.worth ∧
  d.pool.before.withdrawDelaySlots ≠ 0 ∧ d.receipt.before.pendingWithdrawShares = 0 ∧
  d.worth < 2 ^ 64 ∧ d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat < 2 ^ 64
end Request

/-- 1. A request succeeds exactly when it is allowed. So only the owner can request, and nothing else can stop them. -/
def Request.OnlyAndAlwaysIfAllowed : Prop := Request.ExactlyThisManyAccounts ∧ ∀ d : Request, d.ok ↔ d.Allowed

/-- 2. The receipt holds the request, its slot, the slot at which the waiting time ends, and as a limit what the shares
    are worth now. The withdrawal pays at most the limit: gains after the request go to the others, while losses until
    the withdrawal are still yours. Everything else in the receipt stays, also the shares. -/
def Request.IsQueued : Prop := ∀ d : Request, d.ok →
  let new := d.receipt.after
  new = { d.receipt.before with
    pendingWithdrawShares := d.amount, withdrawRequestSlot := d.c.slot
    withdrawUnlockSlot := new.withdrawUnlockSlot, exitCapPayout := new.exitCapPayout } ∧
  new.withdrawUnlockSlot.toNat = d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat ∧
  new.exitCapPayout.toNat = d.worth

/-- 3. Nothing else changes: no money moves, no program is called, and of the receipt only the data changes. It is still
    a receipt. Bytes of it that no field names (4 to 7) are not compared. -/
def Request.NothingElse : Prop := ∀ d : Request, d.ok →
  d.OnlyChanges [d.receipt.key] ∧ d.receipt.OnlyDataChanges ∧
  IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧ d.calls = []

/-- 4. There are examples that work, for an insurance pool with money lent out and for a buffer pool. -/
def Request.Works : Prop := (∃ d : Request, d.ok ∧ d.pool.before.poolKind = 0 ∧ d.mkt.before.insFronted ≠ 0) ∧
  ∃ d : Request, d.ok ∧ d.pool.before.poolKind = 1

def Request.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ IsQueued ∧ NothingElse ∧ Works
end Percolator.Insurance.New
