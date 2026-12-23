import WithdrawDsl
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceClose
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.HandlerMeetsCreate
set_option autoImplicit false
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
def withdrawGate (kind : PoolKind) : PdaGate (Fin Withdraw.count) :=
  (poolSigns kind).storedBump Withdraw.pool Rec.Pool.bumpOff
def rows : CheckedDispatch.OpcodeRows := [(0, initInsuranceEntry), (7, initBufferEntry),
  (2, withdrawInsuranceEntry), (8, withdrawBufferEntry)]
def dispatch2 (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)
theorem table : dispatch2 = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl
end Percolator.InsuranceModule
namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Percolator.Core.Rec (Market)

/-- The one condition that refuses Token-2022: the token program of every pool is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- What the address of a pool is made of. -/
def poolSeeds (kind : PoolKind) (market : Pubkey) (cooldown delay : UInt64) : List UInt8 :=
  u32ToLeBytes kind.tag ++ pubkeyToBytes market ++ u64ToLeBytes cooldown ++ u64ToLeBytes delay

/-- A record of the program `core`: it has lamports, at least this size and this mark. -/
def IsRecordOf (core : Pubkey) (a : ChainAcct) (size : UInt64) (mark : UInt32) : Prop :=
  a.lamports ≠ 0 ∧ a.owner = core ∧ size.toNat ≤ a.data.size ∧ byteArrayReadU32 a.data 0 = mark

svm_call Withdraw (kind : PoolKind) accounts InsuranceModule.Withdraw entry InsuranceModule.dispatch2
  opcode kind.withdrawOp records pool : Pool, receipt : Receipt, mkt : Market

namespace Withdraw
variable {kind : PoolKind} (d : Withdraw kind)
/-- The shares that you give up, and the least that you accept for them. -/
def shares : Nat := (byteArrayReadU64 d.ix 1).toNat
def least : Nat := (byteArrayReadU64 d.ix 9).toNat
def total : Nat := d.pool.before.totalShares.toNat
def requested : Nat := d.receipt.before.pendingWithdrawShares.toNat
/-- A pool with a waiting time for withdrawals pays only requested shares. -/
def waits : Prop := d.pool.before.withdrawDelaySlots ≠ 0
/-- The cash of this pool that is in the market now. Money that the market has lent to winners is not in it. -/
def cash : Nat := match kind with
  | .insurance => d.mkt.before.insurance.toNat
  | .buffer => d.mkt.before.buffer.toNat
open Classical in
/-- Your share of the cash, rounded down. After a request: never more than the same part of the limit that the request
    fixed. -/
noncomputable def payout : Nat :=
  let part := d.shares * d.cash / d.total
  if d.waits then min part (d.shares * d.receipt.before.exitCapPayout.toNat / d.requested) else part

/-- The pool signs with its own address: the one of its kind, market, two waiting times and stored bump. -/
def PoolCanSign : Prop :=
  let p := d.pool.before
  DslPdaExt.IsProgramAddress (poolSeeds kind p.market p.cooldownSlots p.withdrawDelaySlots) p.bump d.pid d.pool.key

/-- The receipt, the pool and the other accounts belong together. Core is another program: one that calls itself is no
    Core. -/
def Bound : Prop :=
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key ∧
  d.pool.before.dex = d.dex.key ∧ d.pool.before.quoteMint = d.mint.key ∧
  d.pool.before.percolatorProg = d.core.key ∧ d.core.key ≠ d.pid ∧
  d.pool.before.poolKind = kind.byte ∧ d.PoolCanSign

/-- The pool's market is there: not closed, and not replaced by a new one at the same address. -/
def MarketLives : Prop :=
  IsRecordOf d.core.key d.mkt.old Market.size Market.marker ∧ d.mkt.before.marketId = d.pool.before.marketId

/-- The call is well formed: ten different accounts, writable where needed, and the owner signed. -/
def WellFormed : Prop :=
  d.metas.length = 10 ∧ 17 ≤ d.ix.size ∧ d.Distinct ∧ d.owner.signed ∧ d.Bound ∧
  (d.pool.writable ∧ d.receipt.writable ∧ d.dex.writable ∧ d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable) ∧
  TokenProgramAllowed d.token.key

/-- At least one share, at most what the receipt holds. The waiting time after the last deposit is over. In a pool with
    a waiting time for withdrawals: at most what was requested, and that time is over. -/
def Due : Prop :=
  0 < d.shares ∧ d.shares ≤ d.receipt.before.shares.toNat ∧ d.receipt.before.shares.toNat ≤ d.total ∧
  (d.pool.before.cooldownSlots ≠ 0 →
    d.receipt.before.lastDepositSlot.toNat + d.pool.before.cooldownSlots.toNat ≤ d.c.slot.toNat) ∧
  (d.waits → d.shares ≤ d.requested ∧ d.receipt.before.withdrawUnlockSlot ≤ d.c.slot)

/-- Who may withdraw, and when. You name the least that you accept, at least 1: if it would be less, you are refused. -/
def Allowed : Prop := d.WellFormed ∧ d.MarketLives ∧ d.Due ∧ 0 < d.least ∧ d.least ≤ d.payout

/-- What Core is asked: the accounts (writable, signer) and the data. Only the pool signs. -/
def asked : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, true, false), (d.mkt.key, true, false), (d.pool.key, false, true), (d.dest.key, true, false),
   (d.mint.key, false, false), (d.vault.key, true, false), (d.token.key, false, false)]
noncomputable def request : List UInt8 :=
  poolWithdrawOp kind.byte :: u64ToLeBytes (UInt64.ofNat d.payout)

/-- Core accepts this payment. When it asks, the pool and the receipt have their new data, of the same length, and
    everything else is as it was. The accounts that Core may write to are not programs. -/
def CoreAccepts : Prop :=
  (∀ a ∈ [d.dex.old, d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    Accepts d.cpi d.core.key d.request d.asked c₁
end Withdraw

/-- 1. Only the owner can withdraw, and only when it is allowed. So shares are never given up for nothing. When it is
    allowed and Core accepts, it succeeds. -/
def Withdraw.OnlyAndAlwaysIfAllowed : Prop := Withdraw.ExactlyThisManyAccounts ∧
  ∀ {kind} (d : Withdraw kind), (d.ok → d.Allowed) ∧ (d.Allowed → d.CoreAccepts → d.ok)

/-- 2. Core is asked once, for exactly the payout, to the account that you named. The pool signs, and nobody else. -/
def Withdraw.PaysThePayout : Prop := ∀ {kind} (d : Withdraw kind), d.ok → ∃ made, d.calls = [made] ∧
  made.Is d.core.key d.asked d.request

/-- 3. The pool has exactly these shares fewer. Nothing else of it changes, and it is still a pool. -/
def Withdraw.PoolHasFewer : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.pool.after = { d.pool.before with totalShares := d.pool.after.totalShares } ∧
  d.pool.after.totalShares.toNat + d.shares = d.total ∧
  d.pool.OnlyDataChanges ∧ IsRecord d.pool.new d.pid Pool.size Pool.marker

/-- 4. The receipt has exactly these shares fewer. In a pool with a waiting time, the request and its limit shrink with
    them, so nothing can be used twice, and a request that is used up is gone. The reward time goes on. -/
def Withdraw.ReceiptHasFewer : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  let old := d.receipt.before
  let new := d.receipt.after
  let used := new.pendingWithdrawShares = 0
  let rest := { old with shares := new.shares, minShares := min old.minShares new.shares }
  new.shares.toNat + d.shares = old.shares.toNat ∧
  d.receipt.OnlyDataChanges ∧ IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧
  (¬ d.waits → new = rest) ∧
  (d.waits → new.pendingWithdrawShares.toNat + d.shares = d.requested ∧
    new = { rest with
      pendingWithdrawShares := new.pendingWithdrawShares, exitCapPayout := new.exitCapPayout
      withdrawRequestSlot := if used then 0 else old.withdrawRequestSlot
      withdrawUnlockSlot := if used then 0 else old.withdrawUnlockSlot } ∧
    new.exitCapPayout.toNat = if used then 0 else
      old.exitCapPayout.toNat - d.shares * old.exitCapPayout.toNat / d.requested)

/-- 5. Those who stay do not lose: if Core takes exactly the payout from the cash, the cash for each share is not lower
    afterwards. -/
def Withdraw.OthersDoNotLose : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.payout ≤ d.cash ∧ d.cash * (d.total - d.shares) ≤ (d.cash - d.payout) * d.total

/-- 6. No other account of this program loses anything: its data and owner stay, and it has no fewer lamports. (A called
    program may give lamports to an account that you pass to it.) -/
def Withdraw.NothingElseOfOurs : Prop := ∀ {kind} (d : Withdraw kind) k, d.ok → k ≠ d.pool.key → k ≠ d.receipt.key →
  let old := d.c.acctOrEmpty k
  let new := d.committed.acctOrEmpty k
  old.owner = d.pid → new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

/-- The two attempts are by the same owner, on the same accounts, at the same moment. -/
def Withdraw.SameAs {kind} (w : Withdraw kind) (f : Forfeit) : Prop :=
  (w.c, w.pid, w.pool.key, w.receipt.key, w.owner.key, w.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key)

/-- 7. In a pool without a waiting time nobody is stuck. Whoever holds shares, once the time after the last deposit is
    over, can withdraw all of them for at least 1, or forfeit them, or money of the pool is lent out at the moment, and
    they can do it when it is repaid. `w` and `f` are well formed attempts for all shares, and Core accepts a
    payment. (`LiveChain`: no account is stored without lamports. Solana guarantees it at the start of a
    transaction; an earlier instruction of the same one can leave such an account.) -/
def Withdraw.NobodyIsStuck : Prop := ∀ {kind} (w : Withdraw kind) (f : Forfeit), w.SameAs f →
  w.WellFormed → w.Due → ¬ w.waits → w.shares = w.receipt.before.shares.toNat → w.least = 1 →
  (0 < w.payout → w.CoreAccepts) → LiveChain w.c →
  f.owner.key ∈ f.sg → (f.metas.map TxAccMeta.key).Nodup → (∀ a ∈ [f.pool, f.receipt], metaIsWritable f.metas a.key) →
  w.ok ∨ f.ok ∨
    w.MarketLives ∧ w.payout = 0 ∧ kind = .insurance ∧ w.mkt.before.insFronted ≠ 0

/-- 8. There are examples that work, for both kinds, with a waiting time and without, and while money is lent out.
    (Core is a stand-in there, that accepts and moves no money.) -/
def Withdraw.Works : Prop :=
  (∀ kind, (∃ d : Withdraw kind, d.ok ∧ d.waits) ∧ ∃ d : Withdraw kind, d.ok ∧ ¬ d.waits) ∧
  ∃ d : Withdraw .insurance, d.ok ∧ d.mkt.before.insFronted ≠ 0

/-! ## `InitPool`: opcode 0 for an insurance pool, 7 for a buffer pool -/

svm_call InitPool (kind : PoolKind) accounts InsuranceModule.InitPool entry InsuranceModule.dispatch2
  opcode kind.initOp records pool : Pool, mkt : Market

namespace InitPool
variable {kind : PoolKind} (d : InitPool kind)
/-- The two waiting times, in slots: after a deposit, and after a request to withdraw. 0 means none. -/
def cooldown : UInt64 := byteArrayReadU64 d.ix 1
def delay : UInt64 := byteArrayReadU64 d.ix 9
def seeds : List UInt8 := poolSeeds kind d.mkt.key d.cooldown d.delay
def dexBefore := Dex.readBytes d.dex.old.data
/-- The account that the market allows to take this kind of money out. -/
def authority : Pubkey := match kind with
  | .insurance => d.mkt.before.insuranceAuth
  | .buffer => d.mkt.before.bufferAuth

/-- Who may create a pool, and when: anybody, for the market that already names this address as the one that may take
    the money out. The address is the one of the kind, the market and the two waiting times, of at most about a week
    each. It is not in use. Token-2022 is refused. So a stranger can create only the pool that the market has chosen,
    and harms nobody. -/
def Allowed : Prop :=
  d.metas.length = 7 ∧ 17 ≤ d.ix.size ∧ d.Distinct ∧
  d.cooldown ≤ MAX_COOLDOWN_SLOTS ∧ d.delay ≤ MAX_WITHDRAW_DELAY_SLOTS ∧
  AtCanonical d.seeds d.pid d.pool.key ∧ Unused d.pool ∧ d.pool.writable ∧ d.authority = d.pool.key ∧
  IsRecordOf d.core.key d.mkt.old Market.size Market.marker ∧ d.mkt.before.dex = d.dex.key ∧
  IsRecordOf d.core.key d.dex.old Percolator.Dex.size MAGIC_DEX ∧ d.dexBefore.quoteMint = d.mint.key ∧
  TokenProgramAllowed d.mint.old.owner ∧
  d.payer.signed ∧ d.payer.writable ∧ d.sys.key = systemProgId
end InitPool

/-- 1. Creating a pool succeeds only when it is allowed. It also succeeds then, if the payer can pay the missing rent.
    (Solana's rent rate is a usual one, and neither the payer nor the
    new address is a program.) -/
def InitPool.OnlyAndAlwaysIfAllowed : Prop := InitPool.ExactlyThisManyAccounts ∧
  ∀ {kind} (d : InitPool kind), (d.ok → d.Allowed) ∧
    (d.Allowed → CanPay d.payer (missing d.c.rent d.pool Pool.size) → UsualRent d.c.rent →
      d.pool.old.executable = false → d.payer.old.executable = false → d.ok)

/-- 2. The pool is new, belongs to this program and has its rent. It names the market with its id, its DEX, its token
    and Core as they are now, and holds 0 shares. The stored bump is the one of its address. -/
def InitPool.WritesThePool : Prop := ∀ {kind} (d : InitPool kind), d.ok →
  New d.c.rent d.pid Pool.size d.pool ∧ ∃ bump, CanonicalBump d.seeds d.pid d.pool.key bump ∧
    d.pool.after = { bump, poolKind := kind.byte, reserved := 0, cooldownSlots := d.cooldown, totalShares := 0,
                     percolatorProg := d.core.key, dex := d.dex.key, market := d.mkt.key, quoteMint := d.mint.key,
                     withdrawDelaySlots := d.delay, marketId := d.mkt.before.marketId } ∧
    byteArrayReadU32 d.pool.new.data 0 = Pool.marker

/-- 3. The payer pays exactly the missing rent. Nothing else changes. -/
def InitPool.PayerPays : Prop := ∀ {kind} (d : InitPool kind), d.ok →
  Paid d.payer (missing d.c.rent d.pool Pool.size) ∧ d.OnlyChanges [d.pool.key, d.payer.key]

/-- 4. There are examples that work, for both kinds, also when somebody sent lamports to the address before. -/
def InitPool.Works : Prop := ∀ kind, (∃ d : InitPool kind, d.ok) ∧ ∃ d : InitPool kind, d.ok ∧ d.pool.old.lamports ≠ 0

end Percolator.Insurance.Audit
