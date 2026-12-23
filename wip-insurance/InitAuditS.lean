import InitImplS
import LeanSVM.Verify.PromiseCreate
set_option autoImplicit false
namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool)
open Percolator.Core.Rec (Market)

/-- What the address of a pool is made of. -/
def poolSeeds (kind : PoolKind) (market : Pubkey) (cooldown delay : UInt64) : List UInt8 :=
  u32ToLeBytes kind.tag ++ pubkeyToBytes market ++ u64ToLeBytes cooldown ++ u64ToLeBytes delay

/-- A record of the program `core`: it has lamports, at least this size and this mark. -/
def IsRecordOf (core : Pubkey) (a : ChainAcct) (size : UInt64) (mark : UInt32) : Prop :=
  a.lamports ≠ 0 ∧ a.owner = core ∧ size.toNat ≤ a.data.size ∧ byteArrayReadU32 a.data 0 = mark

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
    each. It is not in use. So a stranger can create only the pool that the market has chosen, and harms nobody. -/
def Allowed : Prop :=
  d.metas.length = 7 ∧ 17 ≤ d.ix.size ∧ d.Distinct ∧
  d.cooldown ≤ MAX_COOLDOWN_SLOTS ∧ d.delay ≤ MAX_WITHDRAW_DELAY_SLOTS ∧
  AtCanonical d.seeds d.pid d.pool.key ∧ Unused d.pool ∧ d.pool.writable ∧ d.authority = d.pool.key ∧
  IsRecordOf d.core.key d.mkt.old Market.size Market.marker ∧ d.mkt.before.dex = d.dex.key ∧
  IsRecordOf d.core.key d.dex.old Percolator.Dex.size MAGIC_DEX ∧ d.dexBefore.quoteMint = d.mint.key ∧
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
