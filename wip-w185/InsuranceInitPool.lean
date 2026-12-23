import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslCreateStepRun
import Percolator.Insurance.Audit.InsuranceRequest

/-!
# Insurance Op 0 and Op 7 `InitPool` (text, not proved)

Anybody can make a pool for a market: an insurance pool (op 0) or a buffer pool (op 7). The market says which: its
authority for that money is the address of the pool. The address contains the market and the two waiting times, so
whoever set the authority fixed them, and nobody can make the pool with other ones.
Accounts: pool (writable), payer (writable, signs), market, dex, mint, core program, System program.
Data: `[op, cooldown : u64, delay : u64]`.

**WARNING.** The pool accepts any program as Core: the one that owns the market and the dex that you name. The pool
keeps its address. Before you deposit, read `percolatorProg` in the pool and check that it is the Core you mean.

A new pool has no shares. The 1,000 first shares are locked by the first `Deposit`, not here.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool)

svm_call InitInsurance accounts InsuranceModule.InitPool entry InsuranceModule.dispatch opcode 0
  records pool : Pool, mkt : Percolator.Rec.Market, dex : Percolator.Rec.Dex

svm_call InitBuffer accounts InsuranceModule.InitPool entry InsuranceModule.dispatch opcode 7
  records pool : Pool, mkt : Percolator.Rec.Market, dex : Percolator.Rec.Dex

/-- What the address of a pool is made of. The tag is "insp" or "bufp". -/
def poolSeeds (tag : UInt32) (mkt : Pubkey) (cooldown delay : UInt64) : List UInt8 :=
  u32ToLeBytes tag ++ pubkeyToBytes mkt ++ u64ToLeBytes cooldown ++ u64ToLeBytes delay

/-- The longest cooldown and the longest delay, about 7 days. -/
def longestWait : Nat := 1_512_000

/-- A record of `program`, at least as long as `size`, with this mark. -/
def IsCoreRecord {R : Type} (a : AttemptAccount R) (program : Pubkey) (size : UInt64) (mark : UInt32) : Prop :=
  a.old.owner = program ∧ size.toNat ≤ a.old.data.size ∧ byteArrayReadU32 a.old.data 0 = mark

namespace InitInsurance
variable (d : InitInsurance)
def cooldown : UInt64 := byteArrayReadU64 d.ix 1
def delay : UInt64 := byteArrayReadU64 d.ix 9
def seeds : List UInt8 := poolSeeds 0x70736E69 d.mkt.key d.cooldown d.delay

/-- What is true of every call on Solana and that no caller chooses: the rent rate is a usual one, who pays is no
    deployed program, and the pool's address has no key, so it neither signed nor holds a program. -/
def OnChain : Prop :=
  UsualRent d.c.rent ∧ d.payer.old.executable = false ∧ d.pool.old.executable = false ∧ d.pool.key ∉ d.sg

def Allowed : Prop :=
  d.metas.length = 7 ∧ d.Distinct ∧ 17 ≤ d.ix.size ∧
  -- the market and its dex are Core's, and the market names this pool for its insurance
  IsCoreRecord d.mkt d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
  IsCoreRecord d.dex d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
  d.mkt.before.dex = d.dex.key ∧ d.mkt.before.insuranceAuth = d.pool.key ∧
  d.dex.before.quoteMint = d.mint.key ∧ d.mint.old.owner = splTokenProgId ∧
  d.cooldown.toNat ≤ longestWait ∧ d.delay.toNat ≤ longestWait ∧
  -- there is no pool yet at this address; SOL sent there before does not stand in the way
  AtCanonical d.seeds d.pid d.pool.key ∧ d.pool.writable ∧ Unused d.pool ∧
  d.payer.writable ∧ d.payer.signed ∧ CanPay d.payer (missing d.c.rent d.pool Pool.size) ∧
  d.sys.key = systemProgId
end InitInsurance

/-- 1. Exactly these calls succeed. So whoever the market's authority names, the pool can be made, by anybody. -/
def InitInsurance.OnlyAndAlwaysIfAllowed : Prop := ∀ d : InitInsurance, d.OnChain → (d.ok ↔ d.Allowed)

/-- 2. The new pool: 168 bytes, every field. It has no shares. -/
def InitInsurance.ExactlyThisPool : Prop := ∀ d : InitInsurance, d.ok →
  Pool.size = 168 ∧ IsRecord d.pool.new d.pid Pool.size Pool.marker ∧
  ∃ bump, CanonicalBump d.seeds d.pid d.pool.key bump ∧
    d.pool.after = { Pool.readBytes ByteArray.empty with
      bump, poolKind := 0, cooldownSlots := d.cooldown, totalShares := 0, percolatorProg := d.core.key
      dex := d.dex.key, market := d.mkt.key, quoteMint := d.mint.key, withdrawDelaySlots := d.delay
      marketId := d.mkt.before.marketId }

/-- 3. The payer pays what was missing for the pool's rent, and nothing else changes: only the pool and the payer. -/
def InitInsurance.PayerPaysTheRent : Prop := ∀ d : InitInsurance, d.ok →
  d.OnlyChanges [d.pool.key, d.payer.key] ∧
  New d.c.rent d.pid Pool.size d.pool ∧
  d.payer.committed = { d.payer.old with lamports := d.payer.committed.lamports } ∧
  d.payer.committed.lamports.toNat + missing d.c.rent d.pool Pool.size = d.payer.old.lamports.toNat

/-- 4. There are examples that work: with nothing at the address, and with SOL sent there before. -/
def InitInsurance.Works : Prop :=
  (∃ d : InitInsurance, d.OnChain ∧ d.ok ∧ d.pool.old.lamports = 0) ∧
  ∃ d : InitInsurance, d.OnChain ∧ d.ok ∧ d.pool.old.lamports ≠ 0

def InitInsurance.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ ExactlyThisPool ∧ PayerPaysTheRent ∧ Works

/-! The buffer pool (op 7) has the same four sentences. The differences: the tag is "bufp", the market names the pool in
`bufferAuth`, and `poolKind = 1`. -/
end Percolator.Insurance.Audit
