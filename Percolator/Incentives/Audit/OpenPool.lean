import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.OpenPool

The promises of op 1 (`InitEpochPool`): anybody can open the pool of the current epoch of a target with a weight, and
pays for it. A planned weight that has taken force becomes the target's weight then, and the reserve holds only that
much.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call OpenPool accounts PoolAcc entry entry opcode 1 records cfg : IncentiveConfig, target : IncentiveTarget,
  pool : EpochPool

/-! ### Op 1: open the pool of the current epoch -/

def OpenPool.epoch (d : OpenPool) : Nat := (byteArrayReadU64 d.ix 1).toNat
def OpenPool.weight (d : OpenPool) : Nat :=
  let t := d.target.before
  (inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch d.epoch).toNat
def OpenPool.rate (d : OpenPool) : Nat :=
  let c := d.cfg.before
  (inForce c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch d.epoch).toNat
def OpenPool.cap (d : OpenPool) : Nat := scheduled d.cfg.before d.epoch * d.rate / FULL * d.weight / FULL

/-- The target's planned weight has taken force by the epoch of the call. -/
def OpenPool.Due (d : OpenPool) : Prop :=
  let t := d.target.before
  t.pendingActivateEpoch ≠ 0 ∧ t.pendingActivateEpoch.toNat ≤ d.epoch

/-- A target with no weight in force has no pool, except the one pool that takes a cut to nothing, so that the share
comes back. So a target that can still be vetoed has none.

The last line never refuses a pool in a history: see `ReserveCoversCut` in Percolator/Incentives/Audit/History.lean. -/
def OpenPool.Allowed (d : OpenPool) : Prop :=
  let c := d.cfg.before
  let t := d.target.before
  d.Distinct ∧ d.metas.length = 5 ∧ d.ix.size = 9 ∧ d.sys.key = systemProgId ∧ d.pool.writable ∧
  d.payer.signed ∧ d.payer.writable ∧ d.cfg.writable ∧ d.target.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧ IsRecord d.target.old d.pid IncentiveTarget.size TARGET ∧
  d.target.before.cfg = d.cfg.key ∧
  AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes d.target.key ++ u64ToLeBytes (byteArrayReadU64 d.ix 1))
    d.pid d.pool.key ∧
  Unused d.pool ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧ d.epoch = epochAt c d.c.slot ∧
  c.initEpochMint ≤ c.terminalEpochMint ∧ d.rate ≤ FULL ∧ (0 < d.weight ∨ d.Due) ∧ d.weight ≤ FULL ∧
  (d.Due → reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch - t.pendingWeight.toNat ≤
    c.weightReserve.toNat)

def OpenPool.OnlyIf : Prop := ∀ d : OpenPool, d.ok → d.Allowed
/-- That the payer can pay the rent is asked here only: a success shows that they paid. -/
def OpenPool.Works : Prop := ∀ d : OpenPool, d.pool.old.executable = false → d.payer.old.executable = false →
  UsualRent d.c.rent → CanPay d.payer (missing d.c.rent d.pool EpochPool.size) → d.Allowed → d.ok

def OpenPool.Effect : Prop := ∀ d : OpenPool, d.ok →
  let p := d.pool.after
  New d.c.rent d.pid EpochPool.size d.pool ∧ d.pool.Survives ∧ byteArrayReadU32 d.pool.new.data 0 = POOL ∧
  p.cfg = d.cfg.key ∧
  p.target = d.target.key ∧ p.epoch = byteArrayReadU64 d.ix 1 ∧ p.epochMintCap.toNat = d.cap ∧
  p.totalScore = 0 ∧ p.totalMinted = 0 ∧
  Paid d.payer (missing d.c.rent d.pool EpochPool.size) ∧
  d.OnlyChanges [d.pool.key, d.payer.key, d.cfg.key, d.target.key]

/-- If the plan has taken force, the planned weight becomes the target's weight, nothing is planned any more, and the
reserve holds only the new weight. If not, both records stay as they are. -/
def OpenPool.Settles : Prop := ∀ d : OpenPool, d.ok →
  let c := d.cfg.before
  let t := d.target.before
  (d.Due → d.target.after = { t with activeWeight := t.pendingWeight, pendingWeight := 0, pendingActivateEpoch := 0 } ∧
    d.cfg.after.weightReserve.toNat + reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch =
      c.weightReserve.toNat + t.pendingWeight.toNat ∧
    d.cfg.after = { c with weightReserve := d.cfg.after.weightReserve }) ∧
  (¬d.Due → d.target.after = t ∧ d.cfg.after = c) ∧ d.cfg.OnlyDataChanges ∧ d.target.OnlyDataChanges

end Percolator.Incentives
