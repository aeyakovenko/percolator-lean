import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.AddFirst

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The promises of op 5: while a distributor is being built, its config's key adds the first targets. The last one starts
it.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call AddFirst accounts FirstAcc entry entry opcode 5 records cfg : IncentiveConfig, target : IncentiveTarget

/-! ### Op 5: add a first target

Data: `[5, kind : u8, receiptProgram : 32, weight : u64, last : u8]`. The rewarded pool or vault is an account that is
only named: its key is the target's key, and it need not exist yet.

Whoever holds the config's key alone chooses the first targets and when the schedule starts. After the last one no
further target can be added this way. -/

def AddFirst.kind (d : AddFirst) : UInt8 := byteArrayRead d.ix 1
def AddFirst.weight (d : AddFirst) : UInt64 := byteArrayReadU64 d.ix 34
def AddFirst.last (d : AddFirst) : UInt8 := byteArrayRead d.ix 42

def AddFirst.Allowed (d : AddFirst) : Prop :=
  let c := d.cfg.before
  d.Distinct ∧ d.metas.length = 5 ∧ d.ix.size = 43 ∧ d.sys.key = systemProgId ∧ d.cfg.signed ∧
  d.cfg.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size BUILDING ∧ d.payer.signed ∧ d.payer.writable ∧
  d.target.writable ∧ Unused d.target ∧
  AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.rewarded.key) d.pid
    d.target.key ∧
  d.kind.toNat ≤ 2 ∧ 0 < d.weight.toNat ∧ 0 < c.initEpochMint.toNat * d.weight.toNat / FULL ∧
  c.targetCount.toNat < c.maxTargets.toNat ∧ c.weightReserve.toNat + d.weight.toNat ≤ FULL ∧ d.last.toNat ≤ 1

def AddFirst.OnlyIf : Prop := ∀ d : AddFirst, d.ok → d.Allowed
/-- That the payer can pay the rent is asked here only: a success shows that they paid. -/
def AddFirst.Works : Prop := ∀ d : AddFirst, d.target.old.executable = false → d.payer.old.executable = false →
  UsualRent d.c.rent → CanPay d.payer (missing d.c.rent d.target IncentiveTarget.size) → d.Allowed → d.ok

def AddFirst.Effect : Prop := ∀ d : AddFirst, d.ok →
  let c := d.cfg.before
  let c' := d.cfg.after
  let t := d.target.after
  New d.c.rent d.pid IncentiveTarget.size d.target ∧ d.target.Survives ∧
  byteArrayReadU32 d.target.new.data 0 = TARGET ∧ t.cfg = d.cfg.key ∧ t.targetKind = d.kind ∧
  t.targetKey = d.rewarded.key ∧ t.receiptProgram = byteArrayReadPubkey d.ix 2 ∧ t.activeWeight = d.weight ∧
  t.pendingWeight = 0 ∧ t.pendingActivateEpoch = 0 ∧ t.pendingPropId = 0 ∧ t.payer = d.payer.key ∧
  c'.targetCount.toNat = c.targetCount.toNat + 1 ∧
  c'.weightReserve.toNat = c.weightReserve.toNat + d.weight.toNat ∧
  byteArrayReadU32 d.cfg.new.data 0 = (if d.last = 1 then CONFIG else BUILDING) ∧
  c'.genesisSlot = (if d.last = 1 then d.c.slot else 0) ∧
  c' = { c with version := 1, pad := 0, reservedHead := 0, targetCount := c'.targetCount,
                weightReserve := c'.weightReserve, genesisSlot := c'.genesisSlot } ∧
  d.cfg.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.target IncentiveTarget.size) ∧
  d.OnlyChanges [d.cfg.key, d.target.key, d.payer.key]

end Percolator.Incentives
