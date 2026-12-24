import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.AddTarget

The promises of op 9: anybody can apply a passed proposal for a new target before it expires, and pays for the
target's record.

The record is its own mark. It is at the one address of the config and the rewarded key, and this op creates it only
while that address is unused. To add it a second time from the same proposal, the record would first have to go. Only
`VetoAdd` closes it, with a vetoed proposal that names the record's key and has the number the record stores. That is
the proposal that was applied, because Governance uses a number once in a realm, or a proposal of another kind, which
`VetoAdd` refuses; and a vetoed proposal is never passed again. These are rules of the governance program.
Percolator's keeps them (`OneTargetPerProposal` in `History`). A new proposal can add the same key after a veto.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call AddTarget accounts AddAcc entry entry opcode 9 records cfg : IncentiveConfig, prop : GovProposal,
  target : IncentiveTarget

/-- A passed proposal of this distributor's governance, not expired. -/
def AddTarget.Passed (d : AddTarget) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  d.prop.old.owner = c.govProgram ∧ d.prop.old.data.size = GovProposal.size.toNat ∧ d.prop.old.lamports ≠ 0 ∧
  p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = PASSED ∧ d.c.slot.toNat < applyDeadline c p

def AddTarget.Allowed (d : AddTarget) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  d.Distinct ∧ d.metas.length = 6 ∧ d.ix.size = 1 ∧ d.sys.key = systemProgId ∧ d.cfg.writable ∧ d.payer.signed ∧
  d.payer.writable ∧ d.target.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧ d.Passed ∧
  p.actionKind = ADD_TARGET ∧ d.rewarded.key = p.targetKey ∧
  AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.rewarded.key) d.pid
    d.target.key ∧
  Unused d.target ∧
  p.newValue.toNat ≤ FULL ∧ p.targetKind.toNat ≤ 2 ∧
  c.targetCount.toNat < c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧
  c.weightReserve.toNat + p.newValue.toNat ≤ FULL ∧
  1 ≤ c.activationDelayEpochs.toNat ∧ 0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧
  applyDeadline c p < 2 ^ 64 ∧ epochAt c d.c.slot + c.activationDelayEpochs.toNat < 2 ^ 64

def AddTarget.OnlyIf : Prop := ∀ d : AddTarget, d.ok → d.Allowed
/-- That the payer can pay the rent is asked here only: a success shows that they paid. -/
def AddTarget.Works : Prop := ∀ d : AddTarget, d.target.old.executable = false → d.payer.old.executable = false →
  UsualRent d.c.rent → CanPay d.payer (missing d.c.rent d.target IncentiveTarget.size) → d.Allowed → d.ok

def AddTarget.Effect : Prop := ∀ d : AddTarget, d.ok →
  let c := d.cfg.before
  let p := d.prop.before
  let t := d.target.after
  New d.c.rent d.pid IncentiveTarget.size d.target ∧ d.target.Survives ∧
  byteArrayReadU32 d.target.new.data 0 = TARGET ∧ t.cfg = d.cfg.key ∧ t.targetKey = d.rewarded.key ∧
  t.receiptProgram = p.receiptProgram ∧ t.targetKind = p.targetKind ∧ t.activeWeight = 0 ∧
  t.pendingWeight = p.newValue ∧
  t.pendingActivateEpoch.toNat = epochAt c d.c.slot + c.activationDelayEpochs.toNat ∧
  t.pendingPropId = p.proposalId ∧ t.payer = d.payer.key ∧
  d.cfg.after.targetCount.toNat = c.targetCount.toNat + 1 ∧
  d.cfg.after.weightReserve.toNat = c.weightReserve.toNat + p.newValue.toNat ∧
  d.cfg.after = { c with targetCount := d.cfg.after.targetCount, weightReserve := d.cfg.after.weightReserve } ∧
  d.cfg.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.target IncentiveTarget.size) ∧
  d.OnlyChanges [d.cfg.key, d.payer.key, d.target.key]

/-- The config stays a config. -/
def AddTarget.KeepsMarkers : Prop := ∀ d : AddTarget, d.ok →
  byteArrayReadU32 d.cfg.new.data 0 = CONFIG

end Percolator.Incentives
