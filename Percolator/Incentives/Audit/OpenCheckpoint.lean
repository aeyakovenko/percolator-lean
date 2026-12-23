import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.OpenCheckpoint

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The promises of op 13: the owner of a receipt opens its checkpoint, and pays for it. `Submit` asks for an existing one.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call OpenCheckpoint accounts OpenChkAcc entry entry opcode 13 records cfg : IncentiveConfig,
  target : IncentiveTarget, chk : ReceiptCheckpoint

/-! ### Op 13: open a checkpoint

One create, at the address of the config and the receipt, signed and paid by the receipt's owner. Data: `[13]`. -/

def OpenCheckpoint.Allowed (d : OpenCheckpoint) : Prop :=
  d.Distinct ∧ d.metas.length = 6 ∧ d.ix.size = 1 ∧ d.sys.key = systemProgId ∧ d.chk.writable ∧ d.owner.signed ∧
  d.owner.writable ∧
  ReceiptFits d.cfg d.target d.receipt.old.owner d.receipt.old.lamports d.receipt.old.data d.owner.key d.pid ∧
  AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.cfg.key ++ pubkeyToBytes d.receipt.key) d.pid
    d.chk.key ∧ Unused d.chk

def OpenCheckpoint.OnlyIf : Prop := ∀ d : OpenCheckpoint, d.ok → d.Allowed
/-- That the owner can pay the rent is asked here only: a success shows that they paid. -/
def OpenCheckpoint.Works : Prop := ∀ d : OpenCheckpoint,
  d.chk.old.executable = false → d.owner.old.executable = false → UsualRent d.c.rent →
  CanPay d.owner (missing d.c.rent d.chk ReceiptCheckpoint.size) → d.Allowed → d.ok

def OpenCheckpoint.Effect : Prop := ∀ d : OpenCheckpoint, d.ok →
  let k := d.chk.after
  New d.c.rent d.pid ReceiptCheckpoint.size d.chk ∧ d.chk.Survives ∧
  byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT ∧ k.cfg = d.cfg.key ∧ k.target = d.target.key ∧
  k.receiptKey = d.receipt.key ∧ k.owner = d.owner.key ∧ k.lastEpoch = 0 ∧ k.hasClaimed = 0 ∧ k.epochScore = 0 ∧
  k.lastCountedSlot = 0 ∧
  Paid d.owner (missing d.c.rent d.chk ReceiptCheckpoint.size) ∧ d.OnlyChanges [d.chk.key, d.owner.key]

end Percolator.Incentives
