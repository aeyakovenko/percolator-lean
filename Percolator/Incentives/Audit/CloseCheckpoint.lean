import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.CloseCheckpoint

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The promises of op 6 (`CloseReceiptCheckpoint`).
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call CloseCheckpoint accounts CloseChk entry entry opcode 6 records cfg : IncentiveConfig,
  chk : ReceiptCheckpoint

/-! ### Op 6: close a receipt checkpoint -/

def CloseCheckpoint.Allowed (d : CloseCheckpoint) : Prop :=
  let c := d.cfg.before
  let k := d.chk.before
  d.Distinct ∧ d.metas.length = 3 ∧ d.ix.size = 2 ∧ d.owner.signed ∧ d.owner.writable ∧ d.chk.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT ∧ k.cfg = d.cfg.key ∧ k.owner = d.owner.key ∧
  claimOpen c k.lastEpoch.toNat < 2 ^ 64 ∧
  claimOpen c k.lastEpoch.toNat ≤ d.c.slot.toNat ∧
  (k.hasClaimed = 1 ∨ k.epochScore = 0 ∨ byteArrayRead d.ix 1 = 1) ∧
  d.owner.old.lamports.toNat + d.chk.old.lamports.toNat < 2 ^ 64

def CloseCheckpoint.OnlyIf : Prop := ∀ d : CloseCheckpoint, d.ok → d.Allowed
def CloseCheckpoint.Works : Prop := ∀ d : CloseCheckpoint, d.Allowed → d.ok

def CloseCheckpoint.Effect : Prop := ∀ d : CloseCheckpoint, d.ok →
  d.chk.Closed ∧ d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.chk.old.lamports.toNat ∧
  d.owner.new = { d.owner.old with lamports := d.owner.new.lamports } ∧
  d.OnlyChanges [d.chk.key, d.owner.key]

end Percolator.Incentives
