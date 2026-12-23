import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.CloseApplied

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The promises of op 7 (`CloseAppliedProposal`).
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call CloseApplied accounts CloseAcc entry entry opcode 7 records applied : AppliedProposal

/-! ### Op 7: close an applied marker -/

def CloseApplied.Allowed (d : CloseApplied) : Prop :=
  let m := d.applied.before
  d.Distinct ∧ d.metas.length = 2 ∧ d.ix.size = 1 ∧ d.applied.writable ∧ d.payer.writable ∧
  IsRecord d.applied.old d.pid AppliedProposal.size MARKER ∧
  m.closeSlot.toNat ≤ d.c.slot.toNat ∧ d.payer.key = m.payer ∧
  d.payer.old.lamports.toNat + d.applied.old.lamports.toNat < 2 ^ 64

def CloseApplied.OnlyIf : Prop := ∀ d : CloseApplied, d.ok → d.Allowed
def CloseApplied.Works : Prop := ∀ d : CloseApplied, d.Allowed → d.ok

def CloseApplied.Effect : Prop := ∀ d : CloseApplied, d.ok →
  d.applied.Closed ∧ d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.applied.old.lamports.toNat ∧
  d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧
  d.OnlyChanges [d.applied.key, d.payer.key]

end Percolator.Incentives
