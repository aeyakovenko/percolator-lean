import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords
import Percolator.GovernanceModule

/-!
# Op 3: CreateProposal

A proposal says what should change, and until when the coins of the realm can vote on it. Data: the op, the kind of
action, the kind of target, the new value (8 bytes), the target (32 bytes), the receipt program (32 bytes).
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

svm_call Propose accounts GovernanceModule.Propose entry dispatch opcode 3
  records realm : GovRealm, proposal : GovProposal

/-- The four kinds of proposals. -/
def IsKind (kind : UInt8) : Prop := kind = ADD_TARGET ∨ kind = SET_WEIGHT ∨ kind = SET_RATE ∨ kind = VETO

/-- What the instruction asks for. No key of the realm, no coins and no other proposal are needed: anyone can open a
proposal at any time, for the rent of its account. So a list of proposals can be filled with junk. That does not change
any vote or what passes. -/
structure Propose.Allowed (d : Propose) : Prop where
  accounts : d.metas.length = 3 ∧ d.Distinct
  data : 75 ≤ d.ix.size ∧ IsKind (byteArrayRead d.ix 1)
  realm : d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC
  /-- An unused account of this program that signs, so nobody can write over the proposal of somebody else. -/
  proposal : d.proposal.signed ∧ d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size 0
  mint : d.realm.before.mint = d.mint.key ∧ 82 ≤ d.mint.old.data.size ∧ 0 < d.mint.old.splSupply
  /-- The end of the vote does not wrap past the largest slot, and the numbers of proposals do not start again. -/
  fits : d.c.slot.toNat + d.realm.before.votingPeriodSlots.toNat < 2 ^ 64 ∧
    d.realm.before.nextProposalId.toNat + 1 < 2 ^ 64

/-- 1. A proposal can be opened exactly when this holds. -/
def Propose.WhoCan : Prop := ∀ d : Propose, d.ok ↔ d.Allowed

/-- 2. The new proposal holds exactly what the instruction says, has no votes, and has not passed. It can be voted on
for the whole voting period of its realm, counted from now: the period comes from the realm, not from the instruction.
Its number is the next one of the realm, so no two proposals of a realm have the same number. The recorded supply is the
number of coins that exist now. Burning coins during the vote does not lower the majority that `FinalizeProposal` asks
for, and minting coins raises it: it takes the larger of the recorded supply and the supply at that time. Nothing else
changes, in particular no other proposal and nothing else in the realm, and no other program is called. -/
def Propose.Effect : Prop := ∀ d : Propose, d.ok →
  d.proposal.after =
    { magic := GOV_PROP_MAGIC, passed := 0, realm := d.realm.key, proposalId := d.realm.before.nextProposalId
      actionKind := byteArrayRead d.ix 1, targetKind := byteArrayRead d.ix 2, newValue := byteArrayReadU64 d.ix 3
      targetKey := byteArrayReadPubkey d.ix 11, receiptProgram := byteArrayReadPubkey d.ix 43
      votingEndSlot := d.c.slot + d.realm.before.votingPeriodSlots, snapshotSupply := d.mint.old.splSupply
      yesVotes := 0 } ∧
  d.realm.after = { d.realm.before with nextProposalId := d.realm.before.nextProposalId + 1 } ∧
  d.proposal.OnlyDataChanges ∧ d.realm.OnlyDataChanges ∧ d.OnlyChanges [d.realm.key, d.proposal.key] ∧ d.calls = []

def ProposePromises : Prop := Propose.WhoCan ∧ Propose.Effect

/-- A proposal that is opened exists. -/
def ProposePromisesNV : Prop := ∃ d : Propose, d.ok

end Percolator.Governance.Audit
