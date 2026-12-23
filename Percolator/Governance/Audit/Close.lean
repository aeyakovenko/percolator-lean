import LeanSVM.Verify.PromiseSyntax
import Percolator.Governance.Audit.OpenRealm

/-!
# Ops 7 and 9: CloseVoteEscrow and CloseProposal

A close pays the whole rent of an account out and leaves nothing at its address. Data of both: only the op.
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

svm_call CloseEscrow accounts GovernanceModule.CloseEscrow entry dispatch opcode 7 records escrow : VoteEscrow
svm_call CloseProposal accounts GovernanceModule.CloseProposal entry dispatch opcode 9
  records proposal : GovProposal, realm : GovRealm

/-- `closed` is closed, and `receiver` got exactly its lamports. Nothing else of `receiver` changes. -/
def ClosedTo {R S : Type} (closed : AttemptAccount R) (receiver : AttemptAccount S) : Prop :=
  closed.Closed ∧ receiver.new = { receiver.old with lamports := receiver.new.lamports } ∧
  receiver.new.lamports.toNat = receiver.old.lamports.toNat + closed.old.lamports.toNat

/-! ### Close an escrow -/

/-- What the program asks. The owner signs, the escrow holds no coins, and its lock is over. So no coins are lost with
it, and nobody else can close it. The last line always holds on Solana, where all lamports together fit in 64 bits. -/
structure CloseEscrow.Allowed (d : CloseEscrow) : Prop where
  accounts : d.metas.length = 2 ∧ d.Distinct
  owner : d.owner.signed ∧ d.owner.writable ∧ d.escrow.before.owner = d.owner.key
  escrow : d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC
  empty : d.escrow.before.amount = 0
  over : d.escrow.before.unlockSlot ≤ d.c.slot
  fits : d.owner.old.lamports.toNat + d.escrow.old.lamports.toNat < 2 ^ 64

/-- 1. An escrow can be closed exactly when this holds. -/
def CloseEscrow.WhoCan : Prop := ∀ d : CloseEscrow, d.ok ↔ d.Allowed

/-- 2. The rent goes to the owner. Nothing else changes, and no other program is called. -/
def CloseEscrow.Effect : Prop := ∀ d : CloseEscrow, d.ok →
  ClosedTo d.escrow d.owner ∧ d.OnlyChanges [d.escrow.key, d.owner.key] ∧ d.calls = []

/-! ### Close a proposal -/

/-- What the program asks. The proposal can no longer pass: one voting period after its voting ended, nobody can
finalize it any more. One that passed never closes, also not after a veto, so other programs can rely on it. A veto
closes also after it passed: it has done its work. Nobody has to sign. -/
structure CloseProposal.Allowed (d : CloseProposal) : Prop where
  accounts : d.metas.length = 3 ∧ d.Distinct
  proposal : d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC
  realm : IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧ d.proposal.before.realm = d.realm.key
  failed : d.proposal.before.passed = 0 ∨ d.proposal.before.actionKind = VETO
  over : d.proposal.before.votingEndSlot.toNat + d.realm.before.votingPeriodSlots.toNat ≤ d.c.slot.toNat
  receiver : d.receiver.writable
  fits : d.receiver.old.lamports.toNat + d.proposal.old.lamports.toNat < 2 ^ 64

/-- 3. A proposal can be closed exactly when this holds, by anybody. -/
def CloseProposal.WhoCan : Prop := ∀ d : CloseProposal, d.ok ↔ d.Allowed

/-- 4. Who closes a proposal says who receives its rent. That is the reward for cleaning up: the rent does not go back
to who opened the proposal. Nothing else changes, and no other program is called. -/
def CloseProposal.Effect : Prop := ∀ d : CloseProposal, d.ok →
  ClosedTo d.proposal d.receiver ∧ d.OnlyChanges [d.proposal.key, d.receiver.key] ∧ d.calls = []

def ClosePromises : Prop :=
  CloseEscrow.WhoCan ∧ CloseEscrow.Effect ∧ CloseProposal.WhoCan ∧ CloseProposal.Effect

/-- An escrow and a proposal that are closed exist. -/
def ClosePromisesNV : Prop := (∃ d : CloseEscrow, d.ok) ∧ ∃ d : CloseProposal, d.ok

end Percolator.Governance.Audit
