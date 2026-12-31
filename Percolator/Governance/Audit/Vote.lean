import LeanSVM.Verify.PromiseSyntax
import Percolator.Governance.Audit.Close
import Percolator.Governance.Audit.OpenRealm

/-!
# Ops 4 and 7: CastVote and CloseVoteRecord

All coins in an escrow vote yes on a proposal, once, and only while it has not passed. A vote locks the coins for one
whole voting period from the slot of the vote. The record of the vote prevents a second one; when the vote is over, the
voter closes it and gets its rent back. Data of both: only the op.
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

svm_call Vote accounts GovernanceModule.Vote entry dispatch opcode 4
  records proposal : GovProposal, escrow : VoteEscrow, record : VoteRecord, realm : GovRealm
svm_call CloseRecord accounts GovernanceModule.CloseRecord entry dispatch opcode 7
  records record : VoteRecord, proposal : GovProposal

/-! ### Vote -/

/-- What the address of a record is made of: "govr", the proposal and the voter. -/
def voteSeeds (proposal voter : Pubkey) : List UInt8 :=
  u32ToLeBytes TAG_GOV_VOTE ++ pubkeyToBytes proposal ++ pubkeyToBytes voter

/-- Lamports that the voter pays for the rent of the record. Lamports that were sent to its address first count. -/
def Vote.price (d : Vote) : Nat := missing d.c.rent d.record VoteRecord.size

/-- What the instruction asks for. The voter signs, voting is open and the proposal has not passed, and the escrow is
the voter's own and not empty. The realm is the proposal's.
The record is at the one address for this proposal and this voter, and nothing is there yet: that prevents a second
vote. If a record of an older proposal at this address is still there, the voter closes it first. That is always
possible (`CloseRecord.WhoCan`). -/
structure Vote.Allowed (d : Vote) : Prop where
  accounts : d.metas.length = 6 ∧ d.Distinct ∧ d.sys.key = systemProgId
  voter : d.voter.signed
  proposal : d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC
  isOpen : d.c.slot < d.proposal.before.votingEndSlot
  notPassed : d.proposal.before.passed = 0
  realm : IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧ d.proposal.before.realm = d.realm.key
  lockFits : d.c.slot.toNat + d.realm.before.votingPeriodSlots.toNat < 2 ^ 64
  escrow : d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC
  own : d.escrow.before.owner = d.voter.key ∧ d.escrow.before.realm = d.proposal.before.realm
  coins : 0 < d.escrow.before.amount ∧ d.proposal.before.yesVotes.toNat + d.escrow.before.amount.toNat < 2 ^ 64
  record : AtCanonical (voteSeeds d.proposal.key d.voter.key) d.pid d.record.key ∧ Unused d.record

/-- 1. No other vote is accepted. -/
def Vote.OnlyIf : Prop := ∀ d : Vote, d.ok → d.Allowed

/-- 2. Every such vote is accepted, if the voter can pay for the record. So nobody else can prevent it. On Solana an
account without a program in it is never executable; the model does not know that. -/
def Vote.Works : Prop := ∀ d : Vote, d.Allowed → d.record.writable → CanPay d.voter d.price → UsualRent d.c.rent →
  d.record.old.executable = false → d.voter.old.executable = false → d.ok

/-- 3. The yes votes grow by exactly the coins in the escrow. The escrow is locked for one whole voting period from
the slot of the vote, and longer if it already was. The record is new and says who voted on what. The voter pays its
rent and nothing more. Nothing else changes, in particular not the coins in the escrow, and the only program that is
called is the System program. -/
def Vote.Effect : Prop := ∀ d : Vote, d.ok →
  let p := d.proposal.before
  let stake := d.escrow.before
  d.proposal.after = { p with yesVotes := p.yesVotes + stake.amount } ∧ d.proposal.OnlyDataChanges ∧
  d.escrow.after = { stake with unlockSlot := max stake.unlockSlot (d.c.slot + d.realm.before.votingPeriodSlots) } ∧
  d.escrow.OnlyDataChanges ∧
  New d.c.rent d.pid VoteRecord.size d.record ∧ d.record.Survives ∧
  byteArrayReadU32 d.record.new.data 0 = VoteRecord.marker ∧
  d.record.after =
    { proposalId := p.proposalId, proposal := d.proposal.key, voter := d.voter.key, realm := p.realm } ∧
  Paid d.voter d.price ∧ d.OnlyChanges [d.proposal.key, d.escrow.key, d.record.key, d.voter.key] ∧
  ∀ call ∈ d.calls, call.programIs systemProgId

/-! ### Close the record of a vote -/

/-- One can still vote on the proposal that this record is about. While that is so, the record is what prevents a
second vote. A proposal with another number at the same address is another proposal. -/
def CloseRecord.StillOpen (d : CloseRecord) : Prop :=
  IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC ∧
  d.proposal.before.realm = d.record.before.realm ∧ d.proposal.before.proposalId = d.record.before.proposalId ∧
  d.c.slot < d.proposal.before.votingEndSlot

/-- What the program asks. Only the voter closes the record, and never while one can still vote. It does not matter what
became of the proposal: it passed, it failed, it was closed, or another one is now at its address. -/
structure CloseRecord.Allowed (d : CloseRecord) : Prop where
  accounts : d.metas.length = 3 ∧ d.Distinct
  record : d.record.writable ∧ IsRecord d.record.old d.pid VoteRecord.size VoteRecord.marker
  voter : d.voter.signed ∧ d.voter.writable ∧ d.record.before.voter = d.voter.key
  proposal : d.record.before.proposal = d.proposal.key
  over : ¬ d.StillOpen
  fits : d.voter.old.lamports.toNat + d.record.old.lamports.toNat < 2 ^ 64

/-- 4. A record can be closed exactly when this holds. -/
def CloseRecord.WhoCan : Prop := ∀ d : CloseRecord, d.ok ↔ d.Allowed

/-- 5. The rent goes to the voter. Nothing else changes, and no other program is called. -/
def CloseRecord.Effect : Prop := ∀ d : CloseRecord, d.ok →
  ClosedTo d.record d.voter ∧ d.OnlyChanges [d.record.key, d.voter.key] ∧ d.calls = []

def VotePromises : Prop :=
  Vote.OnlyIf ∧ Vote.Works ∧ Vote.Effect ∧ CloseRecord.WhoCan ∧ CloseRecord.Effect

/-- A vote and a record that is closed exist. -/
def VotePromisesNV : Prop := (∃ d : Vote, d.ok) ∧ ∃ d : CloseRecord, d.ok

end Percolator.Governance.Audit
