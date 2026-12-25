import LeanSVM.Verify.PromiseHistory
import Percolator.Governance.Audit.Close
import Percolator.Governance.Audit.Decide
import Percolator.Governance.Audit.Lock
import Percolator.Governance.Audit.Propose
import Percolator.Governance.Audit.Vote
import Percolator.OnlyItSigns

/-!
# Over any history

Any sequence of whole transactions, of this and of other programs, and the passing of time. The program starts on a
chain where it owns no account.
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- `c` is a chain that Governance can be in. It is not deployed at the address of the token program. -/
def OnChain (dep : Deployment) (c : Chain) : Prop := Reached dispatch dep c ∧ dep.progId ≠ splTokenProgId

/-- Anything may happen between `c` and `c'`. -/
def Leads (dep : Deployment) (c c' : Chain) : Prop := ∃ between, HistoryPath (EntryStep dep) c between c'

def IsRealm (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid GovRealm.size GOV_REALM_MAGIC
def IsProposal (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid GovProposal.size GOV_PROP_MAGIC
def IsEscrow (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid VoteEscrow.size GOV_ESCROW_MAGIC
def IsVote (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid VoteRecord.size VoteRecord.marker

def realmAt (c : Chain) (k : Pubkey) : GovRealm := GovRealm.readBytes (c.acctOrEmpty k).data
def proposalAt (c : Chain) (k : Pubkey) : GovProposal := GovProposal.readBytes (c.acctOrEmpty k).data
def escrowAt (c : Chain) (k : Pubkey) : VoteEscrow := VoteEscrow.readBytes (c.acctOrEmpty k).data
def voteAt (c : Chain) (k : Pubkey) : VoteRecord := VoteRecord.readBytes (c.acctOrEmpty k).data

/-! ### Every instruction -/

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (dep : Deployment) (c : Chain) (entry : TxEntry)
    (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- 1. Every call of the program that succeeds is one of these ten. So the sentences about them (`Effect`) say
everything that the program can do. Everything else is refused: no data, another first byte, another number of
accounts. -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
  (data : ByteArray) (calls : List CpiCall), dep.entrypoint = dispatch →
  EntryStep dep c (.ours ms signers data calls) c' →
  let entry : TxEntry := .ours ms signers data calls
  (∃ d : OpenRealm, Ran d dep c entry c') ∨ (∃ d : LockCoins, Ran d dep c entry c') ∨
  (∃ d : UnlockCoins, Ran d dep c entry c') ∨ (∃ d : Propose, Ran d dep c entry c') ∨
  (∃ d : Vote, Ran d dep c entry c') ∨ (∃ d : Finalize, Ran d dep c entry c') ∨
  (∃ d : CloseEscrow, Ran d dep c entry c') ∨ (∃ d : CloseRecord, Ran d dep c entry c') ∨
  (∃ d : CloseProposal, Ran d dep c entry c') ∨ (∃ d : Veto, Ran d dep c entry c')

/-! ### Stakes -/

/-- 2. Nothing changes an escrow, no call of this program and none of another one, unless its owner signs it. -/
def OnlyTheOwnerChangesAnEscrow : Prop := ∀ (dep : Deployment) (c c' : Chain) (entry : TxEntry) (k : Pubkey),
  OnChain dep c → EntryStep dep c entry c' → IsEscrow c dep.progId k →
  (IsEscrow c' dep.progId k ∧ escrowAt c' k = escrowAt c k) ∨
  ∃ ms signers data calls, entry = .ours ms signers data calls ∧ (escrowAt c k).owner ∈ signers

/-- Only the program signs for the owners of the vaults of all realms on `c` (`OnlyItSigns`). They are addresses that
are made from the address of the program, and Solana lets no key and no other program sign for those. So nobody can
make a multisig account of the token program at such an address either. -/
def OnlyItSignsForTheVaults (dep : Deployment) (c : Chain) : Prop :=
  ∀ realm k, IsRealm c dep.progId realm → AtCanonical (vaultSeeds realm) dep.progId k →
    OnlyItSigns dep k ∧ ¬ MultisigShaped (c.acctOrEmpty k)

/-- `OnChain`, on a way where this holds before every step. -/
def OnChainAlone (dep : Deployment) (c : Chain) : Prop :=
  dep.entrypoint = dispatch ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history, StartsNew dep.progId c₀ ∧
    HistoryPath (fun a e b => OnlyItSignsForTheVaults dep a ∧ EntryStep dep a e b) c₀ history c

/-- `OnlyFor`, but the account may be frozen. -/
def StillOnlyFor (vault : ChainAcct) (mint authority : Pubkey) : Prop :=
  IsLiveSplAccount vault ∧ vault.lamports ≠ 0 ∧ vault.splMint = mint ∧ vault.splOwner = authority ∧
  vault.splDelegateOpt = 0 ∧ vault.splCloseAuthOpt = 0 ∧ vault.splIsNative = 0

/-- 3. At any time the vault of a realm holds at least the coins of all its escrows together, and only this program can
take coins out of it. So while the vault is not frozen every owner can take out what their escrow holds, whatever the
others do (`UnlockCoins.Works`). Only a freeze authority of the mint could freeze it, and `InitGovRealm` refuses a mint
that has one (`NobodyCanFreeze`). -/
def TheVaultHoldsEveryStake : Prop := ∀ (dep : Deployment) (c : Chain) (realm : Pubkey), OnChainAlone dep c →
  IsRealm c dep.progId realm →
  let r := realmAt c realm
  let vault := c.acctOrEmpty r.escrowVault
  (∃ authority, AtCanonical (vaultSeeds realm) dep.progId authority ∧ StillOnlyFor vault r.mint authority) ∧
  ∀ escrows : List Pubkey, escrows.Nodup →
    (∀ k ∈ escrows, IsEscrow c dep.progId k ∧ (escrowAt c k).realm = realm) →
    (escrows.map fun k => (escrowAt c k).amount.toNat).sum ≤ vault.splAmount.toNat

/-! ### Votes -/

/-- 4. Nobody votes twice on a proposal, whatever escrow they use and whatever is closed, unlocked or opened again in
between. An address can hold another proposal later. That one has another realm or another number. -/
def NoDoubleVote : Prop := ∀ (dep : Deployment) (d₁ d₂ : Vote), dep.progId ≠ splTokenProgId → Later dep d₁ d₂ →
  d₁.ok → d₂.ok → d₁.voter.key = d₂.voter.key → d₁.proposal.key = d₂.proposal.key →
  d₁.proposal.before.realm = d₂.proposal.before.realm →
  d₁.proposal.before.proposalId = d₂.proposal.before.proposalId → False

/-- 5. A coin that voted cannot move while voting is open, so it cannot vote again through another voter. The escrow
that voted is there, has the same owner and realm and at least the coins that voted, and is locked until voting
ends. -/
def VotedCoinsStay : Prop := ∀ (dep : Deployment) (d : Vote) (c : Chain), OnChain dep d.c → Stepped dep d → d.ok →
  Leads dep d.committed c → c.slot < d.proposal.before.votingEndSlot →
  let voted := d.escrow.before
  let now := escrowAt c d.escrow.key
  IsEscrow c dep.progId d.escrow.key ∧ now.owner = voted.owner ∧ now.realm = voted.realm ∧
  voted.amount ≤ now.amount ∧ d.proposal.before.votingEndSlot ≤ now.unlockSlot

/-- 6. Every coin counts at most once. While voting on a proposal is open, its yes votes are at most the coins that lie
now in some escrows, each counted once. Each of them is locked until voting ends, and its owner has a record of a vote
on this proposal. -/
def EveryCoinCountsOnce : Prop := ∀ (dep : Deployment) (c : Chain) (proposal : Pubkey), OnChain dep c →
  IsProposal c dep.progId proposal →
  let p := proposalAt c proposal
  c.slot < p.votingEndSlot →
  ∃ escrows : List Pubkey, escrows.Nodup ∧
    (∀ k ∈ escrows, IsEscrow c dep.progId k ∧ (escrowAt c k).realm = p.realm ∧
      p.votingEndSlot ≤ (escrowAt c k).unlockSlot ∧ ∃ record, IsVote c dep.progId record ∧ voteAt c record =
        { proposalId := p.proposalId, proposal := proposal, voter := (escrowAt c k).owner, realm := p.realm }) ∧
    p.yesVotes.toNat ≤ (escrows.map fun k => (escrowAt c k).amount.toNat).sum

/-- 7. Every record of a vote is at the one address of the proposal and the voter that it names. -/
def VotesAtTheirAddress : Prop := ∀ (dep : Deployment) (c : Chain) (k : Pubkey), OnChain dep c →
  IsVote c dep.progId k → AtCanonical (voteSeeds (voteAt c k).proposal (voteAt c k).voter) dep.progId k

/-! ### Proposals, also for programs that act on them -/

/-- `b` is the proposal `a` at a later time. Only the votes and `passed` can differ: the votes only grow, and `passed`
goes only from open (0) to passed (1) to vetoed (2). A veto is never vetoed. -/
structure Continues (a b : GovProposal) : Prop where
  same : b = { a with passed := b.passed, yesVotes := b.yesVotes }
  votes : a.yesVotes ≤ b.yesVotes
  passed : b.passed = a.passed ∨ (a.passed = 0 ∧ b.passed = 1) ∨
    (a.passed ≤ 1 ∧ b.passed = 2 ∧ a.actionKind ≠ VETO)

/-- 8. A realm never gives a number twice. A proposal now and a proposal later with the same realm and number are the
same one: at the same address, with the same content. -/
def OneProposalPerNumber : Prop := ∀ (dep : Deployment) (c c' : Chain) (k k' : Pubkey), OnChain dep c →
  Leads dep c c' → IsProposal c dep.progId k → IsProposal c' dep.progId k' →
  (proposalAt c k).realm = (proposalAt c' k').realm → (proposalAt c k).proposalId = (proposalAt c' k').proposalId →
  k = k' ∧ Continues (proposalAt c k) (proposalAt c' k')

/-- 9. A proposal that passed is there for ever, also after a veto. (A veto can be closed.) So a proposal that is vetoed
is never passed again. WARNING: a proposal that failed has no stored result. It keeps `passed = 0`, as while voting is
open, until somebody closes it. That it can no longer pass follows from the time (`Finalize.WhoCan`). -/
def WhatPassedStays : Prop := ∀ (dep : Deployment) (c c' : Chain) (k : Pubkey), OnChain dep c → Leads dep c c' →
  IsProposal c dep.progId k → (proposalAt c k).passed ≠ 0 → (proposalAt c k).actionKind ≠ VETO →
  IsProposal c' dep.progId k ∧ Continues (proposalAt c k) (proposalAt c' k)

/-- 10. A veto cancels only the proposal that it was opened against. Take the proposal `k` with the number that a veto
of the same realm names, at any time before the veto decides. That is the proposal which the veto cancels, also if
addresses were closed and used again in between. -/
def AVetoHitsItsTarget : Prop := ∀ (dep : Deployment) (c : Chain) (k : Pubkey) (d : Veto), OnChain dep c →
  Leads dep c d.c → Stepped dep d → d.ok → IsProposal c dep.progId k →
  (proposalAt c k).realm = d.veto.before.realm → (proposalAt c k).proposalId = d.veto.before.newValue →
  d.proposal.key = k ∧ Continues (proposalAt c k) d.proposal.before

/-- 11. Every proposal has one of the four kinds. -/
def KindsAreKnown : Prop := ∀ (dep : Deployment) (c : Chain) (k : Pubkey), OnChain dep c →
  IsProposal c dep.progId k → IsKind (proposalAt c k).actionKind

/-- `d` succeeded and voted on the proposal `p` at `k`: it was cast at that address, on the same realm and number. -/
def VoteOn (d : Vote) (k : Pubkey) (p : GovProposal) : Prop :=
  d.ok ∧ d.proposal.key = k ∧ d.proposal.before.realm = p.realm ∧ d.proposal.before.proposalId = p.proposalId

/-- 12. **The tally is exactly the votes.** Take any history that starts where the program owns no account, and any
proposal at its end. No votes cast on it in such a history add up to more than its tally, and some add up to exactly its
tally. A vote counts the coins of its escrow. Nobody is in such a list twice (`NoDoubleVote`). There is no tally of "no"
votes: the program only counts "yes". -/
def TallyIsTheVotes : Prop := ∀ (dep : Deployment) (c₀ c : Chain) (history : List TxEntry) (k : Pubkey),
  OnChain dep c₀ → (∀ a, (c₀.acctOrEmpty a).owner ≠ dep.progId) → HistoryPath (EntryStep dep) c₀ history c →
  IsProposal c dep.progId k →
  let p := proposalAt c k
  (∀ ds : List Vote, InRow dep c₀ ds c → (∀ d ∈ ds, VoteOn d k p) →
    (ds.map fun d => d.escrow.before.amount.toNat).sum ≤ p.yesVotes.toNat) ∧
  ∃ ds : List Vote, InRow dep c₀ ds c ∧ (∀ d ∈ ds, VoteOn d k p) ∧
    (ds.map fun d => d.escrow.before.amount.toNat).sum = p.yesVotes.toNat

def HistoryPromises : Prop :=
  EveryCallIsDescribed ∧ OnlyTheOwnerChangesAnEscrow ∧ TheVaultHoldsEveryStake ∧ NoDoubleVote ∧
  VotedCoinsStay ∧ EveryCoinCountsOnce ∧ VotesAtTheirAddress ∧ OneProposalPerNumber ∧ WhatPassedStays ∧
  AVetoHitsItsTarget ∧ KindsAreKnown ∧ TallyIsTheVotes

/-- There is such a history: a realm opens, a voter locks coins in an escrow and votes with it on a proposal, and later
that proposal passes. -/
def HistoryPromisesNV : Prop := ∃ (dep : Deployment) (lock : LockCoins) (vote : Vote) (pass : Finalize),
  dep.progId ≠ splTokenProgId ∧ OnChainAlone dep pass.c ∧ Later dep lock vote ∧ Later dep vote pass ∧
  lock.ok ∧ vote.ok ∧ pass.ok ∧ lock.escrow.key = vote.escrow.key ∧ vote.proposal.key = pass.proposal.key

end Percolator.Governance.Audit
