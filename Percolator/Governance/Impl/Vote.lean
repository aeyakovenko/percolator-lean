import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.HandlerClosesForm
import Percolator.Governance.Impl.Decide

/-!
# Vote, and close the record of a vote (Ops 4 and 8)

The record says that the vote was cast. It is at the one address of its proposal and voter, so nobody votes twice.
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite

/-! ### Op 4 `CastVote` -/

accounts Vote := proposal, escrow, record, voter, sys

structure Voting where
  number   : UInt64
  endSlot  : UInt64
  yes      : UInt64
  amount   : UInt64
  until_   : UInt64
  proposal : Pubkey
  voter    : Pubkey
  realm    : Pubkey

/-- The new record. The voter pays its rent. -/
@[inline] def voteRecord : CreateCall (Fin Vote.count) Voting UInt64 where
  address := { tag := TAG_GOV_VOTE, seed1 := .account Vote.proposal, seed2 := .account Vote.voter,
               account := Vote.record }
  payer := Vote.voter
  system := Vote.sys
  size := VoteRecord.size
  contents := fun v _ _ _ =>
    VoteRecord.init { proposalId := v.number, proposal := v.proposal, voter := v.voter, realm := v.realm }

open Vote in
/-- Op 4. Data: `[4]`. All coins in the escrow vote yes, and they stay locked until voting ends. -/
@[inline] def voteHandler (_now : UInt64) : VerifiedHandlerN 2 (Fin count) 1 Voting UInt64 where
  targets := DslBranch.vec2 proposal escrow
  specs := [(proposal, openProposalSpec), (escrow, { escrowSpec with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC)
    errTag := GErr.badMagic })]
  distinct := [(proposal, escrow)]
  errAlias := GErr.aliased
  read := do
    Query.check (← Query.same (.field escrow VoteEscrow.realmOff) (.field proposal GovProposal.realmOff))
      GErr.realmMismatch
    Query.check (← Query.same (.field escrow VoteEscrow.ownerOff) (.account voter)) GErr.notOwner
    return ⟨← Query.word proposal GovProposal.proposalIdOff, ← Query.word proposal GovProposal.votingEndSlotOff,
      ← Query.word proposal GovProposal.yesVotesOff, ← Query.word escrow VoteEscrow.amountOff,
      ← Query.word escrow VoteEscrow.unlockSlotOff, ← readKey proposal, ← readKey voter,
      ← pubkeyField proposal GovProposal.realmOff⟩
  compute := fun v slot => do
    Scalar.require (slot < v.endSlot) GErr.votingClosed
    Scalar.require (v.amount > 0) GErr.insufficient
    Scalar.add v.yes v.amount
  fields := fun i v _ yes => DslBranch.vec2
    (Writes.put GovProposal.yesVotesOff yes Writes.nil)
    (Writes.put VoteEscrow.unlockSlotOff (maxU64 v.until_ v.endSlot) Writes.nil) i
  event := fun v _ yes => ⟨4, v.number, v.amount, yes, v.endSlot⟩

/-! ### Op 7 `CloseVoteRecord` -/

accounts CloseRecord := record, proposal, voter

open CloseRecord in
/-- A record of the signer, and the slot until which one can still vote on its proposal: 0 if that proposal is gone. -/
@[inline] def endedVote (_now : UInt64) : Handler 1 (Fin count) 1 UInt64 Unit where
  targets := fun _ => record
  specs := [(record, VoteRecord.account { writable := true, errTag := GErr.badMagic }),
    (voter, { signer := true, writable := true })]
  errAlias := GErr.aliased
  read := do
    Query.check (← Query.same (VoteRecord.q.proposal record) (.account proposal)) GErr.badParams
    Query.check (← Query.same (VoteRecord.q.voter record) (.account voter)) GErr.notOwner
    let ours ← Query.same (.owner proposal) .program
    let there ← Query.lamports proposal
    let size ← Query.size proposal
    Query.branch (ours && there != 0 && size == GovProposal.size)
      (do
        let tag ← Query.tag proposal GovProposal.magicOff
        let realm ← Query.same (VoteRecord.q.realm record) (.field proposal GovProposal.realmOff)
        let voted ← VoteRecord.q.proposalId record
        let number ← Query.word proposal GovProposal.proposalIdOff
        let endSlot ← Query.word proposal GovProposal.votingEndSlotOff
        return if tag == GOV_PROP_MAGIC && realm && voted == number then endSlot else 0)
      (Pure.pure 0)
  compute := fun endSlot slot => Scalar.require (endSlot ≤ slot) GErr.badParams
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ _ _ => ⟨8, 0, 0, 0, 0⟩

/-- Op 7. Data: `[7]`. The rent goes to the voter. -/
@[inline] def closeRecordHandler (now : UInt64) : Handler 1 (Fin CloseRecord.count) 1 UInt64 Unit :=
  (endedVote now).closes 0 CloseRecord.voter

end Percolator.GovernanceModule
