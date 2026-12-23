import Percolator.Governance.Impl.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Governance.Impl.GovDsl

`LeanSVM.Svm` `Query` phases of the `GovernanceModule` handlers, compiled into the code that
`GovernanceModule.dispatch` runs. Each phase keeps the order and the error code of every check.

Account loading, duplicate checks, shared SPL checks, PDA derivations, clock reads, CPIs and stores
stay in `Percolator.GovernanceModule`.
-/
namespace Percolator.GovernanceModule.Dsl

open LeanSVM
open LeanSVM.Math
open LeanSVM.Svm.Decl
open LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.GovernanceModule

/-! ### 1. Shared record guards -/

/-- A program-owned record: owner, exact size, magic. -/
@[inline] def recQ {ι : Type} {l : Nat} (acc : ι) (size : UInt64) (magic : UInt32) : Query ι l Unit := do
  Query.check (← Query.same (.owner acc) .program) Err.illegalOwner
  Query.check ((← Query.lamports acc) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size acc) == size) Err.invalidAccountData
  Query.check ((← Query.tag acc 0) == magic) GErr.badMagic

/-- A writable program-owned account of exact size. -/
@[inline] def sizedQ {ι : Type} {l : Nat} (acc : ι) (size : UInt64) : Query ι l Unit := do
  Query.check (← Query.writable acc) Err.invalidAccountData
  Query.check (← Query.same (.owner acc) .program) Err.illegalOwner
  Query.check ((← Query.lamports acc) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size acc) == size) Err.invalidAccountData

/-- `Query.add`, stated here so that `port.sh` can unfold it to `checkedAdd64`. -/
@[inline] def addQ {ι : Type} {l : Nat} (a b : UInt64) : Query ι l UInt64 :=
  ⟨fun _ => checkedAdd64 a b, fun _ => (Scalar.add a b).eval, fun _ => True,
    fun _ _ => (Scalar.add a b).valid _⟩

theorem addQ_eq {ι : Type} {l : Nat} (a b : UInt64) : (addQ a b : Query ι l UInt64) = Query.add a b := rfl

/-- A classic SPL mint (after `requireNonDup`): owned by `tokProg`, 82 bytes, initialized,
    no freeze authority. -/
@[inline] def splMintQ {ι : Type} {l : Nat} (mint tokProg : ι) : Query ι l Unit := do
  Query.check (← Query.same (.owner mint) (.account tokProg)) GErr.mintMismatch
  Query.check ((← Query.size mint) == 82) GErr.mintMismatch
  Query.check ((← Query.byte mint 45) == 1) GErr.mintMismatch
  Query.check ((← Query.tag mint 46) == 0) GErr.mintMismatch

/-- An initialized classic SPL token account of `mint` (after `requireNonDup`). -/
@[inline] def userSplAccountQ {ι : Type} {l : Nat} (tok tokProg mint : ι) : Query ι l Unit := do
  Query.check (← Query.same (.owner tok) (.account tokProg)) GErr.vaultMismatch
  Query.check ((← Query.size tok) == 165) GErr.vaultMismatch
  Query.check (← Query.same (.field tok 0) (.account mint)) GErr.vaultMismatch
  Query.check ((← Query.byte tok 108) == 1) GErr.vaultMismatch

/-- No delegate and no close authority on an escrow vault token account. -/
@[inline] def splVaultNoAuthQ {ι : Type} {l : Nat} (tok : ι) : Query ι l Unit := do
  Query.check ((← Query.tag tok 72) == 0) GErr.vaultMismatch
  Query.check ((← Query.tag tok 129) == 0) GErr.vaultMismatch

/-! ### 2. Op 0 (`InitGovRealm`) -/

inductive InitSlot where
  | realm | mint | vault | tokProg

@[inline] def initCursor (realm mint vault tokProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Query.Cursor InitSlot where
  slot
    | .realm => realm
    | .mint => mint
    | .vault => vault
    | .tokProg => tokProg
  ix := ix
  pid := progId

/-- `realm` is a fresh program-owned `GovRealm`, signing and writable. -/
@[inline] def initRealmQ : Query InitSlot 9 Unit := do
  recQ .realm GovRealm.size 0
  Query.check (← Query.signer .realm) Err.missingRequiredSignature
  Query.check (← Query.writable .realm) Err.invalidAccountData

/-- Op 0 mint check and positive voting period. -/
@[inline] def initMintPeriodQ : Query InitSlot 9 UInt64 := do
  splMintQ .mint .tokProg
  let period ← Query.arg 1
  Query.check (period > 0) GErr.badParams
  return period

/-- Op 0 `GovRealm` scalar word writes (`votingPeriodSlots`, `nextProposalId`). -/
@[inline] def initRealmWrites (period : UInt64) : Writes :=
  Writes.nil
    |>.put GovRealm.nextProposalIdOff 0
    |>.put GovRealm.votingPeriodSlotsOff period

/-! ### 6. Op 4 (`CastVote`) -/

inductive VoteSlot where
  | prop | escrow | voteRec | voter

@[inline] def voteCursor (prop escrow voteRec voter : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Query.Cursor VoteSlot where
  slot
    | .prop => prop
    | .escrow => escrow
    | .voteRec => voteRec
    | .voter => voter
  ix := ix
  pid := progId

/-- The voter signs, and both records can be written. -/
@[inline] def voteSignerQ : Query VoteSlot 0 Unit := do
  Query.check (← Query.signer .voter) Err.missingRequiredSignature
  Query.check (← Query.writable .prop) Err.invalidAccountData
  Query.check (← Query.writable .escrow) Err.invalidAccountData

/-- Decoded Op 4 state, read before the address derivation. -/
structure VoteArgs where
  endSlot    : UInt64
  proposalId : UInt64
  yes        : UInt64
  amount     : UInt64
  unlockSlot : UInt64
  vMagic     : UInt32
  vId        : UInt64
  voted      : UInt8
  sameRealm  : Bool

/-- The escrow belongs to the proposal's realm and to the voter. -/
@[inline] def voteArgsQ : Query VoteSlot 0 VoteArgs := do
  Query.check (← Query.same (.field .escrow VoteEscrow.realmOff) (.field .prop GovProposal.realmOff))
    GErr.realmMismatch
  Query.check (← Query.same (.field .escrow VoteEscrow.ownerOff) (.account .voter)) GErr.notOwner
  let endSlot ← Query.word .prop GovProposal.votingEndSlotOff
  let proposalId ← Query.word .prop GovProposal.proposalIdOff
  let yes ← Query.word .prop GovProposal.yesVotesOff
  let amount ← Query.word .escrow VoteEscrow.amountOff
  let unlockSlot ← Query.word .escrow VoteEscrow.unlockSlotOff
  let vMagic ← Query.tag .voteRec VoteRecord.magicOff
  let vId ← Query.word .voteRec VoteRecord.proposalIdOff
  let voted ← Query.byte .voteRec VoteRecord.votedOff
  let sameRealm ← Query.same (.field .voteRec VoteRecord.realmOff) (.field .prop GovProposal.realmOff)
  return ⟨endSlot, proposalId, yes, amount, unlockSlot, vMagic, vId, voted, sameRealm⟩

/-- One vote per proposal, inside the window, with a positive weight. Returns the new tally. -/
@[inline] def voteTallyS (a : VoteArgs) (nowSlot : UInt64) : Scalar UInt64 := do
  Scalar.require (a.vMagic == 0 || a.vMagic == GOV_VOTE_MAGIC) GErr.badMagic
  let sameProp := a.vMagic == GOV_VOTE_MAGIC && a.sameRealm && a.vId == a.proposalId
  Scalar.require (!sameProp || a.voted == 0) GErr.alreadyVoted
  Scalar.require (nowSlot < a.endSlot) GErr.votingClosed
  Scalar.require (a.amount > 0) GErr.insufficient
  Scalar.add a.yes a.amount

/-- Op 4 `VoteEscrow` lock-extension write. -/
@[inline] def voteEscrowWrites (a : VoteArgs) : Writes :=
  Writes.nil.put VoteEscrow.unlockSlotOff (maxU64 a.unlockSlot a.endSlot)

/-- Op 4 `GovProposal` yes-vote tally write. -/
@[inline] def votePropWrites (newYes : UInt64) : Writes :=
  Writes.nil.put GovProposal.yesVotesOff newYes

/-! ### 7. Op 7 (`CloseVoteEscrow`) -/

inductive EscrowCloseSlot where
  | escrow | owner

@[inline] def escrowCloseCursor (escrow owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Query.Cursor EscrowCloseSlot where
  slot
    | .escrow => escrow
    | .owner => owner
  ix := ix
  pid := progId

/-- Balance and lock of the escrow being closed. -/
structure EscrowCloseArgs where
  amount     : UInt64
  unlockSlot : UInt64

/-- The escrow is writable and its owner signs. -/
@[inline] def escrowCloseQ : Query EscrowCloseSlot 0 EscrowCloseArgs := do
  Query.check (← Query.writable .escrow) Err.invalidAccountData
  Query.check (← Query.signer .owner) Err.missingRequiredSignature
  Query.check (← Query.same (.field .escrow VoteEscrow.ownerOff) (.account .owner)) GErr.notOwner
  let amount ← Query.word .escrow VoteEscrow.amountOff
  let unlockSlot ← Query.word .escrow VoteEscrow.unlockSlotOff
  return ⟨amount, unlockSlot⟩

/-- Op 7 post-clock checks: escrow must be empty and unlocked. -/
@[inline] def escrowCloseComputeS (a : EscrowCloseArgs) (nowSlot : UInt64) : Scalar Unit := do
  Scalar.require (a.amount == 0) GErr.insufficient
  Scalar.require (nowSlot >= a.unlockSlot) GErr.stillLocked

/-- Op 7 `VoteEscrow` clearing word writes (`amount := 0`, `unlockSlot := 0`). -/
@[inline] def escrowCloseWrites (_ : Unit) : Writes :=
  Writes.nil
    |>.put VoteEscrow.unlockSlotOff 0
    |>.put VoteEscrow.amountOff 0

/-! ### 8. Op 8 (`CloseVoteRecord`) -/

inductive RecordCloseSlot where
  | voteRec | prop | voter

@[inline] def recordCloseCursor (voteRec prop voter : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Query.Cursor RecordCloseSlot where
  slot
    | .voteRec => voteRec
    | .prop => prop
    | .voter => voter
  ix := ix
  pid := progId

/-- The record is writable and its voter signs. -/
@[inline] def recordSignerQ : Query RecordCloseSlot 0 Unit := do
  Query.check (← Query.writable .voteRec) Err.invalidAccountData
  Query.check (← Query.signer .voter) Err.missingRequiredSignature

/-- What is left of the voted proposal: still live, or closed and safe to forget. -/
structure PropState where
  live   : Bool
  closed : Bool

/-- A proposal that this program no longer owns counts as closed (`#373`). The record is the voter's. -/
@[inline] def propStateQ : Query RecordCloseSlot 0 PropState := do
  let propOwnerMatches ← Query.same (.owner .prop) .program
  let propLen ← Query.size .prop
  let propMagic ← Query.branch (propLen == GovProposal.size) (Query.tag .prop 0) (Pure.pure 0)
  let propLive := propOwnerMatches && propLen == GovProposal.size && propMagic == GOV_PROP_MAGIC
  let propGc := !propOwnerMatches
  let propClosed :=
    (propOwnerMatches && propLen == GovProposal.size && propMagic == DEAD_MAGIC) || propGc
  Query.check (← Query.same (.field .voteRec VoteRecord.voterOff) (.account .voter)) GErr.notOwner
  return ⟨propLive, propClosed⟩

/-- Whether a live proposal is the one voted on, and when its window ends. -/
structure LiveVote where
  sameProp : Bool
  endSlot  : UInt64

@[inline] def liveVoteQ : Query RecordCloseSlot 0 LiveVote := do
  let voteRealmMatches ← Query.same (.field .voteRec VoteRecord.realmOff) (.field .prop GovProposal.realmOff)
  let proposalId ← Query.word .prop GovProposal.proposalIdOff
  let voteProposalId ← Query.word .voteRec VoteRecord.proposalIdOff
  let endSlot ← Query.word .prop GovProposal.votingEndSlotOff
  return ⟨voteRealmMatches && voteProposalId == proposalId, endSlot⟩

/-- Op 8 post-clock check for a live proposal: different proposal or voting window closed. -/
@[inline] def recordCloseLiveS (v : LiveVote) (nowSlot : UInt64) : Scalar Unit :=
  Scalar.require (!v.sameProp || nowSlot >= v.endSlot) GErr.badParams

/-- Op 8 check when the proposal is not live: it must be closed or purged. -/
@[inline] def recordCloseDeadS (closed : Bool) : Scalar Unit :=
  Scalar.require closed GErr.badParams

/-! ### 9. Op 9 (`CloseProposal`) -/

inductive PropCloseSlot where
  | prop | realm

@[inline] def propCloseCursor (prop realm : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Query.Cursor PropCloseSlot where
  slot
    | .prop => prop
    | .realm => realm
  ix := ix
  pid := progId

/-- Outcome and window of the proposal being closed. -/
structure PropCloseArgs where
  passed     : UInt8
  actionKind : UInt8
  endSlot    : UInt64
  period     : UInt64

/-- A writable proposal of this realm. -/
@[inline] def propCloseQ : Query PropCloseSlot 0 PropCloseArgs := do
  Query.check (← Query.writable .prop) Err.invalidAccountData
  Query.check (← Query.same (.field .prop GovProposal.realmOff) (.account .realm)) GErr.realmMismatch
  let passed ← Query.byte .prop GovProposal.passedOff
  let actionKind ← Query.byte .prop GovProposal.actionKindOff
  let endSlot ← Query.word .prop GovProposal.votingEndSlotOff
  let period ← Query.word .realm GovRealm.votingPeriodSlotsOff
  return ⟨passed, actionKind, endSlot, period⟩

/-- Op 9 post-clock checks: non-passing (or veto) proposal past the finalization window. -/
@[inline] def propCloseComputeS (a : PropCloseArgs) (nowSlot : UInt64) : Scalar Unit := do
  let finalSlot ← Scalar.add a.endSlot a.period
  Scalar.require (a.passed == 0 || a.actionKind == 3) GErr.alreadyPassed
  Scalar.require (nowSlot >= finalSlot) GErr.badParams

/-! ### 10. Op 6 (`AllocVoteRecord`) -/

/-- Decoded rent lamports argument of Op 6. -/
@[inline] def allocArgsQ : Query (Fin 3) 73 UInt64 :=
  Query.arg 1

end Percolator.GovernanceModule.Dsl
