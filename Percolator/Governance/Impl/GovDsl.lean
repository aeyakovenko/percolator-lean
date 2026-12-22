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
open LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.GovernanceModule

/-! ### 1. Shared record guards -/

/-- A program-owned record: owner, exact size, magic. -/
@[inline] def recQ {ι : Type} {l : Nat} (acc : ι) (size : UInt64) (magic : UInt32) : Query ι l Unit := do
  Query.check (← Query.same (.owner acc) .program) Err.illegalOwner
  Query.check ((← Query.size acc) == size) Err.invalidAccountData
  Query.check ((← Query.tag acc 0) == magic) GErr.badMagic

/-- A writable program-owned account of exact size. -/
@[inline] def sizedQ {ι : Type} {l : Nat} (acc : ι) (size : UInt64) : Query ι l Unit := do
  Query.check (← Query.writable acc) Err.invalidAccountData
  Query.check (← Query.same (.owner acc) .program) Err.illegalOwner
  Query.check ((← Query.size acc) == size) Err.invalidAccountData

/-- `Query.add`, stated here so that `port.sh` can unfold it to `checkedAdd64`. -/
@[inline] def addQ {ι : Type} {l : Nat} (a b : UInt64) : Query ι l UInt64 :=
  ⟨fun _ => checkedAdd64 a b, fun _ => (Scalar.add a b).eval, fun _ => True,
    fun _ _ => (Scalar.add a b).valid _⟩

theorem addQ_eq {ι : Type} {l : Nat} (a b : UInt64) : (addQ a b : Query ι l UInt64) = Query.add a b := rfl

/-! ### 2. Op 0 (`InitGovRealm`) -/

inductive InitSlot where
  | realm

@[inline] def initCursor (realm : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Query.Cursor InitSlot where
  slot
    | .realm => realm
  ix := ix
  pid := progId

/-- `realm` is a fresh program-owned `GovRealm`, signing and writable. -/
@[inline] def initRealmQ : Query InitSlot 9 Unit := do
  recQ .realm GovRealm.size 0
  Query.check (← Query.signer .realm) Err.missingRequiredSignature
  Query.check (← Query.writable .realm) Err.invalidAccountData

/-- The voting period is positive. -/
@[inline] def initPeriodQ : Query InitSlot 9 UInt64 := do
  let period ← Query.arg 1
  Query.check (period > 0) GErr.badParams
  return period

/-! ### 3. Op 1 (`LockVoteCoins`) -/

inductive LockSlot where
  | realm | escrow | voter | voterTok | mint | vault

@[inline] def lockCursor (realm escrow voter voterTok mint vault : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Query.Cursor LockSlot where
  slot
    | .realm => realm
    | .escrow => escrow
    | .voter => voter
    | .voterTok => voterTok
    | .mint => mint
    | .vault => vault
  ix := ix
  pid := progId

/-- Decoded Op 1 arguments: amount, mint decimals, escrow magic and the new escrow total. -/
structure LockArgs where
  amount   : UInt64
  decimals : UInt8
  magic    : UInt32
  total    : UInt64

/-- Pinned mint and vault, and an escrow that is blank (and signing) or this voter's own. -/
@[inline] def lockArgsQ : Query LockSlot 9 LockArgs := do
  Query.check (← Query.same (.field .realm GovRealm.mintOff) (.account .mint)) GErr.mintMismatch
  Query.check (← Query.same (.field .realm GovRealm.escrowVaultOff) (.account .vault)) GErr.vaultMismatch
  let amount ← Query.arg 1
  Query.check (amount > 0) GErr.badParams
  let decimals ← Query.byte .mint 44
  let magic ← Query.tag .escrow VoteEscrow.magicOff
  let held ← Query.word .escrow VoteEscrow.amountOff
  let sameRealm ← Query.same (.field .escrow VoteEscrow.realmOff) (.account .realm)
  let sameOwner ← Query.same (.field .escrow VoteEscrow.ownerOff) (.account .voter)
  Query.check (magic == 0 || magic == GOV_ESCROW_MAGIC) GErr.badMagic
  Query.branch (magic == 0)
    (do Query.check (← Query.signer .escrow) Err.missingRequiredSignature)
    (Pure.pure ())
  Query.check (magic == 0 || sameRealm) GErr.realmMismatch
  Query.check (magic == 0 || sameOwner) GErr.notOwner
  let total ← addQ (if magic == 0 then 0 else held) amount
  return ⟨amount, decimals, magic, total⟩

/-! ### 4. Op 2 (`UnlockVoteCoins`) -/

inductive UnlockSlot where
  | realm | escrow | owner | ownerTok | mint | vault

@[inline] def unlockCursor (realm escrow owner ownerTok mint vault : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Query.Cursor UnlockSlot where
  slot
    | .realm => realm
    | .escrow => escrow
    | .owner => owner
    | .ownerTok => ownerTok
    | .mint => mint
    | .vault => vault
  ix := ix
  pid := progId

/-- The escrow is this owner's escrow of this realm, and mint and vault are pinned. -/
@[inline] def unlockPinsQ : Query UnlockSlot 9 Unit := do
  Query.check (← Query.same (.field .escrow VoteEscrow.realmOff) (.account .realm)) GErr.realmMismatch
  Query.check (← Query.same (.field .escrow VoteEscrow.ownerOff) (.account .owner)) GErr.notOwner
  Query.check (← Query.same (.field .realm GovRealm.mintOff) (.account .mint)) GErr.mintMismatch
  Query.check (← Query.same (.field .realm GovRealm.escrowVaultOff) (.account .vault)) GErr.vaultMismatch
  Query.check (!(← Query.same (.account .vault) (.account .ownerTok))) GErr.vaultMismatch

/-- Decoded Op 2 arguments, read before the clock. -/
structure UnlockArgs where
  amount     : UInt64
  unlockSlot : UInt64
  escrowed   : UInt64
  bump       : UInt8
  decimals   : UInt8

@[inline] def unlockArgsQ : Query UnlockSlot 9 UnlockArgs := do
  let amount ← Query.arg 1
  Query.check (amount > 0) GErr.badParams
  let unlockSlot ← Query.word .escrow VoteEscrow.unlockSlotOff
  let escrowed ← Query.word .escrow VoteEscrow.amountOff
  let bump ← Query.byte .realm GovRealm.escAuthBumpOff
  let decimals ← Query.byte .mint 44
  return ⟨amount, unlockSlot, escrowed, bump, decimals⟩

/-! ### 5. Op 3 (`CreateProposal`) -/

inductive CreateSlot where
  | realm | prop | mint

@[inline] def createCursor (realm prop mint : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Query.Cursor CreateSlot where
  slot
    | .realm => realm
    | .prop => prop
    | .mint => mint
  ix := ix
  pid := progId

/-- Decoded Op 3 arguments, read before the clock. -/
structure CreateArgs where
  liveSupply : UInt64
  proposalId : UInt64
  period     : UInt64
  actionKind : UInt8
  targetKind : UInt8
  newValue   : UInt64

/-- A fresh proposal account, the realm's mint with a positive supply, and the arguments. -/
@[inline] def createArgsQ : Query CreateSlot 75 CreateArgs := do
  Query.check (← Query.writable .realm) Err.invalidAccountData
  Query.check ((← Query.tag .prop GovProposal.magicOff) == 0) Err.accountAlreadyInitialized
  Query.check (← Query.same (.field .realm GovRealm.mintOff) (.account .mint)) GErr.mintMismatch
  Query.check ((← Query.size .mint) >= 82) GErr.mintMismatch
  let liveSupply ← Query.word .mint 36
  Query.check (liveSupply > 0) GErr.badParams
  let proposalId ← Query.word .realm GovRealm.nextProposalIdOff
  let period ← Query.word .realm GovRealm.votingPeriodSlotsOff
  let actionKind ← Query.argByteAt 1
  let targetKind ← Query.argByteAt 2
  let newValue ← Query.arg 3
  return ⟨liveSupply, proposalId, period, actionKind, targetKind, newValue⟩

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
@[inline] def voteTallyQ (a : VoteArgs) (nowSlot : UInt64) : Query VoteSlot 0 UInt64 := do
  Query.check (a.vMagic == 0 || a.vMagic == GOV_VOTE_MAGIC) GErr.badMagic
  let sameProp := a.vMagic == GOV_VOTE_MAGIC && a.sameRealm && a.vId == a.proposalId
  Query.check (!sameProp || a.voted == 0) GErr.alreadyVoted
  Query.check (nowSlot < a.endSlot) GErr.votingClosed
  Query.check (a.amount > 0) GErr.insufficient
  addQ a.yes a.amount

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

end Percolator.GovernanceModule.Dsl
