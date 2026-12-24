import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.ConstructiveChainAuto
import Percolator.GovernanceModule

/-!
# Example calls of the Governance program

Accounts, account lists and instruction data that the proofs use for their examples. What the program promises is in
`Percolator/Governance/Audit`.
-/
namespace Percolator.Governance.Abi

open LeanSVM
open LeanSVM.Svm.WitnessKit
open LeanSVM.Verify (Pubkey Chain ChainAcct TxAccMeta splTokenProgId systemProgId)
open Percolator.GovernanceModule

/-! ### Account lists and instruction data -/

def lockVoteMetas (realm escrow voter voterTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨voter, false⟩, ⟨voterTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩]

def lockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(1 : UInt8)] ++ u64ToLeBytes amount)

def unlockVoteMetas (realm escrow owner ownerTok mint vault escAuth : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨owner, false⟩, ⟨ownerTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨escAuth, false⟩, ⟨tokProg, false⟩]

def unlockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(2 : UInt8)] ++ u64ToLeBytes amount)

def createProposalMetas (realm prop mint : Pubkey) : List TxAccMeta :=
  [⟨realm, true⟩, ⟨prop, true⟩, ⟨mint, false⟩]

def createProposalIx (actionKind targetKind : UInt8) (newValue : UInt64)
    (targetKey receiptProg : Pubkey) : ByteArray :=
  ByteArray.mk (#[(3 : UInt8), actionKind, targetKind] ++
    u64ToLeBytes newValue ++
    pubkeyToBytes targetKey ++
    pubkeyToBytes receiptProg)

def castVoteMetas (prop escrow voteRec voter : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨escrow, true⟩, ⟨voteRec, true⟩, ⟨voter, true⟩, ⟨systemProgId, false⟩]

def castVoteIx : ByteArray := ByteArray.mk #[4]

def closeVoteRecordMetas (voteRec prop voter : Pubkey) : List TxAccMeta :=
  [⟨voteRec, true⟩, ⟨prop, false⟩, ⟨voter, true⟩]

def closeVoteRecordIx : ByteArray := ByteArray.mk #[7]

def finalizeProposalMetas (prop realm mint : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def finalizeProposalIx : ByteArray := ByteArray.mk #[5]

def closeVoteEscrowMetas (escrow owner : Pubkey) : List TxAccMeta :=
  [⟨escrow, true⟩, ⟨owner, true⟩]

def closeVoteEscrowIx : ByteArray := ByteArray.mk #[6]

def closeProposalMetas (prop realm dest : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨dest, true⟩]

def closeProposalIx : ByteArray := ByteArray.mk #[8]

def vetoProposalMetas (vetoProp origProp realm mint : Pubkey) : List TxAccMeta :=
  [⟨vetoProp, true⟩, ⟨origProp, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def vetoProposalIx : ByteArray := ByteArray.mk #[9]

/-! ### Addresses -/

abbrev abiGovPid     : Pubkey :=
  ⟨0x474f5650524f4701, 0x0203040506070809, 0x1112131415161718, 0x2122232425262728⟩
abbrev abiRealmKey   : Pubkey := ⟨101, 102, 103, 104⟩
abbrev abiMintKey    : Pubkey := ⟨105, 106, 107, 108⟩
abbrev abiVaultKey   : Pubkey := ⟨109, 110, 111, 112⟩
abbrev abiPropKey    : Pubkey := ⟨113, 114, 115, 116⟩
abbrev abiVetoKey    : Pubkey := ⟨117, 118, 119, 120⟩
abbrev abiEscrowKey  : Pubkey := ⟨121, 122, 123, 124⟩
abbrev abiOwnerKey   : Pubkey := ⟨125, 126, 127, 128⟩
abbrev abiOwnTokKey  : Pubkey := ⟨129, 130, 131, 132⟩
abbrev abiOtherKey   : Pubkey := ⟨133, 134, 135, 136⟩

/-- Canonical off-curve PDA for `["govv", abiRealmKey, 255]` under `abiGovPid`. -/
abbrev abiEscAuthKey : Pubkey :=
  ⟨0x88e783d430a6142c, 0x596b24d38f6c43a7, 0xeb4e6fda783442f0, 0x1831fb834f77bd9e⟩
abbrev abiEscBump    : UInt8 := 255

/-! ### Accounts -/

def mkRealmAcct (period : UInt64) (bump : UInt8 := abiEscBump) (nextId : UInt64 := 0) :
    ChainAcct :=
  let data := patchFieldList GovRealm.size.toNat
    [ (GovRealm.magicOff.toNat, u32ToLeBytes GOV_REALM_MAGIC)
    , (GovRealm.escAuthBumpOff.toNat, [bump])
    , (GovRealm.mintOff.toNat, pubkeyToBytes abiMintKey)
    , (GovRealm.votingPeriodSlotsOff.toNat, u64ToLeBytes period)
    , (GovRealm.nextProposalIdOff.toNat, u64ToLeBytes nextId)
    , (GovRealm.escrowVaultOff.toNat, pubkeyToBytes abiVaultKey) ]
  ⟨abiRealmKey, abiGovPid, 1_000_000, data, false⟩

def mkProposalAcct (key : Pubkey) (passed actionKind targetKind : UInt8)
    (propId : UInt64) (targetKey : Pubkey) (endSlot snapSupply yesVotes : UInt64) (newValue : UInt64 := 0) :
    ChainAcct :=
  let data := patchFieldList GovProposal.size.toNat
    [ (GovProposal.magicOff.toNat, u32ToLeBytes GOV_PROP_MAGIC)
    , (GovProposal.passedOff.toNat, [passed, actionKind, targetKind])
    , (GovProposal.realmOff.toNat, pubkeyToBytes abiRealmKey)
    , (GovProposal.proposalIdOff.toNat, u64ToLeBytes propId)
    , (GovProposal.targetKeyOff.toNat, pubkeyToBytes targetKey)
    , (GovProposal.newValueOff.toNat, u64ToLeBytes newValue)
    , (GovProposal.votingEndSlotOff.toNat, u64ToLeBytes endSlot)
    , (GovProposal.snapshotSupplyOff.toNat, u64ToLeBytes snapSupply)
    , (GovProposal.yesVotesOff.toNat, u64ToLeBytes yesVotes) ]
  ⟨key, abiGovPid, 1_000_000, data, false⟩

def mkEscrowAcct (owner : Pubkey) (amount unlockSlot : UInt64) : ChainAcct :=
  let data := patchFieldList VoteEscrow.size.toNat
    [ (VoteEscrow.magicOff.toNat, u32ToLeBytes GOV_ESCROW_MAGIC)
    , (VoteEscrow.realmOff.toNat, pubkeyToBytes abiRealmKey)
    , (VoteEscrow.ownerOff.toNat, pubkeyToBytes owner)
    , (VoteEscrow.amountOff.toNat, u64ToLeBytes amount)
    , (VoteEscrow.unlockSlotOff.toNat, u64ToLeBytes unlockSlot) ]
  ⟨abiEscrowKey, abiGovPid, 1_000_000, data, false⟩

def mkMintAcct (supply : UInt64) (decimals : UInt8 := 6) : ChainAcct :=
  let data := patchFieldList 82
    [ (36, u64ToLeBytes supply)
    , (44, [decimals, 1]) ]
  ⟨abiMintKey, splTokenProgId, 1_000_000, data, false⟩

def mkSplTokAcct (key owner : Pubkey) (amt : UInt64) : ChainAcct :=
  let data := patchFieldList 165
    [ (0, pubkeyToBytes abiMintKey)
    , (32, pubkeyToBytes owner)
    , (64, u64ToLeBytes amt)
    , (108, [1]) ]
  ⟨key, splTokenProgId, 1_000_000, data, false⟩

def abiOtherAcct : ChainAcct :=
  ⟨abiOtherKey, systemProgId, 500_000, mkZeroBytes 16, false⟩

def abiOwnerAcct : ChainAcct :=
  ⟨abiOwnerKey, systemProgId, 1_000_000, mkZeroBytes 0, false⟩

def abiEscAuthAcct : ChainAcct :=
  ⟨abiEscAuthKey, systemProgId, 0, mkZeroBytes 0, false⟩

def abiSplProgAcct : ChainAcct :=
  ⟨splTokenProgId, systemProgId, 1, mkZeroBytes 0, true⟩

/-! ### Chains and account lists: veto and unlock -/

def proposeMs : List TxAccMeta := createProposalMetas abiRealmKey abiPropKey abiMintKey

def vetoPassChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700 1)
    , (abiPropKey, mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000)
    , (abiOtherKey, abiOtherAcct) ]
    130

def unlockPassChain : Chain :=
  mkChain
    [ (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOwnerKey, abiOwnerAcct)
    , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 50)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (abiEscAuthKey, abiEscAuthAcct)
    , (splTokenProgId, abiSplProgAcct) ]
    100

def initRealmMs : List TxAccMeta :=
  [⟨abiRealmKey, true⟩, ⟨abiMintKey, false⟩, ⟨abiVaultKey, false⟩, ⟨abiEscAuthKey, false⟩]
def initRealmIx50 : ByteArray :=
  ByteArray.mk ((0 : UInt8) :: u64ToLeBytes 50).toArray
def finMs : List TxAccMeta := finalizeProposalMetas abiPropKey abiRealmKey abiMintKey
def vetoMs : List TxAccMeta := vetoProposalMetas abiVetoKey abiPropKey abiRealmKey abiMintKey
def unlockMs : List TxAccMeta :=
  unlockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey abiMintKey
    abiVaultKey abiEscAuthKey

/-! ### Ops 4 and 8: vote, and close the record -/

/-- The one address of the record of this voter on this proposal: `["govr", abiPropKey, abiOwnerKey]`. -/
abbrev abiVoteRecKey : Pubkey :=
  ⟨0x21bf4f2661f319b8, 0x47c9bef03364146b, 0x7522df4f2e151703, 0x77465f563ba6de0a⟩

/-- 100 coins have voted on the proposal, voting ends at slot 100, and the voter has 500 coins in escrow. -/
def voteChain (escrowOwner : Pubkey) (slot : UInt64) : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 100)
    , (abiEscrowKey, mkEscrowAcct escrowOwner 500 50)
    , (abiOwnerKey, ⟨abiOwnerKey, systemProgId, 5_000_000, mkZeroBytes 0, false⟩)
    , (systemProgId, ⟨systemProgId, Pubkey.zero, 1, mkZeroBytes 0, true⟩) ]
    slot

def voteMs : List TxAccMeta := castVoteMetas abiPropKey abiEscrowKey abiVoteRecKey abiOwnerKey

/-- The record of a vote on proposal 1, at a slot, with an account at the address of the proposal. -/
def recordChain (proposal : ChainAcct) (slot : UInt64) : Chain :=
  let data := patchFieldList VoteRecord.size.toNat
    [ (0, u32ToLeBytes VoteRecord.marker)
    , (VoteRecord.proposalIdOff.toNat, u64ToLeBytes 1)
    , (VoteRecord.proposalOff.toNat, pubkeyToBytes abiPropKey)
    , (VoteRecord.voterOff.toNat, pubkeyToBytes abiOwnerKey)
    , (VoteRecord.realmOff.toNat, pubkeyToBytes abiRealmKey) ]
  mkChain
    [ (abiVoteRecKey, ⟨abiVoteRecKey, abiGovPid, 1_447_680, data, false⟩)
    , (abiPropKey, proposal)
    , (abiOwnerKey, abiOwnerAcct) ]
    slot

/-- Proposal `number`, whose voting ends at slot 100. -/
def openProposal (number : UInt64) : ChainAcct := mkProposalAcct abiPropKey 0 0 0 number abiOtherKey 100 1000 100
def closeVoteMs : List TxAccMeta := closeVoteRecordMetas abiVoteRecKey abiPropKey abiOwnerKey

/-! ### Ops 6 and 8: close an escrow and a proposal -/

/-- An escrow of `amount` coins whose lock ends at slot 100, at slot `slot`. -/
def emptyEscrowChain (amount slot : UInt64) : Chain :=
  mkChain [(abiEscrowKey, mkEscrowAcct abiOwnerKey amount 100), (abiOwnerKey, abiOwnerAcct)] slot

def closeEscrowMs : List TxAccMeta := closeVoteEscrowMetas abiEscrowKey abiOwnerKey

/-- A proposal whose voting ended at slot 100, in a realm with a voting period of 50 slots. -/
def endedProposalChain (passed kind : UInt8) (slot : UInt64) : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey passed kind 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiOwnerKey, abiOwnerAcct) ]
    slot

def closePropMs : List TxAccMeta := closeProposalMetas abiPropKey abiRealmKey abiOwnerKey

end Percolator.Governance.Abi
