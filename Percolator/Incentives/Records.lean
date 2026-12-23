import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedRecordForm
import Percolator.Governance.Impl.Layout

/-!
# Percolator.Incentives.Records

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The records of the Incentives ops that are declared handlers. A `reserved` field names bytes with no meaning that
share a stored word with a narrow field, so a store of that word has to say what they become.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM

/-- The config of one distributor. -/
svm_struct IncentiveConfig marker "INCG" error Err.invalidAccountData where
  | version : u8 @ 4
  | pad : u8 @ 5
  | reservedHead : u16 @ 6
  | mint : pubkey @ 8
  | govProgram : pubkey @ 40
  | govRealm : pubkey @ 72
  | initEpochMint : u64 @ 104
  | rampStep : u64 @ 112
  | terminalEpochMint : u64 @ 120
  | epochLenSlots : u64 @ 128
  | genesisSlot : u64 @ 136
  | activationDelayEpochs : u64 @ 144
  | maxTargets : u64 @ 152
  | activeMintBps : u64 @ 160
  | pendingMintBps : u64 @ 168
  | pendingMintActivateEpoch : u64 @ 176
  | targetCount : u64 @ 184
  | pendingMintPropId : u64 @ 192
  | weightReserve : u64 @ 200

/-- The pool of one target and epoch. -/
svm_struct EpochPool marker "INCP" error Err.invalidAccountData where
  | cfg : pubkey @ 8
  | epoch : u64 @ 40
  | epochMintCap : u64 @ 48
  | totalScore : u64 @ 56
  | totalMinted : u64 @ 64
  | target : pubkey @ 72

/-- What one receipt has scored. -/
svm_struct ReceiptCheckpoint marker "INCK" error Err.invalidAccountData where
  | hasClaimed : u8 @ 4
  | reservedHead : u8 @ 5
  | reservedHead2 : u16 @ 6
  | cfg : pubkey @ 8
  | target : pubkey @ 40
  | receiptKey : pubkey @ 72
  | owner : pubkey @ 104
  | lastEpoch : u64 @ 136
  | lastCountedSlot : u64 @ 144
  | epochScore : u64 @ 152

/-- One target of a distributor and its weights. -/
svm_struct IncentiveTarget marker "INCT" error Err.invalidAccountData where
  | targetKind : u8 @ 4
  | reservedHead : u8 @ 5
  | reservedHead2 : u16 @ 6
  | cfg : pubkey @ 8
  | targetKey : pubkey @ 40
  | receiptProgram : pubkey @ 72
  | activeWeight : u64 @ 104
  | pendingWeight : u64 @ 112
  | pendingActivateEpoch : u64 @ 120
  | pendingPropId : u64 @ 128
  | payer : pubkey @ 136

/-- Governance's record. -/
svm_struct GovProposal unmarked where
  | magic : u32 @ 0
  | passed : u8 @ 4
  | actionKind : u8 @ 5
  | targetKind : u8 @ 6
  | pad : u8 @ 7
  | realm : pubkey @ 8
  | proposalId : u64 @ 40
  | targetKey : pubkey @ 48
  | receiptProgram : pubkey @ 80
  | newValue : u64 @ 112
  | votingEndSlot : u64 @ 120
  | snapshotSupply : u64 @ 128
  | yesVotes : u64 @ 136


/-- The mark that a proposal was applied. -/
svm_struct AppliedProposal marker "INCA" error Err.invalidAccountData where
  | cfg : pubkey @ 8
  | proposalKey : pubkey @ 40
  | proposalId : u64 @ 72
  | closeSlot : u64 @ 80
  | payer : pubkey @ 88

/-- The first word of a Governance proposal, "GVRP", its vetoed and passed states. The kinds are Governance's. -/
def PROPOSAL : UInt32 := 0x50525647
export Percolator.GovernanceModule (ADD_TARGET SET_WEIGHT SET_RATE)
def VETOED : UInt8 := 2
def PASSED : UInt8 := 1

end Percolator.Incentives
