import LeanSVM.Verify.Arguments
import Percolator.Governance.Impl.Lock
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslBranch

/-!
# Open a proposal (Op 3)

Anyone can open one, in an unused account of this program that signs. The votes of the realm decide about it, and
nothing in the realm changes except the number that the next proposal gets.
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery

accounts Propose := realm, proposal, mint

structure Proposed where
  actionKind     : UInt8
  targetKind     : UInt8
  newValue       : UInt64
  targetKey      : Pubkey
  receiptProgram : Pubkey
  realm          : Pubkey
  number         : UInt64
  period         : UInt64
  supply         : UInt64

structure Opened where
  votingEnd  : UInt64
  nextNumber : UInt64

/-- The first eight bytes of a proposal that is open: the magic number, `passed = 0`, and the two kinds. -/
@[inline] def openWord (actionKind targetKind : UInt8) : UInt64 :=
  GOV_PROP_MAGIC.toUInt64 ||| actionKind.toUInt64 <<< 40 ||| targetKind.toUInt64 <<< 48

/-- The data of op 3, after the op. -/
arguments ProposeArgs where
  actionKind : u8
  targetKind : u8
  newValue : u64
  targetKey : pubkey
  receiptProgram : pubkey

open Propose in
/-- Op 3. The proposal is an unused account of this program that signs, the mint is the realm's. -/
@[inline] def proposeHandler (_now : UInt64) : Handler 2 (Fin count) ProposeArgs.len Proposed Opened where
  targets := DslBranch.vec2 realm proposal
  specs := [(realm, { realmSpec with writable := true }), (proposal, {
      writable := true
      signer := true
      owner := .program
      minSize := GovProposal.size
      exactSize := some GovProposal.size
      tag := some (GovProposal.magicOff, 0)
      errTag := Err.accountAlreadyInitialized }), (mint, { minSize := 82 })]
  distinct := [(realm, proposal)]
  errAlias := GErr.aliased
  read := do
    Query.check (← Query.same (.field realm GovRealm.mintOff) (.account mint)) GErr.mintMismatch
    let supply ← Query.word mint 36
    Query.check (supply > 0) GErr.badParams
    let kind ← ProposeArgs.arg.actionKind
    Query.check (kind <= VETO) GErr.badParams
    return ⟨kind, ← ProposeArgs.arg.targetKind, ← ProposeArgs.arg.newValue, ← ProposeArgs.arg.targetKey,
      ← ProposeArgs.arg.receiptProgram, ← readKey realm,
      ← Query.word realm GovRealm.nextProposalIdOff, ← Query.word realm GovRealm.votingPeriodSlotsOff, supply⟩
  compute := fun v slot => do
    let votingEnd ← Scalar.add slot v.period
    let nextNumber ← Scalar.add v.number 1
    return ⟨votingEnd, nextNumber⟩
  fields := fun i v _ new => DslBranch.vec2
    (Writes.put GovRealm.nextProposalIdOff new.nextNumber Writes.nil)
    (Writes.put GovProposal.magicOff (openWord v.actionKind v.targetKind) <|
      putPubkey GovProposal.realmOff v.realm <|
      Writes.put GovProposal.proposalIdOff v.number <|
      putPubkey GovProposal.targetKeyOff v.targetKey <|
      putPubkey GovProposal.receiptProgramOff v.receiptProgram <|
      Writes.put GovProposal.newValueOff v.newValue <|
      Writes.put GovProposal.votingEndSlotOff new.votingEnd <|
      Writes.put GovProposal.snapshotSupplyOff v.supply <|
      Writes.put GovProposal.yesVotesOff 0 Writes.nil) i
  event := fun v _ new => ⟨3, v.number, new.votingEnd, v.supply, 0⟩

end Percolator.GovernanceModule
