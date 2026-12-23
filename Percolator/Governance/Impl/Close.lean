import LeanSVM.Verify.HandlerClosesForm
import Percolator.Governance.Impl.Lock

/-!
# Close what is no longer needed (Ops 7 and 9)

The whole rent is paid out, and the address holds nothing afterwards.
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

/-! ### Op 7 `CloseVoteEscrow` -/

accounts CloseEscrow := escrow, owner

open CloseEscrow in
/-- An escrow of the signer, without coins and with its lock over. Returns nothing to write. -/
@[inline] def emptyEscrow (_now : UInt64) : Handler 1 (Fin count) 1 UInt64 Unit where
  targets := fun _ => escrow
  specs := [(escrow, { escrowSpec with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC)
    errTag := GErr.badMagic }), (owner, { signer := true, writable := true })]
  errAlias := GErr.aliased
  read := do
    Query.check (← Query.same (.field escrow VoteEscrow.ownerOff) (.account owner)) GErr.notOwner
    Query.check ((← Query.word escrow VoteEscrow.amountOff) == 0) GErr.insufficient
    Query.word escrow VoteEscrow.unlockSlotOff
  compute := fun until_ slot => Scalar.require (until_ ≤ slot) GErr.stillLocked
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ _ _ => ⟨7, 0, 0, 0, 0⟩

/-- Op 7. Data: `[7]`. The rent goes to the owner of the escrow. -/
@[inline] def closeEscrowHandler (now : UInt64) : Handler 1 (Fin CloseEscrow.count) 1 UInt64 Unit :=
  (emptyEscrow now).closes 0 CloseEscrow.owner

/-! ### Op 9 `CloseProposal` -/

accounts CloseProposal := proposal, realm, receiver

structure Failed where
  mayClose : Bool
  endSlot  : UInt64
  period   : UInt64

open CloseProposal in
/-- A proposal of the realm that can no longer pass, or a veto whose time is over. -/
@[inline] def failedProposal (_now : UInt64) : Handler 1 (Fin count) 1 Failed Unit where
  targets := fun _ => proposal
  specs := [(proposal, {
      writable := true
      owner := .program
      minSize := GovProposal.size
      exactSize := some GovProposal.size
      tag := some (GovProposal.magicOff, GOV_PROP_MAGIC)
      errTag := GErr.badMagic }), (realm, realmSpec), (receiver, { writable := true })]
  errAlias := GErr.aliased
  read := do
    Query.check (← Query.same (.field proposal GovProposal.realmOff) (.account realm)) GErr.realmMismatch
    let passed ← Query.byte proposal GovProposal.passedOff
    let kind ← Query.byte proposal GovProposal.actionKindOff
    return ⟨passed == 0 || kind == VETO, ← Query.word proposal GovProposal.votingEndSlotOff,
      ← Query.word realm GovRealm.votingPeriodSlotsOff⟩
  compute := fun v slot => do
    Scalar.require v.mayClose GErr.alreadyPassed
    let last ← Scalar.add v.endSlot v.period
    Scalar.require (last ≤ slot) GErr.badParams
  fields := fun _ _ _ _ => Writes.nil
  event := fun v _ _ => ⟨9, v.endSlot, 0, 0, 0⟩

/-- Op 9. Data: `[9]`. Nobody has to sign. The rent goes to the account that the instruction names. -/
@[inline] def closeProposalHandler (now : UInt64) : Handler 1 (Fin CloseProposal.count) 1 Failed Unit :=
  (failedProposal now).closes 0 CloseProposal.receiver

end Percolator.GovernanceModule
