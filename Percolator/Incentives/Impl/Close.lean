import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.DispatchRows
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.Close

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Ops 6 (`CloseReceiptCheckpoint`) and 7 (`CloseAppliedProposal`) as declared handlers. Both close a record and
give its lamports back.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite

accounts CloseAcc := applied, payer
accounts CloseChk := cfg, chk, owner

/-! ### Op 7: close an applied marker. Data: `[7]`. -/

open CloseAcc in
@[inline] def closeAppliedBase (_ : UInt64) : Handler 1 (Fin CloseAcc.count) 1 UInt64 Unit where
  targets := fun _ => applied
  specs := [(applied, AppliedProposal.account { writable := true }), (payer, { writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (AppliedProposal.q.payer applied) (.account payer)) notOwner
    AppliedProposal.q.closeSlot applied
  compute := fun closeSlot slot => Scalar.require (closeSlot <= slot) tooEarly
  fields := fun _ _ _ _ => Writes.nil
  event := fun closeSlot slot _ => ⟨7, closeSlot, slot, 0, 0⟩

@[inline] def closeApplied (now : UInt64) : Handler 1 (Fin CloseAcc.count) 1 UInt64 Unit :=
  (closeAppliedBase now).closes 0 CloseAcc.payer

/-! ### Op 6: close a receipt checkpoint. Data: `[6, forfeit : u8]`. -/

structure ChkView where
  genesis : UInt64
  len : UInt64
  epoch : UInt64

open CloseChk in
@[inline] def closeCheckpointBase (_ : UInt64) : Handler 1 (Fin CloseChk.count) 2 ChkView Unit where
  targets := fun _ => chk
  specs := [(owner, { signer := true, writable := true }), (chk, ReceiptCheckpoint.account { writable := true }),
    (cfg, IncentiveConfig.account {})]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 2) Err.invalidInstructionData
    check (← same (ReceiptCheckpoint.q.cfg chk) (.account cfg)) notOwner
    check (← same (ReceiptCheckpoint.q.owner chk) (.account owner)) notOwner
    let claimed ← ReceiptCheckpoint.q.hasClaimed chk
    let score ← ReceiptCheckpoint.q.epochScore chk
    let forfeit ← argByteAt 1
    check (claimed == 1 || score == 0 || forfeit == 1) unclaimed
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
        ← ReceiptCheckpoint.q.lastEpoch chk⟩
  compute := fun v slot => do
    let span ← Scalar.mulDiv v.epoch v.len 1
    let start ← Scalar.add v.genesis span
    let end_ ← Scalar.add start v.len
    let open_ ← Scalar.add end_ (v.len >>> 1)
    Scalar.require (open_ <= slot) tooEarly
  fields := fun _ _ _ _ => Writes.nil
  event := fun v slot _ => ⟨6, v.epoch, slot, 0, 0⟩

@[inline] def closeCheckpoint (now : UInt64) : Handler 1 (Fin CloseChk.count) 2 ChkView Unit :=
  (closeCheckpointBase now).closes 0 CloseChk.owner

def closeAppliedEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly closeApplied getClockSlot 1 input
def closeCheckpointEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly closeCheckpoint getClockSlot 1 input

end Percolator.Incentives
