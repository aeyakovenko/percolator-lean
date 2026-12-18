import LeanSVM.Verify.HandlerStore
import Percolator.InsuranceModule

/-! Insurance and buffer receipt contracts over the account database. -/
namespace Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM LeanSVM.Verify HandlerContract Percolator.InsuranceModule

/-- Typed view of the `InsReceipt` account (`InsRecOff`). -/
svm_struct InsReceipt where
  | magic : u32 @ 0
  | bucket : u32 @ 4
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128

abbrev recOf (c : Chain) (k : Pubkey) : InsReceipt := InsReceipt.readBytes (c.acctOrEmpty k).data

def cancelMetas (receipt owner : Pubkey) : List TxAccMeta := [⟨receipt, true⟩, ⟨owner, false⟩]

def cancelFields (slot : UInt64) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, 0), (InsRecOff.withdrawRequestSlot, 0),
   (InsRecOff.withdrawUnlockSlot, 0), (InsRecOff.exitCapPayout, 0), (InsRecOff.startSlot, slot)]

/-- Cancellation clears a queued withdrawal and restarts the risk clock.
    The stored owner must sign even when no withdrawal is pending. -/
def cancelContract (c : Chain) (receipt owner : Pubkey) : Contract :=
  .seq (.signed owner) (.seq (.require ((c.acctOrEmpty receipt).data.size == InsReceipt.size.toNat &&
    (recOf c receipt).magic == MAGIC_INS_RECPT && (recOf c receipt).owner == owner))
    (.words receipt (cancelFields c.slot)))

variable {pid receipt owner : Pubkey} {c : Chain} {sg : List Pubkey}

theorem cancel_enabled :
    (cancelContract c receipt owner).Enabled (fun _ _ => False) ⟨pid, cancelMetas receipt owner, sg⟩
      c.acctOrEmpty ↔ owner ∈ sg ∧ (c.acctOrEmpty receipt).owner = pid ∧
    (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
    (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).owner = owner := by
  simp only [cancelContract, Contract.Enabled, Contract.apply, Bool.and_eq_true, beq_iff_eq]
  constructor
  · exact fun ⟨auth, ⟨⟨size, magic⟩, mine⟩, effects⟩ => ⟨auth, effects.1.2.1, size, magic, mine⟩
  rintro ⟨auth, own, size, magic, mine⟩
  refine ⟨auth, ⟨⟨size, magic⟩, mine⟩, Contract.words_enabled ?_ own ?_⟩
  · simp [metaIsWritable, cancelMetas]
  · rw [size]
    simp [Contract.Fits, cancelFields]
    decide

end Percolator.Verify.PromiseInsBufDelayedExitFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufDelayedExitFwd."
