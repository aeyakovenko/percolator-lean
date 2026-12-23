import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionBetween

/-!
# Percolator.Vault.Proofs.VaultQueueRecord

What one successful Op 6 did to the chain: the checks it passed and the words of the two records it wrote.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault

theorem cancel_safe : cancel.toUpdate2.Safe := by dsl_safe cancel

theorem cancel_bounded : cancel.toUpdate2.Bounded := by dsl_bounded cancel

theorem request_safe (now : UInt64) : (request now).toUpdate2.Safe := by
  refine (request now).safe (spec₁ := vaultSpec) (spec₂ := receiptSpec)
    (Or.inl (List.Mem.head _)) (List.Mem.head _) rfl rfl (List.Mem.tail _ (List.Mem.head _)) rfl rfl ?_
  intro x a slot b _ _ _ _ _
  simp only [request, vaultSpec, receiptSpec, Writes.put, Writes.nil, Contract.Fits]
  refine ⟨?_, ?_⟩
  all_goals
    repeat (refine List.forall_mem_cons.2 ⟨by dsimp only; decide, ?_⟩)
    exact fun _ none => nomatch none

/-- A successful cancel had the owner's signature on their own receipt of this vault, and left exactly these
    words. Nothing else of the two records, and no other account, was written. -/
theorem cancel_ran {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : cancel.entry getClockSlot PErr.aliasedAccounts ACC_MEM_LO st = .ok () post) :
    ∃ count : 3 ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex 3 count)
      let pending := byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat
      let queued := byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat
      let cum := accrued (byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat)
        (byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat) pending c.slot
        (byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat)
      x.signer 2 = true ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.vault.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.owner.toNat = x.key 2 ∧
      pending ≤ queued ∧ x.key 0 ≠ x.key 1 ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then
          some (((Contract.words (x.key 1) [(PvRecOff.cumShareSlots, cum),
              (PvRecOff.lastAccrualSlot, c.slot), (PvRecOff.pendingWithdrawShares, 0),
              (PvRecOff.withdrawRequestSlot, 0), (PvRecOff.withdrawUnlockSlot, 0),
              (PvRecOff.exitCapPayout, 0), (PvRecOff.startSlot, c.slot)]).apply
            ((Contract.words (x.key 0) [(PvOff.totalPendingShares, queued - pending)]).apply c.acctOrEmpty)) k)
        else c.accts k := by
  obtain ⟨count, v, new, sat, read, compute, distinct, accts⟩ :=
    cancel.ran cancel_safe cancel_bounded _ bounds same stack now run
  refine ⟨count, ?_⟩
  dsimp only
  have signed := (sat (2, { signer := true }) (by simp [cancel])).signer rfl
  dsl_unpack cancel at read compute
  obtain ⟨owned, rfl⟩ := read
  obtain ⟨_, ⟨enough, rfl⟩, rfl⟩ := compute
  dsl_unpack ownReceipt at owned
  exact ⟨signed, owned.2.2.1, owned.2.2.2, enough, distinct, fun k => accts k⟩

end Percolator.PercolatorVault.Queue
