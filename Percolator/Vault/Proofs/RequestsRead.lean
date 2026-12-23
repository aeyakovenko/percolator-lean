import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Vault.Audit.Requests
import Percolator.Vault.Proofs.QueueFresh

/-!
# Percolator.Vault.Proofs.RequestsRead

For `Percolator.Vault.Audit.Requests`: from the program's entry to the handler, and reading the records afterwards.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Requests

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue
open Percolator.Vault Percolator.Core
open Percolator.PercolatorVault.V3 (entry rows)

/-! ## From the program's entry to the handler -/

/-- A successful call whose data starts with the byte of `handler`'s row ran `handler`. -/
theorem ran {op : UInt8} {n : Nat} (d : Attempt entry op n) (handler : Ptr → SolanaM Unit)
    (row : (op, handler) ∈ rows) (ok : d.ok) :
    RanCalling handler d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  have dispatch : entry ACC_MEM_LO d.start = handler ACC_MEM_LO d.start :=
    Handler.dispatchRows_run d.fits d.opcode.1 (d.opcode.2.symm ▸ row) (by decide)
  obtain ⟨post, run⟩ := ok
  refine ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, dispatch ▸ run, ?_, ?_⟩
  · unfold Attempt.committed
    rw [run]
  · unfold Attempt.calls
    rw [run]

/-! ## Reading afterwards -/

/-- An account that the call leaves with lamports is not removed. -/
theorem kept {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (k : Pubkey)
    (live : (d.committed.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  obtain ⟨post, run⟩ := ok
  have is : d.after = removeEmptied d.c d.committed := by
    unfold Attempt.after
    rw [run]
  rw [is]
  unfold removeEmptied Chain.acctOrEmpty at *
  dsimp only
  cases h : d.committed.accts k with
  | none => simp only
  | some a =>
    simp only [h] at live ⊢
    rw [ite_eq_right fun gone => live gone.1]

/-- A byte that no write overlaps is as before. -/
theorem byte_outside (ws : Contract.Words) (a : ChainAcct) (j : Nat)
    (apart : ∀ w ∈ ws, j < w.1.toNat ∨ w.1.toNat + 8 ≤ j) :
    byteArrayRead (afterWrites a ws) j = byteArrayRead a.data j := by
  induction ws generalizing a with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨off, v⟩ := w
    rw [Audit.Queue.after_cons, ih _ fun w hw => apart w (List.mem_cons_of_mem _ hw)]
    change byteArrayRead (patch a.data off.toNat (u64ToLeBytes v)) j = _
    have len : (u64ToLeBytes v).length = 8 := rfl
    have out : j < off.toNat ∨ off.toNat + 8 ≤ j := apart (off, v) List.mem_cons_self
    by_cases small : j < a.data.size
    · rw [patch_byte small]
      rcases out with below | above
      · rw [ite_eq_right (by omega)]
        simp [byteArrayRead, small]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
        simp [byteArrayRead, small]
    · simp [byteArrayRead, patch_size, small]

/-! ## Words that no write overlaps -/

section Outside

variable (ws : Contract.Words) (a : ChainAcct) (p : Nat)

theorem u16_outside (apart : ∀ w ∈ ws, p + 2 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU16 (afterWrites a ws) p = byteArrayReadU16 a.data p := by
  have b : ∀ j, j < 2 → byteArrayRead (afterWrites a ws) (p + j) = byteArrayRead a.data (p + j) := fun j h =>
    byte_outside ws a _ fun w hw => by
      have := apart w hw
      omega
  unfold byteArrayReadU16
  rw [show byteArrayRead (afterWrites a ws) p = _ from b 0 (by omega), b 1 (by omega)]
  rfl

theorem u32_outside (apart : ∀ w ∈ ws, p + 4 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU32 (afterWrites a ws) p = byteArrayReadU32 a.data p := by
  have b : ∀ j, j < 4 → byteArrayRead (afterWrites a ws) (p + j) = byteArrayRead a.data (p + j) := fun j h =>
    byte_outside ws a _ fun w hw => by
      have := apart w hw
      omega
  unfold byteArrayReadU32
  rw [show byteArrayRead (afterWrites a ws) p = _ from b 0 (by omega), b 1 (by omega), b 2 (by omega),
    b 3 (by omega)]
  rfl

theorem u64_outside (apart : ∀ w ∈ ws, p + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU64 (afterWrites a ws) p = byteArrayReadU64 a.data p := by
  unfold byteArrayReadU64
  rw [u32_outside ws a p fun w hw => by have := apart w hw; omega,
    u32_outside ws a (p + 4) fun w hw => by have := apart w hw; omega]

theorem key_outside (apart : ∀ w ∈ ws, p + 32 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadPubkey (afterWrites a ws) p = byteArrayReadPubkey a.data p := by
  unfold byteArrayReadPubkey
  rw [u64_outside ws a p fun w hw => by have := apart w hw; omega,
    u64_outside ws a (p + 8) fun w hw => by have := apart w hw; omega,
    u64_outside ws a (p + 16) fun w hw => by have := apart w hw; omega,
    u64_outside ws a (p + 24) fun w hw => by have := apart w hw; omega]

end Outside

/-- Goals `read after off = read before off`, for offsets no write overlaps. -/
macro "untouched" : tactic => `(tactic| (
  first
  | refine key_outside _ _ _ ?_
  | refine u64_outside _ _ _ ?_
  | refine u32_outside _ _ _ ?_
  | refine u16_outside _ _ _ ?_
  | refine byte_outside _ _ _ ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide))

theorem vault_record (a : ChainAcct) (v : UInt64) :
    Rec.Vault.readBytes (afterWrites a [(PvOff.totalPendingShares, v)]) =
      { Rec.Vault.readBytes a.data with totalPendingShares :=
          (Rec.Vault.readBytes (afterWrites a [(PvOff.totalPendingShares, v)])).totalPendingShares } := by
  unfold Rec.Vault.readBytes
  dsimp only
  rw [Rec.Vault.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩ <;> untouched

end Percolator.Vault.Audit.Requests
