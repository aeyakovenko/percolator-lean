import Percolator.Vault.Audit.Requests
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Vault.Proofs.QueueFresh

/-!
# Percolator.Vault.Proofs.RequestsPromises

`Percolator.Vault.Audit.Requests`: what a successful request (Op 5) and cancel (Op 6) say.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Requests

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator.PercolatorVault Percolator.PercolatorVault.Queue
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

end Percolator.Vault.Audit.Requests
