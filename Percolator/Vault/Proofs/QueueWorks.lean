import Percolator.Vault.Proofs.QueueWords

/-!
# Percolator.Vault.Proofs.QueueWorks

Promise 6 of `Percolator.Vault.Audit.Queue`: a cancel that meets its conditions succeeds.
-/
namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue

theorem cancelWorks : CancelWorks := by
  intro c pid ms sg ix S key three writable tagged signed isVault isReceipt live0 live1 owner vault enough
  have count : 3 ≤ ms.length := Nat.le_of_eq three.symm
  let P := StrictInput.Prefix.ofLocal 3 S
  let st : SvmState := { P.slots.sPre with stackSp := STACK_MEM_HI }
  have now : st.slot = c.slot := rfl
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st rfl
  have verified := cancel.verify_prefix cancel_safe cancel_bounded P PErr.aliasedAccounts STACK_MEM_HI _ count clock
  rw [now] at verified
  let x := Query.inputs c ms sg ix pid (prefixIndex 3 count)
  have distinct : key 0 ≠ key 1 := by
    have zero : 0 < ms.length := by omega
    have one : 1 < ms.length := by omega
    intro same
    have : (ms.map TxAccMeta.key)[0]'(by simpa using zero) = (ms.map TxAccMeta.key)[1]'(by simpa using one) := by
      simpa [key, List.getD_eq_getElem?_getD, zero, one] using same
    exact List.pairwise_iff_getElem.mp S.keys 0 1 _ _ Nat.zero_lt_one this
  have keys : ∀ i : Fin 3, x.key i = key i.val := fun i =>
    (show _ = (ms.getD i.val ⟨default, false⟩).key by
      simp [x, Query.inputs, prefixIndex, List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_le i.isLt count])
  let v : PercolatorVault.Queue.Cancel :=
    ⟨byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat,
      byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat⟩
  have acct : ∀ i : Fin 3, x.acct i = c.acctOrEmpty (key i.val) := fun i => keys i ▸ rfl
  have wr : ∀ i : Fin 3, i.val < 2 → x.writable i = true := fun i low => by
    have at_ : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt count
    have member : ms[i.val] ∈ ms.take 2 :=
      List.mem_take_iff_getElem.mpr ⟨i.val, Nat.lt_min.mpr ⟨low, at_⟩, rfl⟩
    exact List.any_eq_true.mpr ⟨ms[i.val], List.getElem_mem at_, by
      simp [writable _ member, prefixIndex]⟩
  have record : ∀ (i : Fin 3) (size magicOff : UInt64) (magic : UInt32), i.val < 2 →
      Record c pid (key i.val) size magicOff magic → (c.acctOrEmpty (key i.val)).lamports ≠ 0 →
      AccountSpec.Sat x i
        { writable := true, owner := .program, minSize := size, tag := some (magicOff, magic),
          errTag := PErr.invalidMagic } := fun i size magicOff magic low ⟨own, sized, mark⟩ live => by
    refine
      { writable := fun _ => wr i low, signer := (fun h => nomatch h), owner := ?_, minSize := fun _ => ?_,
        magic := (fun _ _ h => nomatch h), tag := fun off expected h => ?_, lamports := fun _ => ?_ }
    · change (x.acct i).owner = pid
      rw [acct]
      exact own
    · rw [acct, sized, UInt64.ofNat_toNat]
      exact UInt64.le_refl _
    · cases h
      rw [acct]
      exact mark
    · rw [acct]
      exact live
  have read : cancel.toUpdate2.read.eval x = .ok v := by
    refine (guardedRead_eval_ok_iff _ _ _ _ x v).mpr ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [cancel, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact record 0 _ _ _ (by decide) isVault live0
      · exact record 1 _ _ _ (by decide) isReceipt live1
      · exact
          { writable := (fun h => nomatch h)
            signer := (fun _ => decide_eq_true (show x.key 2 ∈ sg from keys 2 ▸ signed))
            owner := trivial
            minSize := (fun h => absurd h (by decide))
            magic := (fun _ _ h => nomatch h)
            tag := (fun _ _ h => nomatch h)
            lamports := (fun h => nomatch h) }
    · intro p hp
      simp only [cancel, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      change x.key 0 ≠ x.key 1
      rw [keys, keys]
      exact distinct
    · dsl_unpack cancel
      refine ⟨?_, rfl⟩
      dsl_unpack ownReceipt
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsl_unpack exactSize
        rw [acct]
        change UInt64.ofNat (c.acctOrEmpty (key 0)).data.size = PvOff.size
        rw [isVault.2.1, UInt64.ofNat_toNat]
      · dsl_unpack exactSize
        rw [acct]
        change UInt64.ofNat (c.acctOrEmpty (key 1)).data.size = PvRecOff.size
        rw [isReceipt.2.1, UInt64.ofNat_toNat]
      · rw [acct, keys]
        exact vault
      · rw [acct, keys]
        exact owner
  have eval : ∃ fields, cancel.toUpdate2.eval x c.slot = .ok fields := by
    refine ⟨(_, _), (cancel.toUpdate2.eval_ok x c.slot _ _).mpr ⟨tagged, v, read,
      (v.queued - v.pending, accrued v.cum v.shares v.pending c.slot v.last), ?_, rfl, rfl⟩⟩
    change Except.bind (if v.pending ≤ v.queued then .ok (v.queued - v.pending) else .error Err.arithmeticOverflow)
      _ = _
    have le : v.pending ≤ v.queued := by
      change byteArrayReadU64 (x.acct 1).data _ ≤ byteArrayReadU64 (x.acct 0).data _
      rw [acct, acct]
      exact enough
    rw [ite_eq_left le]
    rfl
  obtain ⟨_, post, cert, _⟩ := verified.forward ((cancel.toUpdate2.enabled cancel_safe _ _).mpr eval)
  refine ⟨commitIx c ms sg post, st, post, rfl, rfl, now, ?_, rfl⟩
  have same : st.mem = (serializeTx c ms sg ix pid).mem := rfl
  rw [cancelEntry_eq, CheckedDispatch.exactly_run S.bounds same]
  simp only [three, Nat.lt_irrefl, ↓reduceIte]
  exact cert.run

end Percolator.Vault.Audit.Queue
