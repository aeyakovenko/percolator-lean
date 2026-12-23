import LeanSVM.Verify.TransactionStepFacts

/-! # When a declared handler succeeds -/
namespace Percolator.Core.Proofs.EntryWorks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {len : UInt64}
  {α β : Type}

/-- If the accounts are distinct and meet their specs, and reading and computing succeed, the entry succeeds. -/
theorem entry_works {k n : Nat} (h : VerifiedHandlerNEv k (Fin n) len α β) (safe : h.toUpdateNEv.Safe)
    (bound : h.toUpdateNEv.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (data : len.toNat ≤ ix.size) {a : α} {b : β}
    (all : let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) ∧
      h.read.eval x = .ok a ∧ (h.compute a c.slot).eval = .ok b) {st : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) :
    ∃ post, h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post := by
  obtain ⟨specs, apart, read, compute⟩ := all
  have distinct : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have verified := h.toUpdateNEv.verifyAt safe bound distinct.slots (prefixIndex n count)
    (fun j => distinct.full _ j.isLt) st same st.slot
    (prog := h.entry getClockSlot dupErr ACC_MEM_LO) clock (by
      unfold VerifiedHandlerNEv.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid := verified.valid
  rw [now] at valid
  cases run : h.entry getClockSlot dupErr ACC_MEM_LO st with
  | ok _ post => exact ⟨post, rfl⟩
  | err e t =>
    rw [run] at valid
    cases valid with
    | err off =>
      refine absurd ?_ off
      have eval := (h.toUpdateNEv.eval_ok_iff (Query.inputs c ms sg ix pid (prefixIndex n count)) c.slot _ _).mpr
        ⟨data, a, (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read _ a).mpr ⟨specs, apart, read⟩, b,
          compute, rfl, rfl⟩
      obtain ⟨keys, each⟩ := safe _ _ _ _ eval
      dsimp only [UpdateNEv.model, UpdateNEv.evalWords]
      rw [eval]
      exact contractNGo_enabled k _ _ (.require true) rfl (fun _ => rfl) keys each

end Percolator.Core.Proofs.EntryWorks
