import LeanSVM.Verify.QueryClose
import LeanSVM.Verify.HygieneCheck

/-!
# Percolator.Verify.ClosedAccount

What is in memory right after an account was closed: `target` has no lamports, no data and the System program as its
owner, `dest` has the new balance, and nothing else changed.
-/
set_option autoImplicit false

namespace Percolator.Verify.ClosedAccount
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame

/-- The header of a closed account. -/
structure Empty (s : SvmState) (acc : AccountView) : Prop where
  lamports : s.readU64 (acc + ABI.accLamportsOffset) = 0
  length : s.readU64 (acc + ABI.accDataLenOffset) = 0
  owner : readPubkey s (acc + ABI.accOwnerOffset) = Pubkey.zero

private theorem at_offset {acc : AccountView} (bound : acc.toNat + 88 ≤ 2 ^ 64) {off : UInt64}
    (small : off.toNat < 88) : (acc + off).toNat = acc.toNat + off.toNat :=
  u64_add_toNat_noWrap (by omega)

variable {target dest : AccountView} {total : UInt64} {w : SvmState}

/-- A close writes only owner, lamports and length of `target`, and the lamports of `dest`. -/
theorem closed_frame (boundT : target.toNat + 88 ≤ 2 ^ 64) (boundD : dest.toNat + 88 ≤ 2 ^ 64) :
    MemStackOr w (Contract.closedState target dest total w) (fun x =>
      inSpan (target + ABI.accOwnerOffset) 48 x ∨ inSpan (dest + ABI.accLamportsOffset) 8 x) :=
  (Query.Close.release_exec target dest total w boundT boundD).mem

theorem closed_empty (bound : target.toNat + 88 ≤ 2 ^ 64) :
    Empty (Contract.closedState target dest total w) target := by
  have own : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := at_offset bound (by decide)
  have lam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := at_offset bound (by decide)
  have len : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := at_offset bound (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold Contract.closedState
  refine ⟨?_, ?_, readPubkey_writePubkey_same _ _ _ (by omega)⟩
  · rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_writeU64_same']
  · rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_writeU64_same']

theorem closed_paid (boundT : target.toNat + 88 ≤ 2 ^ 64) (boundD : dest.toNat + 88 ≤ 2 ^ 64)
    (apart : target.toNat + 88 ≤ dest.toNat ∨ dest.toNat + 88 ≤ target.toNat) :
    (Contract.closedState target dest total w).readU64 (dest + ABI.accLamportsOffset) = total := by
  have own : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := at_offset boundT (by decide)
  have lam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := at_offset boundT (by decide)
  have len : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := at_offset boundT (by decide)
  have paid : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := at_offset boundD (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold Contract.closedState
  rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
      unfold inSpan at hx ⊢
      omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (by
      unfold inSpan at hx ⊢
      omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (by
      unfold inSpan at hx ⊢
      omega),
    readU64_writeU64_same']

/-- A handler that ends in `Query.Close.tail` ends in the closed state, up to the log. -/
theorem tail_state {event : Query.Event} {t : SvmState}
    (run : Query.Close.tail target dest total event w = .ok () t) :
    t.mem = (Contract.closedState target dest total w).mem ∧ t.stackSp.toNat ≤ w.stackSp.toNat ∧ t.slot = w.slot := by
  unfold Query.Close.tail at run
  obtain ⟨_, u, released, log⟩ := (bind_ok_iff ..).mp run
  rw [Query.Close.release_run] at released
  cases released
  obtain ⟨post, exec, same⟩ := Contract.logged event.id event.a event.b event.c event.d
    (Contract.closedState target dest total w)
  have eq : event.emit (Contract.closedState target dest total w) = .ok () post := exec.run
  rw [eq] at log
  cases log
  exact ⟨same, exec.spGe, exec.slotEq⟩

theorem Empty.of_mem_eq {s t : SvmState} {acc : AccountView} (same : t.mem = s.mem) (empty : Empty s acc) :
    Empty t acc where
  lamports := (readU64_eq_of_mem_eq fun _ _ => congrFun same _).trans empty.lamports
  length := (readU64_eq_of_mem_eq fun _ _ => congrFun same _).trans empty.length
  owner := by
    have own := empty.owner
    unfold readPubkey SvmState.readU64 SvmState.readU32 at own ⊢
    rw [same]
    exact own

end Percolator.Verify.ClosedAccount

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.ClosedAccount."
