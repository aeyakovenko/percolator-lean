import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Incentives.Audit.History

/-!
# Percolator.Incentives.Proofs.Unknown

Only the fourteen opcodes of the table run anything.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch

theorem unknownRefused : UnknownRefused := by
  intro c ms sg ix pid st post bounds same unknown run
  rw [entry_rows] at run
  obtain ⟨h, ⟨op, parsed, member⟩, -⟩ := (dispatchRows_iff (rows := rows) (by decide)).mp run
  have small : op.toNat < 14 := by
    have all : rows.all (fun r => r.1.toNat < 14) = true := rfl
    exact of_decide_eq_true (List.all_eq_true.mp all _ member)
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  obtain ⟨n, acc, slice, program, parse, long, byte⟩ := parsed
  rcases unknown with empty | big
  · have again := parse.symm.trans valid.parseIxOnly_valid
    injection again with value _
    have len : slice.len = UInt64.ofNat ix.size := congrArg (fun v => v.2.2.1.len) value
    rw [len, empty] at long
    exact absurd long (by decide)
  · have nonEmpty : 0 < ix.size := by
      refine Nat.pos_of_ne_zero fun zero => ?_
      have again := parse.symm.trans valid.parseIxOnly_valid
      injection again with value _
      have len : slice.len = UInt64.ofNat ix.size := congrArg (fun v => v.2.2.1.len) value
      rw [len, zero] at long
      exact absurd long (by decide)
    obtain ⟨n', acc', slice', program', parse', -, byte'⟩ := Handler.opcodeInput_at (pid := pid) bounds same nonEmpty
    have again := parse.symm.trans parse'
    injection again with value _
    have slices : slice = slice' := congrArg (fun v => v.2.2.1) value
    rw [← slices] at byte'
    rw [byte.symm.trans byte'] at small
    omega

#print axioms unknownRefused

end Percolator.Incentives
