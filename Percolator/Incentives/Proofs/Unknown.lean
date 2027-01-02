import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Incentives.Audit.Calls
import Percolator.Incentives.Audit.History

/-!
# Percolator.Incentives.Proofs.Unknown

Only the fourteen opcodes of the table run anything, and each call is one of the instructions on the pages.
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

theorem described : EveryCallIsDescribed := by
  intro dep c c' ms sg ix calls program step entry_
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at program
  subst program
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have ran : RanCalling entry c ms sg ix progId c' calls := ran
  rw [entry_rows] at ran
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  have go (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit) (bad : UInt64) (byte : byteArrayRead ix 0 = op)
      (exact_ : RanCalling (CheckedDispatch.exactly n one bad) c ms sg ix progId c' calls) (small : n < 2 ^ 64) :
      ∃ d : Attempt entry op n, Ran d ⟨progId, entry, offCurve, progPda, user, pda⟩ c entry_ c' := by
    obtain ⟨count, -⟩ := RanCalling.exactly bounds exact_ small
    obtain ⟨a, chain, pid, signers, data, metas, ok, committed, made⟩ :=
      Attempt.ofStepAt step ⟨long, byte⟩ (Nat.le_of_eq count.symm)
    exact ⟨a, ok, pid, chain, committed, by rw [metas, signers, data, made]⟩
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨d, is⟩ := go 0 _ _ _ h done (by decide)
    exact .inl ⟨d, is⟩
  · obtain ⟨d, is⟩ := go 1 _ _ _ h done (by decide)
    exact .inr (.inl ⟨d, is⟩)
  · obtain ⟨d, is⟩ := go 2 _ _ _ h done (by decide)
    exact .inr (.inr (.inl ⟨d, is⟩))
  · obtain ⟨d, is⟩ := go 3 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inl ⟨d, is⟩)))
  · obtain ⟨d, is⟩ := go 4 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))
  · obtain ⟨d, is⟩ := go 5 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))
  · obtain ⟨d, is⟩ := go 6 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))
  · obtain ⟨d, is⟩ := go 7 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))
  · obtain ⟨d, is⟩ := go 8 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))
  · obtain ⟨d, is⟩ := go 9 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))))
  · obtain ⟨d, is⟩ := go 10 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))))
  · obtain ⟨d, is⟩ := go 11 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))))))
  · obtain ⟨d, is⟩ := go 12 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))))))
  · obtain ⟨d, is⟩ := go 13 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d, is⟩))))))))))))

#print axioms unknownRefused
#print axioms described

end Percolator.Incentives
