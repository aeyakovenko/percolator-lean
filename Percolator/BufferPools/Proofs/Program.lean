import LeanSVM.Verify.HandlerMeets
import Percolator.BufferPools.Audit.BufferPoolsAll

/-! # `BufferPoolsModule.dispatch` runs only the handlers of its table, the operations on the pages -/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.BufferPoolsModule Percolator.BufferPools.Audit

theorem onlyListed : Percolator.BufferPools.Audit.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  rw [dispatch_rows] at ran
  obtain ⟨long, _, member, _⟩ := ran.row bounds (by decide)
  exact ⟨long, show byteArrayRead ix 0 ∈ rows.map Prod.fst from List.mem_map_of_mem (f := Prod.fst) member⟩

theorem described : EveryCallIsDescribed := by
  intro dep c c' ms sg ix calls program step entry_
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at program
  subst program
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have ran : RanCalling BufferPoolsModule.dispatch c ms sg ix progId c' calls := ran
  rw [dispatch_rows] at ran
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  have go (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit) (bad : UInt64) (byte : byteArrayRead ix 0 = op)
      (exact_ : RanCalling (CheckedDispatch.exactly n one bad) c ms sg ix progId c' calls) (small : n < 2 ^ 64) :
      ∃ d : Attempt BufferPoolsModule.dispatch op n, Ran d ⟨progId, BufferPoolsModule.dispatch, offCurve, progPda, user, pda⟩ c entry_ c' := by
    obtain ⟨count, -⟩ := RanCalling.exactly bounds exact_ small
    obtain ⟨a, chain, pid, signers, data, metas, ok, committed, made⟩ :=
      Attempt.ofStepAt step ⟨long, byte⟩ (Nat.le_of_eq count.symm)
    exact ⟨a, ok, pid, chain, committed, by rw [metas, signers, data, made]⟩
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨d, is⟩ := go (PoolKind.initOp .crossMarginBuffer) _ _ _ h done (by decide)
    exact .inl ⟨.crossMarginBuffer, d, is⟩
  · obtain ⟨d, is⟩ := go 1 _ _ _ h done (by decide)
    exact .inr (.inl ⟨d, is⟩)
  · obtain ⟨d, is⟩ := go (PoolKind.withdrawOp .crossMarginBuffer) _ _ _ h done (by decide)
    exact .inr (.inr (.inl ⟨.crossMarginBuffer, d, is⟩))
  · obtain ⟨d, is⟩ := go 3 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inl ⟨d, is⟩)))
  · obtain ⟨d, is⟩ := go 4 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))
  · obtain ⟨d, is⟩ := go 5 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))
  · obtain ⟨d, is⟩ := go 6 _ _ _ h done (by decide)
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨d, is⟩)))))
  · obtain ⟨d, is⟩ := go (PoolKind.initOp .bankruptcyBuffer) _ _ _ h done (by decide)
    exact .inl ⟨.bankruptcyBuffer, d, is⟩
  · obtain ⟨d, is⟩ := go (PoolKind.withdrawOp .bankruptcyBuffer) _ _ _ h done (by decide)
    exact .inr (.inr (.inl ⟨.bankruptcyBuffer, d, is⟩))

end Percolator.BufferPools.Proofs.Program

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.Program."
