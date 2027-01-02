import Percolator.Proofs.ChecksInsideReward
import Percolator.Reward.Audit.Program
import Percolator.Reward.Proofs.HistoryStep

/-! # The reward program has only its six operations -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Program
open LeanSVM LeanSVM.Verify

theorem onlyListed : Percolator.Reward.Audit.Program.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  obtain ⟨st, post, same, -, -, ok, -⟩ := ran
  obtain ⟨long, op⟩ := Percolator.Reward.Proofs.History.opcode_of_ok bounds same ok
  refine ⟨long, ?_⟩
  simp only [Percolator.Reward.Audit.Program.opcodes, List.mem_cons, List.not_mem_nil, or_false]
  exact op

open Percolator.Reward.Audit Percolator.Reward.Audit.Program in
theorem described : Percolator.Reward.Audit.Program.EveryCallIsDescribed := by
  intro dep c c' ms sg ix calls program step entry_
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at program
  subst program
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have ran : RanCalling Percolator.Reward.Handlers.dispatch c ms sg ix progId c' calls := ran
  rw [Percolator.reward_rows] at ran
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  have go (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit) (bad : UInt64) (byte : byteArrayRead ix 0 = op)
      (exact_ : RanCalling (CheckedDispatch.exactly n one bad) c ms sg ix progId c' calls) (small : n < 2 ^ 64) :
      ∃ d : Attempt Percolator.Reward.Handlers.dispatch op n, Ran d ⟨progId, Percolator.Reward.Handlers.dispatch, offCurve, progPda, user, pda⟩ c entry_ c' := by
    obtain ⟨count, -⟩ := RanCalling.exactly bounds exact_ small
    obtain ⟨a, chain, pid, signers, data, metas, ok, committed, made⟩ :=
      Attempt.ofStepAt step ⟨long, byte⟩ (Nat.le_of_eq count.symm)
    exact ⟨a, ok, pid, chain, committed, by rw [metas, signers, data, made]⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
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
    exact .inr (.inr (.inr (.inr (.inr ⟨d, is⟩))))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Program."

end Percolator.Reward.Proofs.Program
