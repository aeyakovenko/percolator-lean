import Percolator.Oracles.Audit.AdapterRecord

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecord

open Percolator.Oracle Percolator.Oracles.Audit.AdapterRecord

theorem older : OlderChangesNothing := by
  intro s r slot ok old
  simp [record, ok, old]

theorem newest : NewestDecides := by
  intro s r slot ok new
  have : ¬ r.id < s.seen := UInt64.not_lt.mpr new
  cases use : r.usable <;> simp [record, ok, this, use]

theorem broken : BrokenIsNotLive := by
  intro s r slot bad
  simp [record, bad]

theorem movesWhen : MovesWhen := by
  intro s r
  simp [moves, and_assoc]

theorem movesOnce : MovesOnce := by
  intro s r slot m
  simp only [moves, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at m
  obtain ⟨⟨⟨ok, new⟩, use⟩, fresh⟩ := m
  have : ¬ r.id < s.seen := UInt64.not_lt.mpr new
  exact ⟨by simp [record, ok, this, use], fresh⟩

theorem neverBack : NeverBack := by
  intro s r slot sound
  unfold record
  split
  · exact UInt64.le_refl _
  · split
    · exact UInt64.le_refl _
    · rename_i new
      split
      · exact UInt64.le_trans sound.1 (UInt64.not_lt.mp new)
      · exact UInt64.le_refl _

theorem staysSound : StaysSound := by
  refine ⟨⟨by decide, fun h => by cases h⟩, fun s r slot priced sound => ?_⟩
  unfold record
  split
  · exact ⟨sound.1, fun h => by cases h⟩
  · split
    · exact sound
    · rename_i new
      split
      · rename_i use
        exact ⟨UInt64.le_refl _, fun _ => ⟨rfl, priced use⟩⟩
      · exact ⟨UInt64.le_trans sound.1 (UInt64.not_lt.mp new), fun h => by cases h⟩

theorem looked : Looked := by
  intro s r slot
  unfold record
  repeat' split
  all_goals rfl

theorem recordPromises : RecordPromises :=
  { staysSound, older, newest, broken, movesWhen, movesOnce, neverBack, looked }

end Percolator.Oracles.Proofs.AdapterRecord
