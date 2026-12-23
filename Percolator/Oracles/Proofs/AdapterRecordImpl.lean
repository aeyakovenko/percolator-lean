import Percolator.Oracle.Impl.AdapterRecordDsl

/-! The word-by-word record step of the handler is `record` and `average`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecordImpl

open Percolator Percolator.Oracle

theorem recordWords_eq (s : Side) (r : Reading) (slot : UInt64) :
    recordWords s r slot = record s r slot := by
  have ge : decide (s.seen ≤ r.id) = !decide (r.id < s.seen) := by
    by_cases h : r.id < s.seen
    · rw [decide_eq_true h, decide_eq_false (UInt64.not_le.mpr h)]
      rfl
    · rw [decide_eq_false h, decide_eq_true (UInt64.not_lt.mp h)]
      rfl
  unfold recordWords record pick
  rw [ge]
  cases ok : r.ok <;> cases live : s.live <;> cases use : r.usable <;>
    by_cases older : r.id < s.seen <;> simp [older]

theorem after_eq (quote : Bool) (v : RecordView) (slot : UInt64) :
    v.after quote slot =
      ⟨record v.before.side v.reading slot,
        if quote then v.before.average
        else average v.before.side v.reading v.before.average v.alpha v.maxDev slot⟩ := by
  unfold RecordView.after average pick
  dsimp only
  rw [recordWords_eq]
  cases quote
  · cases m : moves v.before.side v.reading <;> simp
  · simp

end Percolator.Oracles.Proofs.AdapterRecordImpl
