import Percolator.Insurance.Proofs.ShareCore

/-!
# Sentences 4 and 5 of the share value page: a share of a buffer pool

They follow from what Core does (`ShareCore`) and from what this program does to a pool (`PoolFacts`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ShareBuffer

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule.Rec
open Percolator.Core.Proofs.Never Percolator.Insurance.Audit.ShareValue Percolator.Insurance.Proofs.ShareCore

variable {ins core : Deployment} {k : Pubkey} {a b c c' : Chain}

/-- What the history of this program alone says about a pool that has shares. -/
structure PoolFacts : Prop where
  /-- No pool is at the address of the System program: `InitPool` takes both, as different accounts. -/
  real : ∀ {ins core : Deployment} {k c}, Pooled ins core c k → k ≠ Pubkey.zero
  /-- A pool stays a pool, with its rules, and never loses its last share. -/
  stays : ∀ {ins core : Deployment} {k c es c'}, Pooled ins core c k → HistoryPath (EntryStep ins) c es c' →
    IsRecord (c'.acctOrEmpty k) ins.progId Pool.size Pool.marker ∧
    poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares } ∧ 0 < shares c' k
  /-- Only a deposit adds shares, and it calls the program that the pool names as Core. -/
  noMore : ∀ {ins core : Deployment} {k c es c'}, Pooled ins core c k → HistoryPath (EntryStep ins) c es c' →
    (∀ metas sg data calls, .ours metas sg data calls ∈ es → ∀ call ∈ calls, ¬ call.programIs core.progId) →
    shares c' k ≤ shares c k
  /-- A deposit and a withdrawal move the money that belongs to the shares. Every other call adds no share, and in none
      of them the pool signs. -/
  moves : ∀ {ins core : Deployment} {k c c' metas sg data calls}, Pooled ins core c k →
    EntryStepWhere ins (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c' →
    NoLess core c c' k ∨
    (shares c' k ≤ shares c k ∧ ∀ call ∈ calls, ∀ writable, ¬ call.hasAccount k writable true)

/-- What is behind a pool does not depend on the number of its shares. -/
theorem behind_after (rules : poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares }) :
    behind core c' k = backing core (poolAt c k) k c' := by
  unfold behind
  rw [rules]
  rfl

theorem noLess_of (some_ : 0 < shares c' k) (fewer : shares c' k ≤ shares c k)
    (more : behind core c k ≤ behind core c' k) : NoLess core c c' k :=
  ⟨some_, Nat.mul_le_mul more fewer⟩

theorem noLess_refl (some_ : 0 < shares c k) : NoLess core c c k := ⟨some_, Nat.le_refl _⟩

theorem noLess_trans (first : NoLess core a b k) (second : NoLess core b c k) : NoLess core a c k := by
  obtain ⟨mid, one⟩ := first
  obtain ⟨last, two⟩ := second
  refine ⟨last, Nat.le_of_mul_le_mul_right ?_ mid⟩
  calc behind core a k * shares c k * shares b k
      = behind core a k * shares b k * shares c k := Nat.mul_right_comm ..
    _ ≤ behind core b k * shares a k * shares c k := Nat.mul_le_mul_right _ one
    _ = behind core b k * shares c k * shares a k := Nat.mul_right_comm ..
    _ ≤ behind core c k * shares b k * shares a k := Nat.mul_le_mul_right _ two
    _ = behind core c k * shares a k * shares b k := Nat.mul_right_comm ..

/-- Both programs see a step as a path of their own history. -/
theorem forUs {e : TxEntry} {runs : List CoreRun} (step : Step ins core c e runs c') :
    ∃ es, HistoryPath (EntryStep ins) c es c' := by
  cases step with
  | insurance run => exact ⟨_, .entry run.step (.nil _)⟩
  | core _ _ path => exact ⟨_, path⟩
  | third run => exact ⟨_, .entry run (.nil _)⟩

theorem core_reached {runs : List CoreRun} (reached : Reached Percolator.Core.program core c)
    (path : CoreRuns core c runs c') : Reached Percolator.Core.program core c' := by
  induction path with
  | nil => exact reached
  | core run _ ih => exact ih (reached_then reached (.entry run (.nil _)))
  | other run _ ih => exact ih (reached_then reached (.entry run (.nil _)))
  | reap _ ih => exact ih (reached_then reached (.reap (.nil _)))
  | time slot accts _ ih => exact ih (reached_then reached (.time slot accts (.nil _)))

theorem forCore {e : TxEntry} {runs : List CoreRun} (step : Step ins core c e runs c') : CoreRuns core c runs c' := by
  cases step with
  | insurance _ path => exact path
  | core run => exact .core run (.nil _)
  | third _ run => exact .other run (.nil _)

theorem pooled_then (facts : PoolFacts) {es : List TxEntry} (was : Pooled ins core c k)
    (path : HistoryPath (EntryStep ins) c es c') (reached : Reached Percolator.Core.program core c') :
    Pooled ins core c' k ∧ poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares } := by
  obtain ⟨record, rules, some_⟩ := facts.stays was path
  obtain ⟨⟨entry, ne, c₀, history, fresh, before⟩, -, apart, -, names, only, -⟩ := was
  refine ⟨⟨⟨entry, ne, c₀, _, fresh, path_append before path⟩, reached, apart, record, ?_, only, some_⟩, rules⟩
  rw [rules]
  exact names

/-- In every step the value of a share does not fall, or no share is added and no instruction of Core in it is signed
    by the pool. For both kinds of pool. -/
theorem either (facts : PoolFacts) {e : TxEntry} {runs : List CoreRun} (was : Pooled ins core c k)
    (step : Step ins core c e runs c') :
    NoLess core c c' k ∨ (shares c' k ≤ shares c k ∧ ∀ r ∈ runs, k ∉ r.signers) := by
  have only : ins.isProgPda k := was.2.2.2.2.2.1
  cases step with
  | insurance run _ signed =>
    refine (facts.moves was run).imp id fun ⟨fewer, silent⟩ => ⟨fewer, fun r m by_ => ?_⟩
    obtain ⟨call, made, w, has⟩ := signed r m k by_ only
    exact silent call made w has
  | core run unsigned path once =>
    refine .inr ⟨facts.noMore was path once, fun r m by_ => ?_⟩
    rw [List.mem_singleton.mp m] at by_
    exact unsigned k by_ only
  | third run =>
    refine .inr ⟨facts.noMore was (.entry run (.nil _)) fun _ _ _ _ m => ?_, fun r m => nomatch m⟩
    cases List.mem_singleton.mp m

theorem bufferFallsOnlyByLosses (facts : PoolFacts) : BufferFallsOnlyByLosses := by
  intro ins core k c c' e runs was kind step
  refine (either facts was step).imp id fun ⟨fewer, unsigned⟩ => ⟨fewer, ?_⟩
  obtain ⟨es, path⟩ := forUs step
  rw [behind_after (facts.stays was path).2.1]
  exact buffer_runs was.2.1 (forCore step) kind (facts.real was) unsigned

/-- Time and the removal of empty accounts. -/
theorem noLess_quiet (facts : PoolFacts) (was : Pooled ins core c k) (path : HistoryPath (EntryStep ins) c [] c')
    (quiet : Quiet core.progId c c') : NoLess core c c' k := by
  obtain ⟨-, rules, some_⟩ := facts.stays was path
  refine noLess_of some_ (facts.noMore was path fun _ _ _ _ m => nomatch m) ?_
  rw [behind_after rules]
  exact backing_quiet was.2.1 quiet

theorem bufferNeverFallsOtherwise (facts : PoolFacts) : BufferNeverFallsOtherwise := by
  intro ins core k c c' es was kind path
  induction path with
  | nil => exact noLess_refl was.2.2.2.2.2.2
  | entry step _ ih =>
    obtain ⟨runs, step, keeps⟩ := step
    obtain ⟨es, ours⟩ := forUs step
    obtain ⟨now, rules⟩ := pooled_then facts was ours (core_reached was.2.1 (forCore step))
    refine noLess_trans ?_ (ih now (by rw [rules]; exact kind))
    rcases either facts was step with done | ⟨fewer, unsigned⟩
    · exact done
    · refine noLess_of now.2.2.2.2.2.2 fewer ?_
      rw [behind_after rules]
      exact keeps_runs was.2.1 (forCore step) fun r m => keeps r m (unsigned r m)
  | reap _ ih =>
    obtain ⟨now, rules⟩ := pooled_then facts was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
    exact noLess_trans (noLess_quiet facts was (.reap (.nil _)) (quiet_reap was.2.1.2.1))
      (ih now (by rw [rules]; exact kind))
  | time slot accts _ ih =>
    obtain ⟨now, rules⟩ := pooled_then facts was (.time slot accts (.nil _))
      (reached_then was.2.1 (.time slot accts (.nil _)))
    exact noLess_trans (noLess_quiet facts was (.time slot accts (.nil _)) (quiet_time accts))
      (ih now (by rw [rules]; exact kind))

end Percolator.Insurance.Proofs.ShareBuffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.ShareBuffer."
