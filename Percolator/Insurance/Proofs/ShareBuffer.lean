import Percolator.Insurance.Proofs.History
import Percolator.Insurance.Proofs.PoolCalls
import Percolator.Insurance.Proofs.ShareCore

/-!
# Sentences 4 and 5 of the share value page: a share of a buffer pool

They follow from what Core does (`ShareCore`) and from what this program does to a pool (`PoolFacts`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ShareBuffer

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule.Rec
open Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Core.Audit
open Percolator.Insurance.Proofs.PoolCalls
open Percolator.Core.Proofs.Never Percolator.Insurance.Audit.ShareValue Percolator.Insurance.Proofs.ShareCore

variable {ins core : Deployment} {k : Pubkey} {a b c c' : Chain}

/-- What is still needed: the arrival of the money that a deposit and a withdrawal move. -/
structure PoolFacts : Prop where
  /-- A deposit and a withdrawal move the money that belongs to the shares, if Core is the real one. -/
  deposits : ∀ {ins core : Deployment} {runs} (e : Deposit), e.ok → Pooled ins core e.c e.pool.key →
    Deployed core.progId core.entrypoint e.cpi e.linked → CoreRuns core e.c runs e.committed →
    NoLess core e.c e.committed e.pool.key
  withdrawals : ∀ {ins core : Deployment} {runs} {kind : PoolKind} (e : Withdraw kind), e.ok →
    Pooled ins core e.c e.pool.key → Deployed core.progId core.entrypoint e.cpi e.linked →
    CoreRuns core e.c runs e.committed → NoLess core e.c e.committed e.pool.key

/-- No pool is at the address of the System program: `InitPool` takes both, as different accounts. -/
theorem real (was : Pooled ins core c k) : k ≠ Pubkey.zero := History.pool_real was.1 was.2.2.2.1

/-- A pool stays a pool, with its rules, and never loses its last share. -/
theorem stays {es : List TxEntry} (was : Pooled ins core c k) (path : HistoryPath (EntryStep ins) c es c') :
    IsRecord (c'.acctOrEmpty k) ins.progId Pool.size Pool.marker ∧
    poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares } ∧ 0 < shares c' k := by
  obtain ⟨is, rules, many⟩ := History.poolRulesStay ins c c' es k was.1 path was.2.2.2.1
  have some_ : (poolAt c k).totalShares ≠ 0 := fun zero =>
    absurd was.2.2.2.2.2.2 (by unfold shares; rw [zero]; decide)
  exact ⟨is, rules, Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp (many some_))⟩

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

theorem forCore {e : TxEntry} {runs : List CoreRun} (step : Step ins core c e runs c') : CoreRuns core c runs c' := by
  cases step with
  | insurance _ path => exact path
  | core run => exact .core run (.nil _)
  | third _ run => exact .other run (.nil _)

theorem pooled_then {es : List TxEntry} (was : Pooled ins core c k)
    (path : HistoryPath (EntryStep ins) c es c') (reached : Reached Percolator.Core.program core c') :
    Pooled ins core c' k ∧ poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares } := by
  obtain ⟨record, rules, some_⟩ := stays was path
  obtain ⟨⟨entry, ne, c₀, history, fresh, before⟩, -, apart, -, names, only, -⟩ := was
  refine ⟨⟨⟨entry, ne, c₀, _, fresh, path_append before path⟩, reached, apart, record, ?_, only, some_⟩, rules⟩
  rw [rules]
  exact names

/-- The pool signs no instruction from outside: only this program signs for it. -/
theorem outside_unsigned {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (only : Percolator.Core.Audit.Headline.OnlyItSigns ins k)
    (run : EntryStep ins c (.ours metas sg data calls) c') : k ∉ sg := fun by_ => by
  obtain ⟨off, -, outside⟩ := only
  rcases run.signed k by_ with ⟨-, on⟩ | ⟨signs, -⟩
  · exact on off
  · exact outside signs

theorem shares_of_data (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : shares c' k = shares c k := by
  unfold shares poolAt
  rw [same]

/-- Without a call of the pool's Core no share is added. -/
theorem noMore {es : List TxEntry} (was : Pooled ins core c k)
    (path : HistoryPath (EntryStep ins) c es c')
    (none : ∀ metas sg data calls, .ours metas sg data calls ∈ es → ∀ call ∈ calls, ¬ call.programIs core.progId) :
    shares c' k ≤ shares c k := by
  -- `Pooled` speaks of Core's history too, which this path does not follow
  have one : ∀ {a b : Chain} {e : TxEntry}, Reached InsuranceModule.dispatch ins a →
      IsRecord (a.acctOrEmpty k) ins.progId Pool.size Pool.marker → (poolAt a k).percolatorProg = core.progId →
      (∀ metas sg data calls, .ours metas sg data calls = e → ∀ call ∈ calls, ¬ call.programIs core.progId) →
      EntryStep ins a e b → shares b k ≤ shares a k := by
    intro a b e reached record names silent run
    cases e with
    | other p =>
      exact Nat.le_of_eq (shares_of_data (other_data reached.2.1 run k record.2.1).2.1)
    | ours metas sg data calls =>
      have unsigned := outside_unsigned was.2.2.2.2.2.1 run
      obtain ⟨op, d, ok, -, rfl, pid, rfl, rfl, rfl⟩ := attempt_of reached.1 (entryStepWhere_true.mpr run)
      rcases on_pool d ok (pid ▸ record) unsigned with ⟨x, done, same, rfl⟩ | ⟨x, done, same, rfl⟩ | ⟨fewer, -⟩ | same
      · obtain ⟨-, made, calls, asked⟩ := DepositPromises.asks x done
        have core_ : x.core.key = core.progId := by
          rw [← names, ← same.chain]
          exact (DepositPromises.did x done).1.1.2.2.2.2.2.2.1.2.2.2.2.1.symm
        exact absurd (core_ ▸ asked.1) (silent _ _ _ _ rfl made (by rw [← same.calls, calls]; exact .head _))
      · obtain ⟨-, fewer, -, now⟩ := WithdrawPromises.poolHasFewer x done
        rw [← same.chain, ← same.committed]
        have stays : x.committed.acctOrEmpty x.pool.key = x.after.acctOrEmpty x.pool.key :=
          (x.after_survivor done now.1).symm
        unfold shares poolAt
        rw [stays]
        exact Nat.le_of_add_right_le (Nat.le_of_eq fewer)
      · exact fewer
      · refine Nat.le_of_eq (shares_of_data (same k ?_).2)
        rw [record.2.2.1]
        decide
  have all : ∀ {a b : Chain} {fs : List TxEntry}, HistoryPath (EntryStep ins) a fs b →
      (∃ before, HistoryPath (EntryStep ins) c before a) →
      (∀ metas sg data calls, .ours metas sg data calls ∈ fs → ∀ call ∈ calls, ¬ call.programIs core.progId) →
      shares b k ≤ shares a k := by
    intro a b fs path
    have here : ∀ {a : Chain}, (∃ before, HistoryPath (EntryStep ins) c before a) →
        Reached InsuranceModule.dispatch ins a ∧ IsRecord (a.acctOrEmpty k) ins.progId Pool.size Pool.marker ∧
        (poolAt a k).percolatorProg = core.progId := by
      rintro a ⟨before, first⟩
      obtain ⟨record, rules, -⟩ := stays was first
      obtain ⟨⟨entry, ne, c₀, history, fresh, start⟩, -, -, -, names, -⟩ := was
      refine ⟨⟨entry, ne, c₀, _, fresh, path_append start first⟩, record, ?_⟩
      rw [rules]
      exact names
    induction path with
    | nil => exact fun _ _ => Nat.le_refl _
    | entry run _ ih =>
      intro from_ silent
      obtain ⟨reached, record, names⟩ := here from_
      refine Nat.le_trans (ih ?_ fun _ _ _ _ m => silent _ _ _ _ (.tail _ m))
        (one reached record names (fun _ _ _ _ eq => silent _ _ _ _ (by rw [eq]; exact .head _)) run)
      obtain ⟨before, first⟩ := from_
      exact ⟨_, path_append first (.entry run (.nil _))⟩
    | reap _ ih =>
      intro from_ silent
      obtain ⟨reached, record, -⟩ := here from_
      have next := path_append from_.choose_spec (.reap (.nil _))
      refine Nat.le_trans (ih ⟨_, next⟩ silent) (Nat.le_of_eq (shares_of_data ?_))
      exact ((quiet_reap reached.2.1).stays k record.2.1 record.1).2.1
    | time slot accts _ ih =>
      intro from_ silent
      have next := path_append from_.choose_spec (.time slot accts (.nil _))
      refine Nat.le_trans (ih ⟨_, next⟩ silent) (Nat.le_of_eq (shares_of_data ?_))
      unfold Chain.acctOrEmpty
      rw [accts]
  exact all path ⟨_, .nil _⟩ none

/-- If only empty accounts and lamports change, the money behind the pool stays. -/
theorem noLess_data (was : Pooled ins core c k) (same : DataStays c c') : NoLess core c c' k := by
  have pool := (same k (by rw [was.2.2.2.1.2.2.1]; decide)).2
  have rules : poolAt c' k = poolAt c k := congrArg Pool.readBytes pool
  have equal := shares_of_data pool
  refine noLess_of (equal ▸ was.2.2.2.2.2.2) (Nat.le_of_eq equal) ?_
  unfold behind
  rw [rules]
  by_cases is : PairedWith core (poolAt c k) k c
  · obtain ⟨owner, data⟩ := same (poolAt c k).market (by rw [is.1.2.1]; decide)
    have market : marketAt c' (poolAt c k).market = marketAt c (poolAt c k).market := congrArg Rec.Market.readBytes data
    have still : PairedWith core (poolAt c k) k c' := by
      unfold PairedWith MarketOf at is ⊢
      rw [market, owner, data]
      exact is
    rw [backing_paired is, backing_paired still, market]
    exact Nat.le_refl _
  · rw [backing_unpaired is]
    exact Nat.zero_le _

/-- One instruction of this program: the value of a share does not fall, or no share is added and the pool signs no
    call. -/
theorem moves (facts : PoolFacts) {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} {runs : List CoreRun} (was : Pooled ins core c k)
    (run : EntryStepWhere ins (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c')
    (forCore : CoreRuns core c runs c') : NoLess core c c' k ∨
    (shares c' k ≤ shares c k ∧ ∀ call ∈ calls, ∀ writable, ¬ call.hasAccount k writable true) := by
  have unsigned := outside_unsigned was.2.2.2.2.2.1 run.step
  obtain ⟨op, d, ok, real, rfl, pid, rfl, rfl, rfl⟩ := attempt_of was.1.1 run
  rcases on_pool d ok (pid ▸ was.2.2.2.1) unsigned with
    ⟨x, done, same, rfl⟩ | ⟨x, done, same, rfl⟩ | ⟨fewer, silent⟩ | same
  · rw [← same.chain] at was forCore ⊢
    rw [← same.committed] at forCore ⊢
    exact .inl (facts.deposits x done was (by rw [same.cpi, same.linked]; exact real) forCore)
  · rw [← same.chain] at was forCore ⊢
    rw [← same.committed] at forCore ⊢
    exact .inl (facts.withdrawals x done was (by rw [same.cpi, same.linked]; exact real) forCore)
  · exact .inr ⟨fewer, silent⟩
  · exact .inl (noLess_data was same)

/-- In every step the value of a share does not fall, or no share is added and no instruction of Core in it is signed
    by the pool. For both kinds of pool. -/
theorem either (facts : PoolFacts) {e : TxEntry} {runs : List CoreRun} (was : Pooled ins core c k)
    (step : Step ins core c e runs c') :
    NoLess core c c' k ∨ (shares c' k ≤ shares c k ∧ ∀ r ∈ runs, k ∉ r.signers) := by
  have only : ins.isProgPda k := was.2.2.2.2.2.1.2.1
  cases step with
  | insurance run path signed =>
    refine (moves facts was run path).imp id fun ⟨fewer, silent⟩ => ⟨fewer, fun r m by_ => ?_⟩
    obtain ⟨call, made, w, has⟩ := signed r m k by_ only
    exact silent call made w has
  | core run unsigned path once =>
    refine .inr ⟨noMore was path once, fun r m by_ => ?_⟩
    rw [List.mem_singleton.mp m] at by_
    exact unsigned k by_ only
  | third run =>
    refine .inr ⟨noMore was (.entry run (.nil _)) fun _ _ _ _ m => ?_, fun r m => nomatch m⟩
    cases List.mem_singleton.mp m

theorem bufferFallsOnlyByLosses (facts : PoolFacts) : BufferFallsOnlyByLosses := by
  intro ins core k c c' e runs was kind step
  refine (either facts was step).imp id fun ⟨fewer, unsigned⟩ => ⟨fewer, ?_⟩
  obtain ⟨es, path⟩ := forUs step
  rw [behind_after (stays was path).2.1]
  exact buffer_runs was.2.1 (forCore step) kind (real was) unsigned

/-- Time and the removal of empty accounts. -/
theorem noLess_quiet (was : Pooled ins core c k) (path : HistoryPath (EntryStep ins) c [] c')
    (quiet : Quiet core.progId c c') : NoLess core c c' k := by
  obtain ⟨-, rules, some_⟩ := stays was path
  refine noLess_of some_ (noMore was path fun _ _ _ _ m => nomatch m) ?_
  rw [behind_after rules]
  exact backing_quiet was.2.1 quiet

theorem bufferNeverFallsOtherwise (facts : PoolFacts) : BufferNeverFallsOtherwise := by
  intro ins core k c c' es was kind path
  induction path with
  | nil => exact noLess_refl was.2.2.2.2.2.2
  | entry step _ ih =>
    obtain ⟨runs, step, keeps⟩ := step
    obtain ⟨es, ours⟩ := forUs step
    obtain ⟨now, rules⟩ := pooled_then was ours (core_reached was.2.1 (forCore step))
    refine noLess_trans ?_ (ih now (by rw [rules]; exact kind))
    rcases either facts was step with done | ⟨fewer, unsigned⟩
    · exact done
    · refine noLess_of now.2.2.2.2.2.2 fewer ?_
      rw [behind_after rules]
      exact keeps_runs was.2.1 (forCore step) fun r m => keeps r m (unsigned r m)
  | reap _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
    exact noLess_trans (noLess_quiet was (.reap (.nil _)) (quiet_reap was.2.1.2.1))
      (ih now (by rw [rules]; exact kind))
  | time slot accts _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.time slot accts (.nil _))
      (reached_then was.2.1 (.time slot accts (.nil _)))
    exact noLess_trans (noLess_quiet was (.time slot accts (.nil _)) (quiet_time accts))
      (ih now (by rw [rules]; exact kind))

end Percolator.Insurance.Proofs.ShareBuffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.ShareBuffer."
