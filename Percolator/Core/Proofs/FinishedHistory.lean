import Percolator.Core.Proofs.FinishedStep
import Percolator.Core.Proofs.MarketHistory

/-!
# A finished market stays finished along a history (never page, 2f)

Given `FinishedOpStep` and `MarketOpStep` for every row. The account of a finished market can be closed and used for a
new market; that one has a higher number, so the sentence is about the market with the same number.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Finished

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never

/-- What one step of any kind does with the finished markets. -/
theorem quiet_entry (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, FinishedOpStep op) {dep : Deployment}
    {a b : Chain} {e : TxEntry} (start : Reached Percolator.Core.program dep a) (one : EntryStep dep a e b)
    (k : Pubkey) : Quiet a b dep.progId k := by
  have ours : dep.progId ≠ Pubkey.zero := start.2.1
  cases e with
  | other p => exact fun dex is => Quiet.same (other_data ours one k is.1).2.1 dex is
  | ours metas sg data calls =>
    have entry : dep.entrypoint = Percolator.Core.program := start.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact each _ listed dep a b metas sg data calls start (reached_numbered opsStep start)
      (reached_sane opsStep start).2 rfl one k

/-- **Sentence 2f of the never page.** -/
theorem aFinishedMarketStaysFinished (markets : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op)
    (finished : ∀ op ∈ Percolator.Core.rows.map Prod.fst, FinishedOpStep op) : AFinishedMarketStaysFinished := by
  intro dep dex k c c' es reached was done path is same
  have numbered := reached_numbered opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k was
  let id := (marketAt c k).marketId
  let Inv (x : Chain) : Prop := LiveDex x dep.progId dex ∧ id < (dexAt x dex).nextMarketId ∧
    (MarketOf x dep.progId dex k → id < (marketAt x k).marketId ∨
      ((marketAt x k).marketId = id ∧ Finished (marketAt x k)))
  have walk : ∀ {a b : Chain} {es : List TxEntry}, HistoryPath (EntryStep dep) a es b →
      Reached Percolator.Core.program dep a → Inv a → Inv b := by
    intro a b es path
    induction path with
    | nil => exact fun _ inv => inv
    | @entry a b _ e rest one _ ih =>
      intro reached ⟨live, below, market⟩
      have numbered := reached_numbered opsStep reached
      have step : Step dep.progId a b := by
        cases e with
        | ours metas sg data calls =>
          exact (opsStep dep a b metas sg data calls reached numbered (reached_sane opsStep reached).2 one).1
        | other p => exact other_step reached.2.1 one
      have last := marketsLast_entry markets reached (reached_statuses markets reached) one
      have quiet := quiet_entry finished reached one k
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex k is with ⟨old, rules⟩ | ⟨-, above, -⟩
      rotate_left 1
      · exact .inl (UInt64.lt_of_lt_of_le below above)
      rw [counters_number rules]
      refine (market old).imp_right fun ⟨number, done⟩ => ⟨number, ?_⟩
      obtain ⟨gains, rewards⟩ := quiet dex old done dex is
      refine ⟨?_, gains, rewards⟩
      rcases last.stays dex k old with ⟨-, -, up, most⟩ | ⟨-, gone⟩
      · exact UInt8.le_antisymm most (done.1 ▸ up)
      · exact absurd (is.2.1.symm.trans gone) (by decide)
    | @reap a _ _ _ ih =>
      intro reached ⟨live, below, market⟩
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := (step_reap reached.2.1).dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      obtain ⟨view, old⟩ := reap_view is
      rw [view]
      exact market old
    | @time a b _ _ later accts _ ih =>
      intro reached ⟨live, below, market⟩
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.time later accts (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := (step_time (pid := dep.progId) accts).dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      obtain ⟨view, old⟩ := view_of_accounts (a := a) (b := b) (fun k => by
        unfold Chain.acctOrEmpty
        rw [accts]) dep.progId dex k
      rw [view]
      exact market (old.mp is)
  have end_ := walk path reached ⟨live, below, fun _ => .inr ⟨rfl, done⟩⟩
  rcases end_.2.2 is with later | ⟨-, done⟩
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)
  · exact done

end Percolator.Core.Proofs.Finished
