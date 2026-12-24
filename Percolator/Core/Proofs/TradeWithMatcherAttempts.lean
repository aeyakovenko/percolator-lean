import Percolator.Core.Proofs.TradeKeys
import Percolator.Core.Proofs.TradeShows
import Percolator.Core.Proofs.TradeWithMatcherDone

/-! # Every accepted Op 23 is a trade -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeOp23
open Percolator.Core.Impl.TradeWithMatcher (call)
open Percolator.Core.Proofs.TradeWithMatcherRun (seen)

theorem trades (d : Attempt Percolator.Core.Impl.TradeWithMatcher.entry IxOp.tradeWithMatcher 0) (ok : d.ok) :
    TradeAttempts.Trades d := by
  have count : 7 ≤ d.metas.length := by
    obtain ⟨st, post, ran⟩ := d.ran ok
    exact (Percolator.Core.Impl.TradeWithMatcher.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler
      d.fits (by decide) ⟨st, post, rfl, ran⟩).1
  let r : Call := { d with enough := count }
  obtain ⟨_, b, c₂, out, did, foreign, -, call_, -, -, -, after, replied⟩ := TradeWithMatcherRun.ran r ok
  have from_ : TradeChain.FromChain d.c (seen r count) := TradeChain.from_inputs d.pid d.fits count
  obtain ⟨_, pre, admits, -⟩ := (OfferCall.Join.before_iff call _ _ _).mp did
  have read := TradeWithMatcherRead.read_ok (OfferCall.Join.preEval_ok call pre).2
  have quiet := TradeWithMatcherDone.quiet (t := r) (count := count) call_
  have wrote := TradeKeys.written call after
  have records : ∀ p ∈ out, MarketOf d.c d.pid r.dex.key p.1 ∨ PortfolioOf d.c d.pid r.dex.key p.1 := by
    intro p mem
    rcases wrote p mem with is | is | ⟨q, hq, -, is⟩
    · rw [is]
      exact .inr (TradeWithMatcherRun.portfolio_ok from_ rfl read 1 (.inl rfl))
    · rw [is]
      exact .inr (TradeWithMatcherRun.portfolio_ok from_ rfl read 3 (.inr rfl))
    · rw [← is]
      have he := List.fst_mem_of_mem_zipIdx hq
      exact .inl (TradeChain.market_ok TradeWithMatcherRun.markets from_ he (admits _ he)).2.2
  -- what neither the program nor the matcher may write
  have still : ∀ k, k ∉ out.map Prod.fst → k ∉ [r.ctx.key] → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
    intro k out_ no
    have same := quiet k no
    exact (replied.others k out_ (by rw [same]; exact Nat.le_add_right _ _)).trans same
  refine ⟨r.dex.key, fun y k other is => ?_, fun sane => ?_⟩
  · have out_ : k ∉ out.map Prod.fst := fun mem => by
      obtain ⟨p, at_, rfl⟩ := List.mem_map.mp mem
      exact other (TradeKeys.one_dex is (records p at_))
    have no : k ∉ [r.ctx.key] := fun mem => by
      have ours : (d.c.acctOrEmpty k).owner = d.pid := is.elim (·.1) (·.1)
      rw [List.mem_singleton.mp mem] at ours
      exact foreign (read.matcher.2.2.1.symm.trans ours)
    rw [d.after_eq ok]
    exact TradeKeys.stays (still k out_ no)
  · obtain ⟨done, long, -⟩ := TradeWithMatcherDone.done r ok sane
    refine ⟨r.deal, [r.ctx.key], rfl, ⟨rfl, rfl, rfl, done, ?_, fun k no => ?_, fun k mem => ?_⟩⟩
    · unfold TradeAttempts.entryOf
      exact TradeWithMatcherRun.signed r ok sane
    · refine still k (fun mem => no ?_) fun mem => no ?_
      · obtain ⟨p, at_, rfl⟩ := List.mem_map.mp mem
        rcases wrote p at_ with is | is | ⟨q, hq, asked, is⟩
        · rw [is]
          exact List.mem_cons_self
        · rw [is]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine List.mem_append_right _ ?_
          change p.1 ∈ r.fills.map (·.market)
          rw [TradeWithMatcherRun.fills_markets r, TradeWithMatcherRun.orders_are r count, List.map_map, ← is]
          exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, asked⟩, rfl⟩
      · rw [List.mem_singleton.mp mem]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rw [List.mem_singleton.mp mem]
      have some : 0 < MatcherAnswerAt.size := by decide
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le some long)

/-- **Op 23 in the first three tables.** -/
theorem firstRows : TradeAttempts.FirstRows IxOp.tradeWithMatcher :=
  .trades (Percolator.Core.routes (by simp [Percolator.Core.rows] :
    (IxOp.tradeWithMatcher, Impl.TradeWithMatcher.entry) ∈ Percolator.Core.rows)) trades

end Percolator.Core.Proofs.TradeWithMatcherAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAttempts.firstRows"
