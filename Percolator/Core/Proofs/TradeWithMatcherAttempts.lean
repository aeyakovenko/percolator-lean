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

theorem plain : TradeKeys.Plain call 1 3 where
  taker := rfl
  maker := rfl
  market _ := ⟨_, rfl⟩
  position _ := ⟨⟨_, rfl⟩, _, rfl⟩
  top _ is _ := .inl (by
    cases is
    exact ⟨_, rfl⟩)
  head v := ⟨⟨⟨v.capT, v.lockT, v.mmT, v.imT, ⟨0, 0, 0, 0, false⟩⟩, rfl⟩,
    ⟨v.capM, v.lockM, v.mmM, v.imM, ⟨0, 0, 0, 0, false⟩⟩, rfl⟩

theorem trades (d : Attempt Percolator.Core.program IxOp.tradeWithMatcher 0) (ok : d.ok) :
    TradeAttempts.Trades d := by
  have count : 7 ≤ d.metas.length := by
    obtain ⟨st, post, ran⟩ := d.ran_routed Percolator.Core.routes_tradeWithMatcher ok
    exact (Percolator.Core.Impl.TradeWithMatcher.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler
      d.fits (by decide) ⟨st, post, rfl, ran⟩).1
  let r : Call := { d with enough := count }
  obtain ⟨_, b, c₂, out, did, foreign, -, call_, long_, -, answer, after, replied⟩ := TradeWithMatcherRun.ran r ok
  have from_ : TradeChain.FromChain d.c (seen r count) := TradeChain.from_inputs d.pid d.fits count
  obtain ⟨_, pre, admits, -⟩ := (OfferCall.Join.before_iff call _ _ _).mp did
  have read := TradeWithMatcherRead.read_ok (OfferCall.Join.preEval_ok call pre).2
  have quiet := TradeWithMatcherDone.quiet (t := r) (count := count) call_
  have isT := TradeWithMatcherRun.portfolio_ok from_ rfl read 1 (.inl rfl)
  have isM := TradeWithMatcherRun.portfolio_ok from_ rfl read 3 (.inr rfl)
  have wrote := TradeKeys.written plain ((from_.acct 1 ▸ isT.2.1 :)) ((from_.acct 3 ▸ isM.2.1 :)) after
  -- what neither the program nor the matcher may write
  have still : ∀ k, k ∉ out.map Prod.fst → k ∉ [r.ctx.key] → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
    intro k out_ no
    have same := quiet k no
    exact (replied.others k out_ (by rw [same]; exact Nat.le_add_right _ _)).trans same
  have recs : ∀ p ∈ out, (MarketOf d.c d.pid r.dex.key p.1 ∨ PortfolioOf d.c d.pid r.dex.key p.1) ∧
      OtherDexes.SameNames (d.c.acctOrEmpty p.1).data p.2 := by
    intro p mem
    rcases wrote p mem with ⟨is, names⟩ | ⟨is, names⟩ | ⟨q, hq, -, is, names⟩
    · rw [is]
      exact ⟨.inr isT, names⟩
    · rw [is]
      exact ⟨.inr isM, names⟩
    · have he := List.fst_mem_of_mem_zipIdx hq
      rw [← is, ← from_.rest _ he]
      exact ⟨.inl (TradeChain.market_ok TradeWithMatcherRun.markets from_ he (admits _ he)).2.2, names⟩
  refine ⟨r.dex.key, TradeKeys.others (quiet := [r.ctx.key]) replied recs quiet (fun k mem x => ?_)
    (OtherDexes.after_or_gone d ok) (fun k same => by
      rw [d.after_eq ok]
      exact TradeKeys.stays same), fun sane => ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have none_ : ∀ {c' : Chain}, (c'.acctOrEmpty r.ctx.key).owner ≠ d.pid ∨
        byteArrayReadU32 (c'.acctOrEmpty r.ctx.key).data 0 = MAGIC_MRET → ¬ OtherDexes.RecordOf c' d.pid x r.ctx.key := by
      intro c' no is
      rcases no with other | marker
      · exact other (is.elim (·.1) fun is => is.elim (·.1) (·.2.1))
      · rcases is with is | is | is
        · exact absurd (marker.symm.trans is.2.2.1) (by decide)
        · exact absurd (marker.symm.trans is.2.2.1) (by decide)
        · exact absurd (marker.symm.trans is.2.2.2) (by decide)
    have owner : (d.c.acctOrEmpty r.ctx.key).owner = (seen r count).key 4 := read.matcher.2.2.1
    refine ⟨none_ (.inl (owner ▸ foreign)), fun is => ?_⟩
    have out_ : r.ctx.key ∉ out.map Prod.fst := fun mem => by
      obtain ⟨p, at_, same⟩ := List.mem_map.mp mem
      have ours : (d.c.acctOrEmpty p.1).owner = d.pid := (recs p at_).1.elim (·.1) (·.1)
      rw [same, owner] at ours
      exact foreign ours
    rcases OtherDexes.after_or_gone d ok r.ctx.key with now | gone
    · refine none_ (.inr ?_) is
      have kept : d.committed.acctOrEmpty r.ctx.key = _ := replied.others _ out_ (long_ _ owner)
      rw [now, kept, byteArrayReadU32_eq_u64_toUInt32]
      exact congrArg UInt64.toUInt32 (TradeWithMatcherRead.answer_ok answer).2.1
    · exact is.long gone
  · obtain ⟨done, long, -⟩ := TradeWithMatcherDone.done r ok sane
    refine ⟨r.deal, [r.ctx.key], rfl, ⟨rfl, rfl, rfl, done, ?_, fun k no => ?_, fun k mem => ?_⟩⟩
    · unfold TradeAttempts.entryOf
      exact TradeWithMatcherRun.signed r ok sane
    · refine still k (fun mem => no ?_) fun mem => no ?_
      · obtain ⟨p, at_, rfl⟩ := List.mem_map.mp mem
        rcases wrote p at_ with ⟨is, -⟩ | ⟨is, -⟩ | ⟨q, hq, asked, is, -⟩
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
  .trades Percolator.Core.itself trades

end Percolator.Core.Proofs.TradeWithMatcherAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherAttempts.firstRows"
