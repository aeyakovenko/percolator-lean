import Percolator.Core.Proofs.TradeKeys
import Percolator.Core.Proofs.TradeShows
import Percolator.Core.Proofs.TradeSignedDone

/-! # Every accepted Op 11 is a trade -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeOp11
open Percolator.Core.Impl.Trade (call)

theorem trades (d : Attempt Percolator.Core.Impl.Trade.entry IxOp.trade 0) (ok : d.ok) : TradeAttempts.Trades d := by
  have count : 5 ≤ d.metas.length := by
    obtain ⟨st, post, ran⟩ := d.ran ok
    exact (Percolator.Core.Impl.Trade.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler d.fits
      (by decide) ⟨st, post, rfl, ran⟩).1
  let r : Call := { d with enough := count }
  obtain ⟨_, b, out, did, noCalls, after, replied⟩ := TradeSignedDone.ran r ok
  obtain ⟨a0, read0⟩ := TradeSignedDone.before_read did
  have read := TradeSignedRead.read_ok read0
  obtain ⟨_, -, admits, -⟩ := (OfferCall.Join.before_iff call _ _ _).mp did
  have records : ∀ p ∈ out, MarketOf d.c d.pid r.dex.key p.1 ∨ PortfolioOf d.c d.pid r.dex.key p.1 := by
    intro p mem
    rcases TradeKeys.written call after p mem with is | is | ⟨q, hq, -, is⟩
    · rw [is]
      exact .inr (TradeSignedDone.portfolio_ok r count read 1 (.inl rfl))
    · rw [is]
      exact .inr (TradeSignedDone.portfolio_ok r count read 2 (.inr rfl))
    · rw [← is]
      exact .inl (TradeSignedDone.passed_ok r count (List.fst_mem_of_mem_zipIdx hq)
        (admits _ (List.fst_mem_of_mem_zipIdx hq))).market
  refine ⟨r.dex.key, fun y k other is => ?_, fun sane => ?_⟩
  · have out_ : k ∉ out.map Prod.fst := fun mem => by
      obtain ⟨p, at_, rfl⟩ := List.mem_map.mp mem
      exact other (TradeKeys.one_dex is (records p at_))
    rw [d.after_eq ok]
    exact TradeKeys.stays (replied.others k out_ (Nat.le_add_right _ _))
  · obtain ⟨done, signed, -, -, only⟩ := TradeSignedDone.done r ok sane
    refine ⟨r.deal, [], rfl, ⟨rfl, rfl, rfl, done, ?_, only, fun _ no => nomatch no⟩⟩
    unfold TradeAttempts.entryOf
    exact signed

/-- **Op 11 in the first three tables.** -/
theorem firstRows : TradeAttempts.FirstRows IxOp.trade :=
  .trades (Percolator.Core.routes (by simp [Percolator.Core.rows] :
    (IxOp.trade, Impl.Trade.entry) ∈ Percolator.Core.rows)) trades

end Percolator.Core.Proofs.TradeSignedAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedAttempts.firstRows"
