import Percolator.Core.Proofs.TradeChain
import Percolator.Core.Proofs.TradeKeys
import Percolator.Core.Proofs.TradeShows
import Percolator.Core.Proofs.TradeSignedDone

/-! # Every accepted Op 11 is a trade -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeOp11
open Percolator.Core.Impl.Trade (call)

theorem plain : TradeKeys.Plain call 1 2 where
  taker := rfl
  maker := rfl
  market _ := ⟨_, rfl⟩
  position _ := ⟨⟨_, rfl⟩, _, rfl⟩
  top _ is _ := .inl (by
    cases is
    exact ⟨_, rfl⟩)
  head v := ⟨⟨⟨v.capT, v.lockT, v.mmT, v.imT, ⟨0, 0, 0, 0, false⟩⟩, rfl⟩,
    ⟨v.capM, v.lockM, v.mmM, v.imM, ⟨0, 0, 0, 0, false⟩⟩, rfl⟩

private theorem five (d : Attempt Percolator.Core.program IxOp.trade 0) (ok : d.ok) : 5 ≤ d.metas.length := by
  obtain ⟨st, post, ran⟩ := d.ran_routed Percolator.Core.routes_trade ok
  exact (Percolator.Core.Impl.Trade.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler d.fits
    (by decide) ⟨st, post, rfl, ran⟩).1

/-- Op 11 calls no program. -/
theorem silent (d : Attempt Percolator.Core.program IxOp.trade 0) (ok : d.ok) : d.calls = [] := by
  obtain ⟨_, _, _, _, noCalls, -⟩ := TradeSignedDone.ran { d with enough := five d ok } ok
  exact noCalls

theorem trades (d : Attempt Percolator.Core.program IxOp.trade 0) (ok : d.ok) : TradeAttempts.Trades d := by
  have count := five d ok
  let r : Call := { d with enough := count }
  obtain ⟨_, b, out, did, noCalls, after, replied⟩ := TradeSignedDone.ran r ok
  obtain ⟨a0, read0⟩ := TradeSignedDone.before_read did
  have read := TradeSignedRead.read_ok read0
  obtain ⟨_, -, admits, -⟩ := (OfferCall.Join.before_iff call _ _ _).mp did
  have isT := TradeSignedDone.portfolio_ok r count read 1 (.inl rfl)
  have isM := TradeSignedDone.portfolio_ok r count read 2 (.inr rfl)
  refine ⟨r.dex.key, TradeKeys.others (quiet := []) replied (fun p mem => ?_) (fun _ _ => rfl) (fun _ no => nomatch no)
    (OtherDexes.after_or_gone d ok) (fun k same => by
      rw [d.after_eq ok]
      exact TradeKeys.stays same), fun sane => ?_⟩
  · rcases TradeKeys.written plain isT.2.1 isM.2.1 after p mem with ⟨is, names⟩ | ⟨is, names⟩ | ⟨q, hq, -, is, names⟩
    · rw [is]
      exact ⟨.inr isT, names⟩
    · rw [is]
      exact ⟨.inr isM, names⟩
    · have he := List.fst_mem_of_mem_zipIdx hq
      have acct := (TradeChain.from_inputs d.pid d.fits count).rest _ he
      rw [← is, ← acct]
      exact ⟨.inl (TradeSignedDone.passed_ok r count he (admits _ he)).market, names⟩
  · obtain ⟨done, signed, -, -, only⟩ := TradeSignedDone.done r ok sane
    refine ⟨r.deal, [], rfl, ⟨rfl, rfl, rfl, done, ?_, only, fun _ no => nomatch no⟩⟩
    unfold TradeAttempts.entryOf
    exact signed

/-- **Op 11 in the first three tables.** -/
theorem firstRows : TradeAttempts.FirstRows IxOp.trade :=
  .trades Percolator.Core.itself trades

end Percolator.Core.Proofs.TradeSignedAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSignedAttempts.firstRows"
