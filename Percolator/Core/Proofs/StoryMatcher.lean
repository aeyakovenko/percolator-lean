import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.StoryWorld
import Percolator.Core.Proofs.TradeOp23Example
import Percolator.Core.Proofs.TradeWithMatcherPage

/-!
# Sentence 6 of `Never` when a matcher trades

The call of the Op 23 example: the maker's portfolio turns its side in one market and gets a new position in another.
The maker signs nothing. The portfolio names a matcher account, and the matcher was called.

The chain before is written down, not reached by a history as in `StoryNever`. What the sentence needs of it holds:
it is `Sane`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryMatcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.OfferCall Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Never Percolator.Core.Audit.TradeOp23.Example
open Percolator.Core.Proofs.TradeExamples (key mem_of_lookup)
open Percolator.Core.Proofs.KernelRecords

def legs (d : ByteArray) : List Rec.Leg := ((List.range 8).map (positionIn d)).filter (·.active ≠ 0)

/-- The new data of the maker's portfolio: still a portfolio of this DEX, with a position that it did not have. -/
def Shows (d : ByteArray) : Prop := d.size = Rec.Portfolio.accountSize.toNat ∧
  byteArrayReadU32 d 0 = Rec.Portfolio.marker ∧ (Rec.Portfolio.readBytes d).dex = key 10 ∧
  ∃ l' ∈ legs d, l'.side ≠ SIDE_FLAT ∧ ¬ ∃ l ∈ legs (chain.acctOrEmpty (key 51)).data, l.market = l'.market ∧
    l.marketId = l'.marketId ∧ l.side = l'.side ∧ l'.rawBasis.toNat ≤ l.rawBasis.toNat

instance (d : ByteArray) : Decidable (Shows d) := by
  unfold Shows
  infer_instance

theorem shows_ : written.any (fun o => (o.lookup (key 51)).any fun d => decide (Shows d)) = true := by
  kernel_facts [Shows, legs]

/-- An account that the program wrote after the call: the matcher had left it as it was. -/
theorem written_account {c c₂ c' : Chain} {pid k : Pubkey} {o : List (Pubkey × ByteArray)} {d : ByteArray}
    (replied : OfferCall.Replied c c₂ c' pid o) (found : o.lookup k = some d)
    (same : c₂.acctOrEmpty k = c.acctOrEmpty k) (rich : (c.acctOrEmpty k).lamports ≠ 0) :
    c'.acctOrEmpty k = { c.acctOrEmpty k with data := d } := by
  obtain ⟨a, was, -⟩ := there (c := c₂) (same ▸ rich)
  have now : c'.accts k = some { a with data := d } := replied.written (k, d) (mem_of_lookup found) a was
  rw [← same]
  unfold Chain.acctOrEmpty
  rw [was, now]

theorem written_is {o : List (Pubkey × ByteArray)} {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : OfferCall.before Impl.TradeWithMatcher.call (reading chain) chain.slot = .ok b) (number : b.read.seq = 6)
    (last : OfferCall.after Impl.TradeWithMatcher.call (reading chain) (reading answered) b () = .ok o) :
    written = some o := by
  rw [beforeFast.2] at before
  rw [afterFast.2] at last
  unfold written
  rw [before]
  dsimp only
  rw [last, ite_eq_left number]
  rfl

/-- The maker's portfolio after the call. -/
theorem maker_after : ∃ d, Shows d ∧
    trade.committed.acctOrEmpty (key 51) = { chain.acctOrEmpty (key 51) with data := d } := by
  obtain ⟨o, b, before, number, last, -⟩ := checked
  have shows := shows_
  rw [written_is before number last, Option.any_some] at shows
  cases found : o.lookup (key 51) with
  | none =>
    rw [found] at shows
    cases shows
  | some d =>
    rw [found, Option.any_some] at shows
    obtain ⟨b', c₂, out, bytes, before', called, last', replied⟩ := ran_is
    obtain rfl : b = b' := Except.ok.inj (before.symm.trans before')
    obtain rfl : o = out := Except.ok.inj (last.symm.trans ((goes_on called number).2.2.symm.trans last'))
    exact ⟨d, of_decide_eq_true shows, written_account replied found (others_stay called (key 51) (by decide))
      (facts (key 51) (by decide)).2⟩

theorem maker_owner : (chain.acctOrEmpty (key 51)).owner = key 1 := by decide +kernel

theorem maker_consents (t : TradeOp23.Call) (happened : t.Happened) {p : Pubkey} (is : t.maker.key = p) :
    Consented t.c p (.ours t.metas t.sg t.ix t.calls) := by
  subst is
  exact (TradeWithMatcherPage.whatItDoes t happened).2.2.1.consent.2

theorem dex_is : DexOf chain (key 1) (key 10) := by
  unfold DexOf
  decide +kernel

theorem no_signature : (portfolioNow chain (key 51)).owner ∉ signers := by decide +kernel

theorem holds_more {c c' : Chain} {d : ByteArray} {p : Pubkey}
    (after : c'.acctOrEmpty p = { c.acctOrEmpty p with data := d })
    (new : ∃ l' ∈ legs d, l'.side ≠ SIDE_FLAT ∧ ¬ ∃ l ∈ legs (c.acctOrEmpty p).data, l.market = l'.market ∧
      l.marketId = l'.marketId ∧ l.side = l'.side ∧ l'.rawBasis.toNat ≤ l.rawBasis.toNat) : Grew c c' p := by
  unfold Grew positions
  rw [after]
  exact new

theorem still_portfolio {c c' : Chain} {d : ByteArray} {pid dex p : Pubkey}
    (after : c'.acctOrEmpty p = { c.acctOrEmpty p with data := d }) (owner : (c.acctOrEmpty p).owner = pid)
    (size : d.size = Rec.Portfolio.accountSize.toNat) (marker : byteArrayReadU32 d 0 = Rec.Portfolio.marker)
    (dexIs : (Rec.Portfolio.readBytes d).dex = dex) : PortfolioOf c' pid dex p := by
  unfold PortfolioOf portfolioAt
  rw [after]
  exact ⟨owner, size, marker, dexIs⟩

/-- **6**, by a matcher: a step of the program after which the maker holds more, and the maker did not sign. -/
theorem shown6 : ∃ dep : Deployment, dep.progId = key 1 ∧
    EntryStep dep trade.c (.ours trade.metas trade.sg trade.ix trade.calls) trade.committed ∧
    Sane trade.c (key 1) (key 10) ∧ DexOf trade.c (key 1) (key 10) ∧
    PortfolioOf trade.committed (key 1) (key 10) (key 51) ∧ Grew trade.c trade.committed (key 51) ∧
    (portfolioNow trade.c (key 51)).owner ∉ trade.sg ∧
    Consented trade.c (key 51) (.ours trade.metas trade.sg trade.ix trade.calls) :=
  let ⟨_, ⟨size, marker, dexIs, new⟩, after⟩ := maker_after
  ⟨_, rfl, Story.step_alone trade ok, sane, dex_is, still_portfolio after maker_owner size marker dexIs,
    holds_more after new, no_signature, maker_consents trade happened rfl⟩

end Percolator.Core.Proofs.StoryMatcher

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryMatcher."
