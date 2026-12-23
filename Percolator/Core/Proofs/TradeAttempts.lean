import Percolator.Core.Proofs.ApartStep
import Percolator.Core.Proofs.CoveredTrade
import Percolator.Core.Proofs.TakeoverTable
import Percolator.Core.Proofs.TakeoverSigned

/-!
# What the handlers of Op 11, 23 and 15 show the table, and the rows that follow

`Trades` and `Takes` say of an accepted attempt what the rows need: it is a `Done`, the right ones signed, and it
changes no record of another DEX. `Done` needs a sane DEX, and some rows know that only of the DEX they speak of. That
is why the part about other DEXes stands alone: it has to come from the checks of the program.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never (GrowthAllowed GrowthOpStep SaneOpStep)

variable {run : Ptr → SolanaM Unit} {op : UInt8}

/-- The entry of the history that `d` makes. -/
def entryOf (d : Attempt run op 0) : TxEntry := .ours d.metas d.sg d.ix d.calls

/-- The records of every other DEX stay as they are. -/
def OthersStay (d : Attempt run op 0) (dex : Pubkey) : Prop := ∀ x k, x ≠ dex →
  MarketOf d.c d.pid x k ∨ PortfolioOf d.c d.pid x k → d.after.acctOrEmpty k = d.c.acctOrEmpty k

/-- `d` is the trade `t`, and `matcher` is the matcher's account in Op 23. -/
structure IsTrade (d : Attempt run op 0) (t : TradeText.Deal) (matcher : List Pubkey) : Prop where
  before : t.before = d.c
  after : t.after = d.after
  pid : t.pid = d.pid
  done : TradeDone.Done t matcher
  signed : TradeDone.Signed t (entryOf d)

/-- `d` is the takeover `h`. -/
structure IsTakeover (d : Attempt run op 0) (h : TakeoverText.Hit) : Prop where
  before : h.before = d.c
  after : h.after = d.after
  pid : h.pid = d.pid
  done : TakeoverDone.Done h
  signed : TakeoverDone.Signed h (entryOf d)

/-- **What the handlers of Op 11 and Op 23 show.** -/
def Trades (d : Attempt run op 0) : Prop := ∃ dex, OthersStay d dex ∧
  (Sane d.c d.pid dex → ∃ t matcher, t.dex = dex ∧ IsTrade d t matcher)

/-- **What the handler of Op 15 shows.** -/
def Takes (d : Attempt run op 0) : Prop := ∃ dex, OthersStay d dex ∧
  (Sane d.c d.pid dex → ∃ h : TakeoverText.Hit, h.dex = dex ∧ IsTakeover d h)

/-! ### Sentence 6 of the never page: positions grow only with consent -/

private theorem growth_of (routed : Attempt.Routes Percolator.Core.program op run) (keeps : SaneOpStep op)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) →
      GrowthAllowed d.pid d.c d.after (entryOf d)) : GrowthOpStep op :=
  fun dep c c' metas sg data calls reached numbered sane byte step => by
    have saneAfter := (keeps dep c c' metas sg data calls reached numbered sane byte step).2
    exact Never.of_handler_calls routed
      (Q := fun a b => a = c → (∀ dex, Sane b dep.progId dex) →
        GrowthAllowed dep.progId a b (.ours metas sg data calls))
      reached byte step (fun d ok pid same entry _ saneAfter dex p is grew => by
        rw [← pid] at saneAfter is ⊢
        rw [← entry]
        have eq : d.after.acctOrEmpty p = d.committed.acctOrEmpty p :=
          d.after_acct ok (.inl ((saneAfter dex).2.2.2 p (.inr (.inr is))))
        refine each d ok (fun x => pid ▸ same ▸ sane x) dex p ?_ ?_
        · unfold PortfolioOf portfolioAt at is ⊢
          rw [eq]
          exact is
        · unfold Audit.Never.Grew positions at grew ⊢
          rw [eq]
          exact grew)
      rfl saneAfter

/-- **Op 11 and 23.** -/
theorem trade_growth (routed : Attempt.Routes Percolator.Core.program op run) (keeps : SaneOpStep op)
    (shows : ∀ d : Attempt run op 0, d.ok → Trades d) : GrowthOpStep op :=
  growth_of routed keeps fun d ok sane => by
    obtain ⟨dex, -, there⟩ := shows d ok
    obtain ⟨t, matcher, -, is⟩ := there (sane dex)
    have grows := TradeDone.growth is.done is.signed.consent.1 is.signed.consent.2
    rwa [is.before, is.after, is.pid] at grows

/-- **Op 15.** -/
theorem takeover_growth (routed : Attempt.Routes Percolator.Core.program op run) (keeps : SaneOpStep op)
    (shows : ∀ d : Attempt run op 0, d.ok → Takes d) : GrowthOpStep op :=
  growth_of routed keeps fun d ok sane => by
    obtain ⟨dex, -, there⟩ := shows d ok
    obtain ⟨h, here, is⟩ := there (sane dex)
    have saneHere : Sane h.before h.pid h.dex := by
      rw [is.before, is.pid, here]
      exact sane dex
    have grows := TakeoverDone.growth is.done saneHere (TakeoverDone.consented is.signed)
    rwa [is.before, is.after, is.pid] at grows

/-! ### Headline 1a: nobody takes what is covered. The row is `⟨_, routed, trade_covered shows⟩`. -/

/-- Whoever consented signed, or had chosen a matcher. -/
private theorem signed_or_matched {d : Attempt run op 0} {q : Pubkey}
    (consent : Audit.Never.Consented d.c q (entryOf d)) :
    (portfolioAt d.c q).owner ∈ d.sg ∨ (portfolioAt d.c q).matcherCtx ≠ Pubkey.zero := by
  obtain ⟨metas, sg, data, calls, same, who⟩ := consent
  cases same
  exact who.imp id fun has => has.1

/-- **Op 11 and 23.** -/
theorem trade_covered (shows : ∀ d : Attempt run op 0, d.ok → Trades d) (d : Attempt run op 0) (ok : d.ok) :
    Covered.Keeps d :=
  fun dex p sane isP alone _ _ => by
    obtain ⟨home, others, there⟩ := shows d ok
    by_cases here : dex = home
    · subst here
      obtain ⟨t, matcher, -, is⟩ := there sane
      have consent := is.signed.consent
      rw [is.before] at consent
      have both : ∀ q ∈ [t.a, t.b],
          (portfolioAt t.before q).owner ∈ d.sg ∨ (portfolioAt t.before q).matcherCtx ≠ Pubkey.zero := by
        rw [is.before]
        intro q mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact signed_or_matched consent.1
        · exact signed_or_matched consent.2
      rw [← is.before] at isP alone ⊢
      rw [← is.pid] at isP
      rw [← is.after]
      exact Covered.trade is.done both isP alone.1 alone.2
    · exact .account (others dex p here (.inr isP))

/-- **Op 15.** -/
theorem takeover_covered (shows : ∀ d : Attempt run op 0, d.ok → Takes d) (d : Attempt run op 0) (ok : d.ok) :
    Covered.Keeps d :=
  fun dex p sane isP alone free covered => by
    obtain ⟨home, others, there⟩ := shows d ok
    by_cases here : dex = home
    · subst here
      obtain ⟨h, -, is⟩ := there sane
      have signed : (portfolioAt h.before h.taker).owner ∈ d.sg := by
        obtain ⟨metas, sg, data, calls, same, who, -⟩ := is.signed.named
        cases same
        exact who
      rw [← is.before] at sane isP alone free covered ⊢
      rw [← is.pid] at sane isP
      rw [← is.after]
      exact Covered.takeover is.done signed sane isP alone.1 free covered
    · exact .account (others dex p here (.inr isP))

end Percolator.Core.Proofs.TradeAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeAttempts."
