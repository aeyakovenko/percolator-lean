import Percolator.Core.Proofs.ExactEach
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.LentStep
import Percolator.Core.Proofs.PaysStep

/-!
# What each operation owes for `LentCrossMarginBufferComesBack`, and how a handler gives it

`LentOpStep` for every operation but the price update, which adds to the ROUNDING WON (`price_owes`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact Percolator.Core.Proofs.Never

/-! ## The obligation -/

/-- One for each `IxOp` but the price update. -/
def LentOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg data calls
    (w : Rat), (¬ MarketOf c dep.progId dex k → 0 ≤ w) → dep.entrypoint = Percolator.Core.program → (∀ x, Sane c dep.progId x) → (∀ x, Sane c' dep.progId x) →
  ExactCounts c dep.progId dex →
  LossesFit c dep.progId dex k → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  Owes c dep.progId dex k w → Owes c' dep.progId dex k w

/-- The end of a transaction removes accounts without SOL; `Sane` says no record is one. -/
theorem committed_acct {c c' : Chain} {pid dex a : Pubkey} (sane : Sane c' pid dex)
    (is : MarketOf c' pid dex a ∨ PortfolioOf c' pid dex a ∨ MarketOf (removeEmptied c c') pid dex a ∨
      PortfolioOf (removeEmptied c c') pid dex a) : c'.acctOrEmpty a = (removeEmptied c c').acctOrEmpty a := by
  have each : (removeEmptied c c').acctOrEmpty a = c'.acctOrEmpty a ∨
      ((removeEmptied c c').acctOrEmpty a).data.size = 0 ∧ (c'.acctOrEmpty a).lamports = 0 := by
    cases get : c'.accts a with
    | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
    | some x =>
      by_cases gone : x.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty a) (c.acctOrEmpty a)
      · have removed : (removeEmptied c c').accts a = none := by
          simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
        refine .inr ⟨by simp only [Chain.acctOrEmpty, removed]; rfl, ?_⟩
        have now : c'.acctOrEmpty a = x := by simp only [Chain.acctOrEmpty, get]
        rw [now]
        exact gone.1
      · have found : (removeEmptied c c').accts a = some x := by
          simp only [removeEmptied, get, gone, ↓reduceIte]
        exact .inl (by simp only [Chain.acctOrEmpty, found, get])
  rcases each with eq | ⟨empty, broke⟩
  · exact eq.symm
  have none : ∀ n : Nat, ((removeEmptied c c').acctOrEmpty a).data.size = n → n = 0 := fun n h => h.symm.trans empty
  rcases is with h | h | h | h
  · exact absurd broke (sane.2.2.2 a (.inr (.inl h)))
  · exact absurd broke (sane.2.2.2 a (.inr (.inr h)))
  · exact absurd (none _ h.2.1) (by decide)
  · exact absurd (none _ h.2.1) (by decide)
theorem owes_committed {c c' : Chain} {pid dex k : Pubkey} {w : Rat} (sane : Sane c' pid dex)
    (was : Owes (removeEmptied c c') pid dex k w) : Owes c' pid dex k w := by
  intro is active
  have eq := committed_acct (c := c) sane (.inl is)
  have market : marketAt c' k = marketAt (removeEmptied c c') k := by
    unfold marketAt
    rw [eq]
  have before : MarketOf (removeEmptied c c') pid dex k := by
    unfold MarketOf at is ⊢
    rwa [eq, market] at is
  have records : ∀ a, PortfolioOf c' pid dex a ∨ PortfolioOf (removeEmptied c c') pid dex a →
      (PortfolioOf c' pid dex a ∧ PortfolioOf (removeEmptied c c') pid dex a) ∧
      due c' a k = due (removeEmptied c c') a k := by
    intro a either
    have eq := committed_acct (c := c) sane (either.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))
    have iff : PortfolioOf c' pid dex a ↔ PortfolioOf (removeEmptied c c') pid dex a := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    refine ⟨either.elim (fun h => ⟨h, iff.mp h⟩) (fun h => ⟨iff.mpr h, h⟩), ?_⟩
    unfold due held sided positions
    rw [eq, market]
  have money : room (marketAt (removeEmptied c c') k) ≤ room (marketAt c' k) := by
    rw [market]
    exact Rat.le_refl
  refine (was before (market ▸ active)).frame money (fun a is_ _ => ?_) fun a is_ _ => ?_
  · have both := records a (.inr is_)
    exact ⟨both.1.1, both.2⟩
  · have both := records a (.inl is_)
    exact ⟨both.1.2, both.2⟩

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k (w : Rat), (∀ x, Sane d.c d.pid x) →
      (¬ MarketOf d.c d.pid dex k → 0 ≤ w) → ExactCounts d.c d.pid dex → LossesFit d.c d.pid dex k → Owes d.c d.pid dex k w → Owes d.after d.pid dex k w) :
    LentOpStep op := by
  intro dep dex k c c' metas sg data calls w start entry sane sane' exact_ fits byte step owes
  refine Pays.of_call routed (Q := fun b => (∀ x, Sane b dep.progId x) → Owes b dep.progId dex k w) entry byte step
    (fun d ok pid same _ _ saneAfter => ?_) sane'
  have := each d ok dex k w (fun x => by rw [pid, same]; exact sane x) (by rw [pid, same]; exact start) (by rw [pid, same]; exact exact_)
    (by rw [pid, same]; exact fits) (by rw [pid, same]; exact owes)
  rw [d.after_eq ok, pid] at this
  exact owes_committed (saneAfter dex) this

/-- A step without a call of this program. -/
theorem owes_quiet {pid dex k : Pubkey} {c c' : Chain} {w : Rat} (quiet : Quiet pid c c') (sane : Sane c pid dex)
    (owes : Owes c pid dex k w) : Owes c' pid dex k w := by
  intro is active
  have market : MarketOf c pid dex k ∧ marketAt c' k = marketAt c k := by
    have owner := (quiet.records dex k (.inl is)).symm.trans is.1
    have data := quiet.data k owner is.1
    have same : marketAt c' k = marketAt c k := by
      unfold marketAt
      rw [data]
    refine ⟨⟨owner, ?_, ?_, same ▸ is.2.2.2⟩, same⟩
    · rw [← data]
      exact is.2.1
    · rw [← data]
      exact is.2.2.1
  have records : ∀ p, PortfolioOf c pid dex p → PortfolioOf c' pid dex p ∧ due c' p k = due c p k := by
    intro p was
    obtain ⟨owner, data, -⟩ := quiet.stays p was.1 (sane.2.2.2 p (.inr (.inr was)))
    have header : portfolioAt c' p = portfolioAt c p := by
      unfold portfolioAt
      rw [data]
    refine ⟨⟨owner, by rw [data]; exact was.2.1, by rw [data]; exact was.2.2.1, header ▸ was.2.2.2⟩, ?_⟩
    unfold due held sided positions
    rw [data, market.2]
  have money : room (marketAt c k) ≤ room (marketAt c' k) := by
    rw [market.2]
    exact Rat.le_refl
  refine (owes market.1 (market.2 ▸ active)).frame money (fun p was _ => records p was) fun p now _ => ?_
  have old : PortfolioOf c pid dex p := by
    have owner := (quiet.records dex p (.inr (.inl now))).symm.trans now.1
    have data := quiet.data p owner now.1
    have header : portfolioAt c' p = portfolioAt c p := by
      unfold portfolioAt
      rw [data]
    exact ⟨owner, by rw [← data]; exact now.2.1, by rw [← data]; exact now.2.2.1, header ▸ now.2.2.2⟩
  exact ⟨old, (records p old).2⟩

/-- So the same was won. -/
theorem unrounded_committed {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c' pid dex)
    (market : MarketOf c' pid dex k) (p : Pubkey) :
    unrounded (removeEmptied c c') pid dex k p = unrounded c' pid dex k p := by
  have same : marketAt (removeEmptied c c') k = marketAt c' k := by
    unfold marketAt
    rw [committed_acct (c := c) sane (.inl market)]
  by_cases is : PortfolioOf c' pid dex p ∨ PortfolioOf (removeEmptied c c') pid dex p
  · have eq := committed_acct (c := c) sane (is.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))
    unfold unrounded PortfolioOf portfolioAt positions
    rw [← eq, same]
  · have before : ¬ PortfolioOf (removeEmptied c c') pid dex p := fun h => is (.inr h)
    have later : ¬ PortfolioOf c' pid dex p := fun h => is (.inl h)
    exact (ite_eq_left before).trans (ite_eq_left later).symm

/-- A step without a call of this program keeps every market. -/
theorem quiet_market {pid dex k : Pubkey} {c c' : Chain} (quiet : Quiet pid c c') (sane : Sane c pid dex)
    (is : MarketOf c pid dex k) : MarketOf c' pid dex k := by
  obtain ⟨owner, data, -⟩ := quiet.stays k is.1 (sane.2.2.2 k (.inr (.inl is)))
  have same : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  exact ⟨owner, by rw [data]; exact is.2.1, by rw [data]; exact is.2.2.1, same ▸ is.2.2.2⟩

end Percolator.Core.Proofs.Lent
