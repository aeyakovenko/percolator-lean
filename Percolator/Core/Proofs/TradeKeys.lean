import LeanSVM.Verify.OfferCallModel
import LeanSVM.Verify.Hygiene
import Percolator.Core.Audit.Accounts
import Percolator.Core.Proofs.TradeFolds

/-! # What a trade writes

Only from the calculation, without a word about the state before. For Op 11 and Op 23. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeKeys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.OfferCall LeanSVM.Verify.Query
open Percolator.Core.Proofs.TradeFolds (ok_bind)

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

theorem step_keys {x y : Query.Inputs (Fin n)} {g : γ} : ∀ {l : List (TrailEntry × Nat)} {d d' : OfferCall.Done σ},
    (∀ a ∈ l, a ∈ x.rest.zipIdx) → (∀ p ∈ d.markets, ∃ q ∈ x.rest.zipIdx, h.traded x q.2 = true ∧ q.1.key = p.1) →
    l.foldlM (h.stepOne x y g) d = .ok d' → ∀ p ∈ d'.markets, ∃ q ∈ x.rest.zipIdx, h.traded x q.2 = true ∧ q.1.key = p.1
  | [], _, _, _, had, ran => by
    cases ran
    exact had
  | (e, i) :: l, d, d', all, had, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := ok_bind ran
    refine step_keys (fun b hb => all b (List.mem_cons_of_mem _ hb)) ?_ rest
    unfold OfferCall.stepOne at one
    dsimp only at one
    split at one
    · cases one
      exact had
    · rename_i asked
      obtain ⟨_, -, one⟩ := ok_bind one
      obtain ⟨_, -, one⟩ := ok_bind one
      obtain ⟨_, -, one⟩ := ok_bind one
      cases one
      intro p mem
      rcases List.mem_append.mp mem with old | new
      · exact had p old
      · rw [List.mem_singleton.mp new]
        exact ⟨(e, i), all (e, i) List.mem_cons_self, by simpa using asked, rfl⟩

theorem top_keys {u : TopUp lr σ π τ} {x : Query.Inputs (Fin n)} :
    ∀ {l : List (TrailEntry × Nat)} {d d' : OfferCall.Done σ},
      l.foldlM (h.topBoth u x) d = .ok d' → d'.markets = d.markets
  | [], _, _, ran => by
    cases ran
    rfl
  | (e, i) :: l, d, d', ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := ok_bind ran
    rw [top_keys rest]
    unfold OfferCall.topBoth at one
    dsimp only at one
    split at one
    · cases one
      rfl
    · obtain ⟨_, -, one⟩ := ok_bind one
      obtain ⟨_, -, one⟩ := ok_bind one
      cases one
      rfl

/-- Everything that is written is one of the two portfolios or a traded market. -/
theorem written {x y : Query.Inputs (Fin n)} {b : OfferCall.Asked α σ} {g : γ} {out : List (Pubkey × ByteArray)}
    (ran : h.after x y b g = .ok out) : ∀ p ∈ out,
      p.1 = x.key h.reads.taker.acc ∨ p.1 = x.key h.reads.maker.acc ∨ ∃ q ∈ x.rest.zipIdx, h.traded x q.2 = true ∧ q.1.key = p.1 := by
  have tail : ∀ d : OfferCall.Done σ, (∀ p ∈ d.markets, ∃ q ∈ x.rest.zipIdx, h.traded x q.2 = true ∧ q.1.key = p.1) → (do
      let takerSums ← h.atEnd.takerSums.mapM (OfferCall.sumOf h.reads.taker d.taker)
      let makerSums ← h.atEnd.makerSums.mapM (OfferCall.sumOf h.reads.maker d.maker)
      let v ← (h.atEnd.check d.state b.read g takerSums makerSums).eval
      return d.markets ++ [(x.key h.reads.taker.acc, OfferCall.put d.taker 0 (h.atEnd.takerHead v)),
        (x.key h.reads.maker.acc, OfferCall.put d.maker 0 (h.atEnd.makerHead v))]) = Except.ok out →
      ∀ p ∈ out, p.1 = x.key h.reads.taker.acc ∨ p.1 = x.key h.reads.maker.acc ∨ ∃ q ∈ x.rest.zipIdx, h.traded x q.2 = true ∧ q.1.key = p.1 := by
    intro d first ran p mem
    obtain ⟨_, -, ran⟩ := ok_bind ran
    obtain ⟨_, -, ran⟩ := ok_bind ran
    obtain ⟨v, -, ran⟩ := ok_bind ran
    cases ran
    rcases List.mem_append.mp mem with m | two
    · exact .inr (.inr (first p m))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at two
      rcases two with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
  unfold OfferCall.after at ran
  dsimp only at ran
  obtain ⟨d1, stepped, ran⟩ := ok_bind ran
  obtain ⟨s, -, ran⟩ := ok_bind ran
  have first := step_keys h (fun a mem => mem) (by
    intro _ no
    cases no) stepped
  split at ran
  · exact tail { d1 with state := s } first ran
  · obtain ⟨d3, topped, ran⟩ := ok_bind ran
    exact tail d3 (top_keys h topped ▸ first) ran

/-- One DEX has each record: no account is a record of two. -/
theorem one_dex {c : Chain} {pid x y k : Pubkey}
    (this : Percolator.Core.Audit.MarketOf c pid x k ∨ Percolator.Core.Audit.PortfolioOf c pid x k)
    (that : Percolator.Core.Audit.MarketOf c pid y k ∨ Percolator.Core.Audit.PortfolioOf c pid y k) : x = y := by
  rcases this with a | a
  · rcases that with b | b
    · exact a.2.2.2.symm.trans b.2.2.2
    · exact absurd (a.2.1.symm.trans b.2.1) (by decide)
  · rcases that with b | b
    · exact absurd (a.2.1.symm.trans b.2.1) (by decide)
    · exact a.2.2.2.symm.trans b.2.2.2

/-- An account that was not written, and that holds a record, is as before when the transaction ends. -/
theorem stays {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) :
    (removeEmptied c c').acctOrEmpty k = c.acctOrEmpty k := by
  rw [← same]
  unfold removeEmptied Chain.acctOrEmpty
  dsimp only
  cases get : c'.accts k with
  | none => rfl
  | some a =>
    dsimp only
    rw [ite_eq_right]
    intro gone
    have is_ : c'.acctOrEmpty k = a := by
      unfold Chain.acctOrEmpty
      rw [get]
    refine gone.2 ?_
    rw [← is_, same]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.TradeKeys

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeKeys."
