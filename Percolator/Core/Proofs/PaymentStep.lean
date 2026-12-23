import Percolator.Core.Proofs.History

/-!
# The step of an operation that pays tokens

`Step` speaks of DEX accounts, markets and portfolios. A payment changes two token accounts and one record, so only the
record matters. Nothing about SOL is assumed: also a token account that ends without lamports is no record.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- The record at `k` is no DEX, and afterwards it is the market or portfolio that it was. -/
structure SameRecord (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop where
  noDex : ¬ DexOf c pid k
  noNewDex : ¬ DexOf c' pid k
  market : ∀ d, MarketOf c' pid d k → MarketOf c pid d k ∧ OnlyMarketCounters (marketNow c k) (marketNow c' k)
  portfolio : ∀ d, PortfolioOf c' pid d k → PortfolioOf c pid d k

theorem step_of_payment {pid src dst mint auth : Pubkey} {amount : UInt64} {c c' : Chain} (record : Pubkey)
    (same : SameRecord pid c c' record) (moved : Transferred c c' mint src dst auth amount)
    (rest : ∀ k, k ∉ [record, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) : Step pid c c' := by
  have token : ∀ k, k = src ∨ k = dst →
      (c.acctOrEmpty k).data.size = 165 ∧ (c'.acctOrEmpty k).data.size = 165 := by
    rintro k (rfl | rfl)
    · exact ⟨moved.source.2.1, moved.sourceBytes.2.1.trans moved.source.2.1⟩
    · exact ⟨moved.destination.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1⟩
  have cases_ : ∀ k, k = record ∨ (k = src ∨ k = dst) ∨ c'.acctOrEmpty k = c.acctOrEmpty k := by
    intro k
    by_cases a : k = record
    · exact .inl a
    by_cases b : k = src
    · exact .inr (.inl (.inl b))
    by_cases e : k = dst
    · exact .inr (.inl (.inr e))
    exact .inr (.inr (rest k (by simp [a, b, e])))
  constructor
  · intro d live
    rcases cases_ d with rfl | paid | eq
    · exact absurd live.1 same.noDex
    · exact absurd ((token d paid).1.symm.trans live.1.2.1) (by decide)
    · unfold LiveDex DexOf dexNow at *
      rw [eq]
      exact ⟨live, UInt64.le_refl _⟩
  · intro d k is
    rcases cases_ k with rfl | paid | eq
    · exact .inl (same.market d is)
    · exact absurd ((token k paid).2.symm.trans is.2.1) (by decide)
    · unfold MarketOf marketAt marketNow at *
      rw [eq] at is ⊢
      exact .inl ⟨is, counters_refl _⟩
  · intro d k is
    rcases cases_ k with rfl | paid | eq
    · exact .inl (same.portfolio d is)
    · exact absurd ((token k paid).2.symm.trans is.2.1) (by decide)
    · unfold PortfolioOf portfolioAt at *
      rw [eq] at is
      exact .inl is
  · intro d is
    rcases cases_ d with rfl | paid | eq
    · exact absurd is same.noNewDex
    · exact absurd ((token d paid).2.symm.trans is.2.1) (by decide)
    · unfold DexOf at *
      rw [eq] at is
      exact .inl is
  · intro d live
    rcases cases_ d with rfl | paid | eq
    · exact absurd live.1 same.noDex
    · exact absurd ((token d paid).1.symm.trans live.1.2.1) (by decide)
    · unfold dexNow
      rw [eq]

/-- A market whose counters moved, for `step_of_payment`. -/
theorem sameRecord_market {pid k : Pubkey} {c c' : Chain}
    (was : IsRecord (c.acctOrEmpty k) pid Rec.Market.size Rec.Market.marker)
    (is : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (rules : OnlyMarketCounters (marketNow c k) (marketNow c' k)) : SameRecord pid c c' k where
  noDex dex := absurd (was.2.2.1.symm.trans dex.2.1) (by decide)
  noNewDex dex := absurd (is.symm.trans dex.2.1) (by decide)
  market d now := by
    refine ⟨⟨was.2.1, was.2.2.1, was.2.2.2, ?_⟩, rules⟩
    have dex : (marketNow c' k).dex = (marketNow c k).dex := by
      unfold OnlyMarketCounters at rules
      rw [rules]
    exact dex.symm.trans now.2.2.2
  portfolio d now := absurd (is.symm.trans now.2.1) (by decide)

/-- A portfolio that names the same DEX, for `step_of_payment`. -/
theorem sameRecord_portfolio {pid k : Pubkey} {c c' : Chain}
    (was : IsRecord (c.acctOrEmpty k) pid Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (is : (c'.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat)
    (dex : (portfolioNow c' k).dex = (portfolioNow c k).dex) : SameRecord pid c c' k where
  noDex d := absurd (was.2.2.1.symm.trans d.2.1) (by decide)
  noNewDex d := absurd (is.symm.trans d.2.1) (by decide)
  market d now := absurd (is.symm.trans now.2.1) (by decide)
  portfolio d now := ⟨was.2.1, was.2.2.1, was.2.2.2, dex.symm.trans now.2.2.2⟩

end Percolator.Core.Proofs.Never
