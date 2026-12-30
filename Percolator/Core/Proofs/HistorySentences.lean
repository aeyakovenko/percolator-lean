import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.OwnerOnlyStep

/-!
# Insurance and portfolios over a history

Each sentence follows from `OpsStep` and one more fact about each call of this program. These facts are the lists
`OpsInsurance` and `OpsPortfolio`. `Insurers.insuranceStays_ever` and `Never.portfolioStays_ever` are the same two
sentences with these facts proved.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.Positions (OnlySums)
open Percolator.Core.Audit.Headline (InsuranceStays insurers)

/-! ### A market's insurance -/

/-- Of a market that stays: the insurance stays as far as the signers allow, and a resolved market stays resolved. -/
def OpsInsurance : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ d k, MarketOf c dep.progId d k → MarketOf c' dep.progId d k →
  (marketAt c' k).marketId = (marketAt c k).marketId →
  InsuranceStays sg (marketAt c k) (marketAt c' k) ∧
  ((marketAt c k).status = STATUS_RESOLVED → (marketAt c' k).status = STATUS_RESOLVED)

/-- **A market's insurance falls only by its key**, over any history without that key's signature, also in a market
    that names no key: while the market is not resolved, what lies there and what is lent together do not fall. In a
    market that was resolved before, what lies there does not fall either, if it has a key. Resolving on the way writes
    off what is still lent, so over such a history this compares nothing. -/
theorem insuranceStays_over_history (ops : OpsStep) (insured : OpsInsurance) {dep : Deployment} {dex k : Pubkey}
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program dep c)
    (is : MarketOf c dep.progId dex k) (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : (marketAt c k).insuranceAuth ≠ Pubkey.zero →
      ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (marketAt c k).insuranceAuth ∉ sg)
    (still : MarketOf c' dep.progId dex k) (same : (marketAt c' k).marketId = (marketAt c k).marketId) :
    ((marketAt c' k).status ≠ STATUS_RESOLVED → insurers (marketAt c k) ≤ insurers (marketAt c' k)) ∧
    ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).insuranceAuth ≠ Pubkey.zero →
      (marketAt c k).insurance.toNat ≤ (marketAt c' k).insurance.toNat) := by
  have numbered := reached_numbered ops reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k is
  have auth : ∀ x : Chain, (marketAt x k).insuranceAuth = (marketAt x k).insuranceAuth := fun _ => rfl
  have held := along ops (Inv := fun x => LiveDex x dep.progId dex ∧
      (marketAt c k).marketId < (dexAt x dex).nextMarketId ∧
      (MarketOf x dep.progId dex k → (OnlyMarketCounters (marketAt c k) (marketAt x k) ∧
          ((marketAt c k).status = STATUS_RESOLVED → (marketAt x k).status = STATUS_RESOLVED) ∧
          ((marketAt x k).status ≠ STATUS_RESOLVED → insurers (marketAt c k) ≤ insurers (marketAt x k)) ∧
          ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).insuranceAuth ≠ Pubkey.zero →
            (marketAt c k).insurance.toNat ≤ (marketAt x k).insurance.toNat)) ∨
        (marketAt c k).marketId < (marketAt x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl ⟨rfl, id, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩⟩ (by
      intro a b reachedA numbered step what ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun isB => ?_⟩
      rcases (step.markets dex k isB).symm with ⟨_, fresh, _⟩ | ⟨was, rules⟩
      · exact .inr (UInt64.lt_of_lt_of_le below fresh)
      rcases (market was).symm with later | ⟨kept, resolved, stays⟩
      · rw [counters_number rules]
        exact .inr later
      refine .inl ⟨counters_trans kept rules, ?_⟩
      rcases what with quiet | ⟨metas, sg, data, calls, inside, one⟩
      · have same : marketAt b k = marketAt a k := by
          unfold marketAt
          rw [quiet.data k was.1 isB.1]
        rw [same]
        exact ⟨resolved, stays⟩
      obtain ⟨money, mono⟩ := insured dep a b metas sg data calls reachedA numbered one dex k was isB
        (counters_number rules)
      have sameKey : (marketAt a k).insuranceAuth = (marketAt c k).insuranceAuth := by
        rw [auth, auth]
        have kept : OnlyMarketCounters (marketAt c k) (marketAt a k) := kept
        unfold OnlyMarketCounters at kept
        rw [kept]
      obtain ⟨open_, lying⟩ := money fun key => sameKey ▸ unsigned (sameKey ▸ key) _ _ _ _ inside
      exact ⟨fun r => mono (resolved r), fun un => Nat.le_trans (stays.1 fun r => un (mono r)) (open_ un),
        fun r key => Nat.le_trans (stays.2 r key) (lying (mono (resolved r)) (sameKey ▸ key))⟩)
  rcases held.2.2.2 still with ⟨_, _, stays⟩ | later
  · exact stays
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)

/-! ### My portfolio -/

/-- A step of the history closed a portfolio that a bankruptcy had emptied. -/
def WasClosed (dep : Deployment) (es : List TxEntry) (p : Pubkey) : Prop := ∃ a b e, e ∈ es ∧
  Reached Percolator.Core.program dep a ∧ EntryStep dep a e b ∧ OwnerOnly.Gone a b p

/-- Without the owner's signature a call leaves a portfolio, with its owner, its matcher and its DEX, and with SOL,
    unless it closes one that a bankruptcy emptied. -/
def OpsPortfolio : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ d p, PortfolioOf c dep.progId d p →
  (c.acctOrEmpty p).lamports ≠ 0 → (portfolioAt c p).owner ∉ sg →
  OwnerOnly.Gone c c' p ∨ PortfolioOf c' dep.progId d p ∧ (c'.acctOrEmpty p).lamports ≠ 0 ∧
  OwnerOnly.Sums (portfolioAt c p) (portfolioAt c' p)

/-- **My portfolio stays mine**, over any history that I sign nothing in: the same owner, matcher and DEX. Unless a
    bankruptcy empties it on the way and somebody closes it. -/
theorem portfolio_stays_over_history (ops : OpsStep) (mine : OpsPortfolio) {dep : Deployment} {dex p : Pubkey}
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program dep c)
    (is : PortfolioOf c dep.progId dex p) (funded : (c.acctOrEmpty p).lamports ≠ 0)
    (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioAt c p).owner ∉ sg) :
    WasClosed dep es p ∨
      PortfolioOf c' dep.progId dex p ∧ OwnerOnly.Sums (portfolioAt c p) (portfolioAt c' p) := by
  have held := along ops (Inv := fun x => WasClosed dep es p ∨
      PortfolioOf x dep.progId dex p ∧ (x.acctOrEmpty p).lamports ≠ 0 ∧
      OwnerOnly.Sums (portfolioAt c p) (portfolioAt x p))
    path reached (reached_numbered ops reached) (.inr ⟨is, funded, .of rfl⟩) (by
      intro a b reachedA numbered _ what held
      rcases held with closed | ⟨was, lives, kept⟩
      · exact .inl closed
      have trans : OwnerOnly.Sums (portfolioAt a p) (portfolioAt b p) →
          OwnerOnly.Sums (portfolioAt c p) (portfolioAt b p) := by
        intro more
        unfold OwnerOnly.Sums OnlySums at kept more ⊢
        revert kept more
        generalize portfolioAt a p = x
        generalize portfolioAt b p = y
        generalize portfolioAt c p = z
        intro kept more
        cases x
        cases y
        cases z
        simp_all
      rcases what with quiet | ⟨metas, sg, data, calls, inside, one⟩
      · obtain ⟨owner, same, alive⟩ := quiet.stays p was.1 lives
        have record : portfolioAt b p = portfolioAt a p := by
          unfold portfolioAt
          rw [same]
        refine .inr ⟨⟨owner, ?_, ?_, ?_⟩, alive, trans (record ▸ .of rfl)⟩
        · rw [same]
          exact was.2.1
        · rw [same]
          exact was.2.2.1
        · rw [record]
          exact was.2.2.2
      have owner : (portfolioAt a p).owner = (portfolioAt c p).owner := by
        unfold OwnerOnly.Sums OnlySums at kept
        exact (congrArg Rec.Portfolio.owner kept :)
      rcases mine dep a b metas sg data calls reachedA numbered one dex p was lives
        (owner ▸ unsigned _ _ _ _ inside) with gone | ⟨now, alive, more⟩
      · exact .inl ⟨a, b, _, inside, reachedA, one, gone⟩
      exact .inr ⟨now, alive, trans more⟩)
  exact held.2.imp id fun stays => ⟨stays.1, stays.2.2⟩

end Percolator.Core.Proofs.Never
