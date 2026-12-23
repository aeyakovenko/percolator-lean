import Percolator.Core.Proofs.History

/-!
# Insurance and portfolios over a history

Each sentence follows from `OpsStep` and one more fact about each call of this program. These facts are the lists
`OpsInsurance` and `OpsPortfolio`, to be proved operation by operation.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.Headline (InsuranceStays insurers)

/-! ### A market's insurance -/

/-- Of a market that stays: the insurance stays as far as the signers allow, and a resolved market stays resolved. -/
def OpsInsurance : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.dispatch dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ d k, IsMarket c dep.progId d k → IsMarket c' dep.progId d k →
  (marketNow c' k).marketId = (marketNow c k).marketId →
  InsuranceStays sg (marketRec c k) (marketRec c' k) ∧
  ((marketRec c k).status = STATUS_RESOLVED → (marketRec c' k).status = STATUS_RESOLVED)

/-- **A market's insurance falls only by its key**, over any history: without that key's signature, what lies there
    and what is lent together do not fall, unless the market is resolved on the way. Resolving writes off what is still
    lent, so over such a history this compares nothing. -/
theorem insuranceStays_over_history (ops : OpsStep) (insured : OpsInsurance) {dep : Deployment} {dex k : Pubkey}
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.dispatch dep c)
    (is : IsMarket c dep.progId dex k) (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (marketRec c k).insuranceAuth ∉ sg)
    (key : (marketRec c k).insuranceAuth ≠ Pubkey.zero) (still : IsMarket c' dep.progId dex k)
    (same : (marketNow c' k).marketId = (marketNow c k).marketId)
    (unresolved : (marketRec c' k).status = STATUS_RESOLVED → (marketRec c k).status = STATUS_RESOLVED) :
    insurers (marketRec c k) ≤ insurers (marketRec c' k) := by
  have numbered := reached_numbered ops reached
  obtain ⟨live, below⟩ := numbered.markets dex k is
  have auth : ∀ x : Chain, (marketRec x k).insuranceAuth = (marketNow x k).insuranceAuth := fun _ => rfl
  have held := along ops (Inv := fun x => LiveDex x dep.progId dex ∧
      (marketNow c k).marketId < (dexNow x dex).nextMarketId ∧
      (IsMarket x dep.progId dex k → (OnlyMarketCounters (marketNow c k) (marketNow x k) ∧
          ((marketRec c k).status = STATUS_RESOLVED → (marketRec x k).status = STATUS_RESOLVED) ∧
          (((marketRec x k).status = STATUS_RESOLVED → (marketRec c k).status = STATUS_RESOLVED) →
            insurers (marketRec c k) ≤ insurers (marketRec x k))) ∨
        (marketNow c k).marketId < (marketNow x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl ⟨rfl, id, fun _ => Nat.le_refl _⟩⟩ (by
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
      · have same : marketRec b k = marketRec a k := by
          unfold marketRec
          rw [quiet.data k was.1 isB.1]
        rw [same]
        exact ⟨resolved, stays⟩
      obtain ⟨money, mono⟩ := insured dep a b metas sg data calls reachedA numbered one dex k was isB
        (counters_number rules)
      have sameKey : (marketRec a k).insuranceAuth = (marketRec c k).insuranceAuth := by
        rw [auth, auth]
        have kept : OnlyMarketCounters (marketNow c k) (marketNow a k) := kept
        unfold OnlyMarketCounters at kept
        rw [kept]
      obtain ⟨first, -⟩ := money (sameKey ▸ key) (sameKey ▸ unsigned _ _ _ _ inside)
      refine ⟨fun r => mono (resolved r), fun back => ?_⟩
      have one_ : (marketRec b k).status = STATUS_RESOLVED → (marketRec a k).status = STATUS_RESOLVED :=
        fun r => resolved (back r)
      exact Nat.le_trans (stays fun r => back (mono r)) (first one_))
  rcases held.2.2.2 still with ⟨_, _, stays⟩ | later
  · exact stays unresolved
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)

/-! ### My portfolio -/

/-- Without the owner's signature a call leaves a portfolio, with its owner, its matcher and its DEX, and with SOL. -/
def OpsPortfolio : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.dispatch dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ d p, IsPortfolio c dep.progId d p →
  (c.acctOrEmpty p).lamports ≠ 0 → (portfolioNow c p).owner ∉ sg →
  IsPortfolio c' dep.progId d p ∧ (c'.acctOrEmpty p).lamports ≠ 0 ∧
  OnlyMoneyAndMargins (portfolioNow c p) (portfolioNow c' p)

/-- **My portfolio stays mine**, over any history that I sign nothing in: the same owner, matcher and DEX. -/
theorem portfolio_stays_over_history (ops : OpsStep) (mine : OpsPortfolio) {dep : Deployment} {dex p : Pubkey}
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.dispatch dep c)
    (is : IsPortfolio c dep.progId dex p) (funded : (c.acctOrEmpty p).lamports ≠ 0)
    (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioNow c p).owner ∉ sg) :
    IsPortfolio c' dep.progId dex p ∧ OnlyMoneyAndMargins (portfolioNow c p) (portfolioNow c' p) := by
  have held := along ops (Inv := fun x => IsPortfolio x dep.progId dex p ∧ (x.acctOrEmpty p).lamports ≠ 0 ∧
      OnlyMoneyAndMargins (portfolioNow c p) (portfolioNow x p))
    path reached (reached_numbered ops reached) ⟨is, funded, rfl⟩ (by
      intro a b reachedA numbered _ what ⟨was, lives, kept⟩
      have trans : OnlyMoneyAndMargins (portfolioNow a p) (portfolioNow b p) →
          OnlyMoneyAndMargins (portfolioNow c p) (portfolioNow b p) := by
        intro more
        unfold OnlyMoneyAndMargins at kept more ⊢
        revert kept more
        generalize portfolioNow a p = x
        generalize portfolioNow b p = y
        generalize portfolioNow c p = z
        intro kept more
        cases x
        cases y
        cases z
        simp_all
      rcases what with quiet | ⟨metas, sg, data, calls, inside, one⟩
      · obtain ⟨owner, same, alive⟩ := quiet.stays p was.1 lives
        have record : portfolioRec b p = portfolioRec a p := by
          unfold portfolioRec
          rw [same]
        have now : portfolioNow b p = portfolioNow a p := by
          unfold portfolioNow
          rw [same]
        refine ⟨⟨owner, ?_, ?_, ?_⟩, alive, trans (now ▸ rfl)⟩
        · rw [same]
          exact was.2.1
        · rw [record]
          exact was.2.2.1
        · rw [record]
          exact was.2.2.2
      have owner : (portfolioNow a p).owner = (portfolioNow c p).owner := by
        unfold OnlyMoneyAndMargins at kept
        rw [kept]
      obtain ⟨now, alive, more⟩ := mine dep a b metas sg data calls reachedA numbered one dex p was lives
        (owner ▸ unsigned _ _ _ _ inside)
      exact ⟨now, alive, trans more⟩)
  exact ⟨held.2.1, held.2.2.2⟩

end Percolator.Core.Proofs.Never
