import Percolator.Core.Proofs.StoryBegin
import Percolator.Core.Proofs.StoryPrices
import Percolator.Core.Proofs.StoryTrades

/-!
# One history of Core: the second market, and the last price of the first
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

theorem small_annOut : Small annOut := small_of (by decide +kernel)
theorem small_soon : Small soon := small_of (by decide +kernel)
theorem small_bothPriced : Small bothPriced := small_of (by decide +kernel)
theorem small_idle : Small idle := small_of (by decide +kernel)
theorem small_silent : Small silent := small_of (by decide +kernel)

theorem to_withSecond : Leads annOut (createMetas .two priceKey) [second] (CreateMarket.dataOf terms) withSecond := by
  refine create_step small_annOut .two priceKey terms withSecond.dex withSecond.second (by decide +kernel) ?_
    ⟨rfl, rfl, by decide⟩
    ⟨rfl, rfl, by decide⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (fun is => is.trans (by decide +kernel)) (by
      simp only [withSecond, Story.marketOf, marketWith, poolWords, market_read]
      exact of_numbers (by decide +kernel))
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem third_record : repriced (Audit.Positions.hourOf (chain soon))
    1012 1000000 4611686018427387904 4611686028427387904 4611686008427387904
    (Rec.Market.readBytes soon.second.data) = Rec.Market.readBytes bothPriced.second.data := by market_record

theorem fourth_record : repriced (Audit.Positions.hourOf (chain silent)) 1200 1000000 4611686018427387904 4611686028427387904 4611686008427387904
    (Rec.Market.readBytes silent.second.data) = Rec.Market.readBytes old.second.data := by market_record

theorem third_allowed : (priceCall small_soon .two 1000000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem fourth_allowed : (priceCall small_silent .two 1000000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem to_bothPriced : Leads soon (priceMetas .two) [priceKey] (priceData 1000000) bothPriced :=
  price_step small_soon .two bothPriced.second ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1000000
    (by price_facts)
    third_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) third_record)

theorem to_old : Leads silent (priceMetas .two) [priceKey] (priceData 1000000) old :=
  price_step small_silent .two old.second ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1000000
    (by price_facts)
    fourth_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) fourth_record)

theorem last_record : repriced (Audit.Positions.hourOf (chain idle)) 1020 1100000 4611686018427387904 4611686029427387904 4611686007427387904
    (Rec.Market.readBytes idle.market.data) = Rec.Market.readBytes risen.market.data := by market_record

theorem last_allowed : (priceCall small_idle .one 1100000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem to_risen : Leads idle (priceMetas .one) [priceKey] (priceData 1100000) risen :=
  price_step small_idle .one risen.market ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1100000
    (by price_facts)
    last_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) last_record)

theorem to_crossed : Leads bothPriced (tradeMetas .one .three [.one, .two]) [annKey, cleoKey]
    (tradeData [0, 10000000]) crossed := by
  have p := put_crossed bothPriced crossed.ann crossed.cleo crossed.second
  refine trade_step small_bothPriced .one .three [.one, .two] [0, 10000000] (by decide +kernel) (by decide)
    (by decide) crossMoves cross_computed
    (List.forall_mem_cons.mpr ⟨⟨mkt_in (w := bothPriced) .two, rfl, rfl⟩, List.forall_mem_cons.mpr
      ⟨⟨of_in (w := bothPriced) .one, rfl, rfl⟩,
        List.forall_mem_singleton.mpr ⟨of_in (w := bothPriced) .three, rfl, rfl⟩⟩⟩) rfl p.1 p.2

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
