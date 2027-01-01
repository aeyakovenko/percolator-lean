import Percolator.Core.Audit.Exit
import Percolator.Core.Proofs.StoryPath

/-!
# A gain in one market and a loss in another

Another end of the history: it leaves it where the first market has gone to 1.10 (`risen`). In the same slot the second
market falls from 1.00 to 0.95. Ann is long in both, so she has won 20 in the first and lost 0.5 in the second. Cleo is
short in both and has it the other way round. Nobody has booked any of it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryBothWays

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Story

/-- Op 4: the price of the second market is 0.95. -/
def apart : World := { risen with
    second := marketOf 2 [(512, 2), (280, 950000), (288, 1020), (296, 4611686018427387904), (304, 4611686027927387904),
      (312, 4611686008927387904), (320, 10000000), (328, 10000000), (336, 10000000), (344, 10000000), (352, 2),
      (400, 20000), (440, 1011)] }

theorem small_risen : Small risen := small_of (by decide +kernel)

theorem apart_record : repriced (Audit.Positions.hourOf (chain risen)) 1020 950000 4611686018427387904 4611686027927387904 4611686008927387904
    (Rec.Market.readBytes risen.second.data) = Rec.Market.readBytes apart.second.data := by
  simp only [apart, risen, idle, crossed, marketOf, marketWith, poolWords]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)

theorem apart_allowed : (priceCall small_risen .two 950000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem to_apart : Leads risen (priceMetas .two) [priceKey] (priceData 950000) apart :=
  price_step small_risen .two apart.second ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 950000
    (by price_facts)
    apart_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) apart_record)

theorem way_apart : Way withMarket apart :=
  way_risen.step (fits_of (by decide +kernel) risen_market _ (last_positions rfl rfl rfl) (by each)) to_apart

theorem apart_reached : Reached Percolator.Core.program dep (chain apart) := reached (way_withMarket.trans way_apart)

/-- Who holds what: Ann is long in both markets, Bob short in the first, Cleo short in both. -/
theorem apart_positions (who : Who) : positions (chain apart) who.place =
    legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who :=
  last_positions (w := apart) rfl rfl rfl who

theorem apart_first : marketAt (chain apart) market =
    live 1100000 1020 4611686029427387904 4611686007427387904 3 1600000000 0 :=
  (market_of apart).trans ((market_of risen).symm.trans risen_market)

/-- What Ann and Cleo have won or lost in each market since the last booking. -/
theorem both_ways :
    Exit.rawResult (marketAt (chain apart) market) annSettled = 20000000 ∧
    Exit.rawResult (marketAt (chain apart) second) annSecond = -500000 ∧
    Exit.rawResult (marketAt (chain apart) market) cleoHeld = -411523 ∧
    Exit.rawResult (marketAt (chain apart) second) cleoSecond = 500000 := by
  rw [apart_first]
  unfold Exit.rawResult
  decide +kernel

end Percolator.Core.Proofs.StoryBothWays

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryBothWays."
