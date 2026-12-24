import Percolator.Core.Audit.Trade

/-!
Not part of the tree (`lake env lean wip-wwords/ReduceOldFromNew.lean`). Two old trade statements of
`PromiseCoreLiqAndAdl`, derived from the trade page's sentences (hypotheses) for a fill that only reduces one side.

* `reduce_only_never_increases_risk`: `buyer_reduces`, `seller_reduces`: that side's position does not grow and does
  not change side. The margin is a function of the size, so the old margin clause is arithmetic, not a page sentence.
  In a market that a liquidation has cut, closing 1 of the smallest units may leave the position as it was.
* `compiled_close_strictly_reduces_position`: the same two. Weaker: strictly smaller only in an uncut market or for
  more than 1 smallest unit. Its other half (the close does not take from the others on the side) is `OthersKeepTheirs`.
-/
set_option autoImplicit false

namespace ReduceOldFromNew
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText

theorem buyer_reduces {d : Deal} (fits : OnlyWhatFits d) (moves : PositionsMove d) (f : Fill) (mem : f ∈ d.fills)
    (only : f.buyerOnlyReduces) :
    let old := position d.before f.buyer f.market
    let new := position d.after f.buyer f.market
    new.natAbs ≤ old.natAbs ∧ old ≤ 0 ∧ new ≤ 0 ∧ (f.Uncut d.before ∨ 1 < f.qty → new.natAbs < old.natAbs) := by
  obtain ⟨⟨qty, -, -, -, reduces, -⟩, after, -⟩ := fits f mem
  obtain ⟨slack, other, moved, -, small, -, exact_⟩ := moves f mem
  have fit := reduces only
  have still := after only
  refine ⟨by omega, by omega, still, fun shrink => ?_⟩
  rcases shrink with uncut | two
  · have := (exact_ uncut).1
    omega
  · omega

theorem seller_reduces {d : Deal} (fits : OnlyWhatFits d) (moves : PositionsMove d) (f : Fill) (mem : f ∈ d.fills)
    (only : f.sellerOnlyReduces) :
    let old := position d.before f.seller f.market
    let new := position d.after f.seller f.market
    new.natAbs ≤ old.natAbs ∧ 0 ≤ old ∧ 0 ≤ new ∧ (f.Uncut d.before ∨ 1 < f.qty → new.natAbs < old.natAbs) := by
  obtain ⟨⟨qty, -, -, -, -, reduces, -⟩, -, after⟩ := fits f mem
  obtain ⟨other, slack, -, moved, -, small, exact_⟩ := moves f mem
  have fit := reduces only
  have still := after only
  refine ⟨by omega, by omega, still, fun shrink => ?_⟩
  rcases shrink with uncut | two
  · have := (exact_ uncut).2
    omega
  · omega

end ReduceOldFromNew
