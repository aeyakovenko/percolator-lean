import Percolator.Core.Audit.Trade

/-!
Not part of the tree (`lake env lean wip-wwords/ReduceOldFromNew.lean`). Two old trade statements of
`PromiseCoreLiqAndAdl`, derived from the trade page's sentences (hypotheses) for a fill that only reduces one side.

* `reduce_only_never_increases_risk`: `buyer_reduces`, `seller_reduces`: that side's position does not grow and does
  not change side. In a market that a liquidation has cut, closing 1 of the smallest units may leave the position as it
  was. Weaker: that the margin required does not grow is not derived here (it is a function of the size).
* `compiled_close_strictly_reduces_position`: the same two, and `others_keep`. Weaker: strictly smaller only in an
  uncut market or for more than 1 smallest unit. Not said: the old bounds of the close amount by the side's raw size
  and open interest, which were about the removed kernel.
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

/-- The other half: whoever is not in the trade does not lose size. -/
theorem others_keep {d : Deal} (theirs : OthersKeepTheirs d) (p : Pubkey)
    (real : PortfolioOf d.before d.pid d.dex p ∧ p ≠ d.a ∧ p ≠ d.b) (f : Fill) (mem : f ∈ d.fills) :
    (position d.before p f.market).natAbs ≤ (position d.after p f.market).natAbs := by
  have one : [p].Nodup := by simp
  exact ((theirs [p] one (fun q inside => List.mem_singleton.mp inside ▸ real) f mem).1 p (List.mem_singleton.mpr rfl)).1

end ReduceOldFromNew
