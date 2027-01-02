import Percolator.Core.Proofs.HistoryOps

/-! # A side without a position

A market counts the holders of each side. Where the counts are exact, a side that nobody holds a position on counts
none (`nobody_left`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSide
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Positions

private theorem sum_zero : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0
  | [], _ => rfl
  | a :: l, all => by
    rw [List.sum_cons, all a (List.mem_cons_self ..), sum_zero fun n m => all n (List.mem_cons_of_mem _ m)]

/-- Where the counts are exact, a side that nobody holds a position on counts no holder. -/
theorem nobody_left_of {c : Chain} {pid dex k : Pubkey} (exact_ : ExactCounts c pid dex) (is : MarketOf c pid dex k)
    (side : UInt8) (none : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = k → l.side ≠ side) :
    (side = SIDE_LONG → (marketAt c k).holdersLong = 0) ∧
      (side = SIDE_SHORT → (marketAt c k).holdersShort = 0) := by
  obtain ⟨⟨ps, -, are, -, counted⟩, -⟩ := exact_
  obtain ⟨long, short, -⟩ := counted k is
  have zero : heldIn c ps k (holds side) = 0 := by
    unfold heldIn
    refine sum_zero fun n m => ?_
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp m
    refine sum_zero fun n m => ?_
    obtain ⟨l, has, rfl⟩ := List.mem_map.mp m
    obtain ⟨l_, here⟩ := List.mem_filter.mp has
    exact ite_eq_right (none p (are p mem) l l_ (by simpa using here))
  constructor
  · rintro rfl
    exact UInt64.toNat_inj.mp (long.symm.trans zero)
  · rintro rfl
    exact UInt64.toNat_inj.mp (short.symm.trans zero)

/-- **The last clearing leaves none**: a side that nobody holds a position on counts no holder. -/
theorem nobody_left {dep : Deployment} {c : Chain} (reached : Reached Percolator.Core.program dep c) {dex k : Pubkey}
    (is : MarketOf c dep.progId dex k) (side : UInt8)
    (none : ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ positions c p, l.market = k → l.side ≠ side) :
    (side = SIDE_LONG → (marketAt c k).holdersLong = 0) ∧
      (side = SIDE_SHORT → (marketAt c k).holdersShort = 0) :=
  nobody_left_of (Proofs.Exact.reached_exact_of Proofs.Never.opsStep reached dex) is side none

end Percolator.Core.Proofs.DeadSide
