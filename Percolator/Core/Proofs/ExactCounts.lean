import Percolator.Core.Audit.ExactCounts

/-! # An operation that changes no position and no count keeps `ExactCounts` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Resolve (Covered)

private theorem heldIn_filter (c : Chain) (ps : List Pubkey) (k : Pubkey) (f : Rec.Leg → Nat) :
    heldIn c (ps.filter fun p => !(positions c p).isEmpty) k f = heldIn c ps k f := by
  unfold heldIn
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : positions c p <;> simp [List.filter_cons, h, ih]

private theorem heldIn_congr {c c' : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (same : ∀ p ∈ ps, positions c' p = positions c p) : heldIn c' ps k f = heldIn c ps k f := by
  unfold heldIn
  rw [List.map_congr_left fun p m => by rw [same p m]]

private theorem heldIn_zero {c : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (none : ∀ p ∈ ps, ∀ l ∈ positions c p, l.market ≠ k) : heldIn c ps k f = 0 := by
  unfold heldIn
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have empty : (positions c p).filter (·.market = k) = [] :=
      List.filter_eq_nil_iff.mpr fun l has => by simpa using none p (List.mem_cons_self ..) l has
    simp only [List.map_cons, List.sum_cons, empty, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ih fun q m => none q (List.mem_cons_of_mem _ m)

/-- **The common case.** The portfolios with a position are the same and hold the same. Each market after the call is
    one of before with the same three numbers, or a new one with nothing in it. -/
theorem of_unchanged {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex) (sane : Sane c pid dex)
    (holders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] →
      PortfolioOf c' pid dex p ∧ positions c' p = positions c p)
    (noNew : ∀ p, PortfolioOf c' pid dex p → positions c' p ≠ [] →
      PortfolioOf c pid dex p ∧ positions c' p = positions c p)
    (markets : ∀ k, MarketOf c' pid dex k →
      let m := marketAt c k
      let m' := marketAt c' k
      (MarketOf c pid dex k ∧ m'.rawBasisLong = m.rawBasisLong ∧ m'.rawBasisShort = m.rawBasisShort ∧
        m'.activeLegs = m.activeLegs ∧ (m'.status = STATUS_RESOLVED → Covered m')) ∨
      (¬ MarketOf c pid dex k ∧ m'.rawBasisLong = 0 ∧ m'.rawBasisShort = 0 ∧ m'.activeLegs = 0 ∧
        m'.status ≠ STATUS_RESOLVED)) : ExactCounts c' pid dex := by
  obtain ⟨⟨ps, once, are, all, counted⟩, -⟩ := was
  have held : ∀ p ∈ ps.filter (fun p => !(positions c p).isEmpty), p ∈ ps ∧ positions c p ≠ [] := by
    intro p m
    obtain ⟨mem, full⟩ := List.mem_filter.mp m
    exact ⟨mem, by simpa using full⟩
  have same : ∀ p ∈ ps.filter (fun p => !(positions c p).isEmpty), positions c' p = positions c p := fun p m =>
    (holders p (are p (held p m).1) (held p m).2).2
  refine ⟨⟨ps.filter fun p => !(positions c p).isEmpty, once.filter _, fun p m => ?_, fun p is full => ?_,
    fun k is => ?_⟩, fun k is resolved => ?_⟩
  · exact (holders p (are p (held p m).1) (held p m).2).1
  · obtain ⟨before, eq⟩ := noNew p is full
    rw [eq] at full
    exact List.mem_filter.mpr ⟨all p before full, by simpa using full⟩
  · unfold Counted
    simp only [heldIn_congr same]
    rcases markets k is with ⟨old, long, short, count, -⟩ | ⟨new, long, short, count, -⟩
    · simp only [heldIn_filter, long, short, count]
      exact counted k old
    · have none : ∀ p ∈ ps.filter (fun p => !(positions c p).isEmpty), ∀ l ∈ positions c p, l.market ≠ k := by
        intro p m l has eq
        have named := ((sane.2.1 p (are p (held p m).1)).2.2.2 l has).1
        exact new (eq ▸ named)
      simp only [heldIn_zero none, long, short, count]
      exact ⟨rfl, rfl, rfl⟩
  · rcases markets k is with ⟨-, -, -, -, covered⟩ | ⟨-, -, -, -, new⟩
    · exact covered resolved
    · exact absurd resolved new

end Percolator.Core.Proofs.Exact
