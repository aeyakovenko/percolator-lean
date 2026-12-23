import Percolator.Core.Audit.Headline
import Percolator.Core.Impl.Takeover
import Percolator.Core.Proofs.PortfolioThen

/-! # The parts of the headline promises that need no new handler

`lockStaysWithUnits_portfolio` is 4c for the refresh and for closing broke positions.
`threeFifthsAddsNothing` is about the takeover's rule; 1a itself is in `CrossMargin.lean`.
The takeover and the new trade are calculations so far; no handler calls them. 4d is in `Margin.lean`. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Headline
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline

/-! ### 1a: the three fifths rule takes nothing that is covered -/

/-- With no free money and no unpaid gain counted, and no other lock above its margin, the whole rule says one thing:
    the position's own lock is short. So the three fifths test adds nothing then, and whoever can be taken over has less
    money than margins. -/
theorem threeFifthsAddsNothing (p : TradeFill.Purse) (x : TradeFill.Position) (b : Bool)
    (run : (Takeover.allowed p x 0).eval = .ok b) (none : p.free = 0)
    (others : p.locked.toNat + x.mm.toNat ≤ p.allMm.toNat + x.lock.toNat) :
    b = decide (x.lock < x.mm) ∧ (b = true → p.free.toNat + p.locked.toNat < p.allMm.toNat) := by
  simp only [Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at run
  obtain ⟨all, sum, _, -, _, -, run⟩ := run
  have money : all = p.locked := by
    apply UInt64.toNat_inj.mp
    have := checkedAdd_exact sum
    rw [none] at this
    simp at this
    omega
  have zero : Percolator.Core.Impl.Settle.least 0 (Percolator.Core.Impl.Settle.most - all) = 0 := by
    apply UInt64.toNat_inj.mp
    rw [Percolator.Core.Proofs.Settle.least_toNat]
    simp
  rw [money] at run zero
  rw [zero, UInt64.add_zero] at run
  have covered : x.lock < x.mm → p.locked < p.allMm := fun short => by
    rw [UInt64.lt_iff_toNat_lt] at short ⊢
    omega
  have rule : b = decide (x.lock < x.mm) := by
    rw [← run]
    by_cases short : x.lock < x.mm
    · simp [short, covered short]
    · simp [short]
  refine ⟨rule, fun yes => ?_⟩
  rw [rule, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at yes
  rw [none]
  simp only [UInt64.toNat_zero, Nat.zero_add]
  omega

/-! ### 4c, for the refresh and for closing -/

theorem lockStaysWithUnits_portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (h : r.Happened) : ∀ l ∈ sided r.c r.portfolio.key, ∀ l' ∈ sided r.after r.portfolio.key,
    l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(booked r.c l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat) l'.cachedMm.toNat ≤
      l'.lockedMm.toNat := by
  intro l hl l' hl' market _
  simp only [sided, List.mem_filter, decide_eq_true_eq] at hl hl'
  obtain ⟨lm, lside⟩ := hl
  obtain ⟨L, A, t⟩ := PortfolioThen.table which h
  obtain ⟨x, xm, -, -, n⟩ := t.back hl'.1
  have isP := PortfolioThen.is_portfolio which h
  have legs := (h.2.2.1 _ isP).2.2.2
  have sameMarket : x.market = l.market := n.id.2.1.trans market
  have same : x = l := PortfolioThen.one_market h isP xm lm (by rw [(legs x xm).2.1, (legs l lm).2.1, sameMarket])
  subst same
  have units : x.rawBasis.toNat ≠ 0 := fun zero =>
    lside ((legs x lm).2.2.2.2.1.mpr (UInt64.toNat_inj.mp (by simpa using zero)))
  rw [← n.id.2.2.2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero units), n.mm, n.lock]
  exact Nat.le_add_right _ _

end Percolator.Core.Proofs.Headline
