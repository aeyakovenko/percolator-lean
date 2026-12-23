import Percolator.Core.Audit.Headline
import Percolator.Core.Impl.Takeover
import Percolator.Core.Proofs.PortfolioThen

/-! # The parts of the headline promises that need no new handler

`marginCoversMoves` is 4d whole. `lockStaysWithUnits_portfolio` is 4c for the refresh and for closing broke positions.
`threeFifthsAddsNothing` is the step of 1a about takeovers.
The takeover and the new trade are calculations so far; no handler calls them. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Headline
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline

/-! ### 4d -/

/-- One more full move, for an upper bound `a + b * m + c * m²` with `m ≤ 1500`. -/
theorem step {x a b c m s : Nat} (small : m ≤ 1500) (hs : s = m * m) (h : x ≤ a + b * m + c * s) :
    x * (10000 + m) ≤ 10000 * a + (a + 10000 * b) * m + (b + 11500 * c) * s := by
  have cube : c * s * m ≤ c * s * 1500 := Nat.mul_le_mul_left _ small
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  have e : (a + b * m + c * s) * (10000 + m) = 10000 * a + (a + 10000 * b) * m + (b + 10000 * c) * s + c * s * m := by
    subst hs
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  rw [e, Nat.add_mul b (11500 * c), Nat.add_mul b (10000 * c)]
  have : 11500 * c * s = 10000 * c * s + c * s * 1500 := by
    rw [show c * s * 1500 = 1500 * c * s by rw [Nat.mul_comm, Nat.mul_assoc], ← Nat.add_mul, ← Nat.add_mul]
  omega

theorem marginCoversMoves : MarginCoversMoves := by
  intro move mm liq small swing rule
  have s : swing ≤ mm := by omega
  have ceil : move * move * 12 ≤ 10000 * ((move * move * 12 + 9999) / 10000) := by omega
  have one : 10000 + move ≤ 10000 + 1 * move + 0 * (move * move) := by omega
  have two := step small rfl one
  have three := step small rfl two
  have four := step small rfl three
  have five := step small rfl four
  have p3 : (10000 + move) ^ 3 = (10000 + move) * (10000 + move) * (10000 + move) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have p5 : (10000 + move) ^ 5 =
      (10000 + move) * (10000 + move) * (10000 + move) * (10000 + move) * (10000 + move) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have q : (10000 : Nat) ^ 4 = 10000000000000000 := by decide
  have q2 : (10000 : Nat) ^ 2 = 100000000 := by decide
  rw [p3, p5, q, q2]
  simp only [swing] at s
  generalize move * move = sq at *
  omega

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
