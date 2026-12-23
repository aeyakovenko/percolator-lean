import Percolator.Core.Impl.Takeover
import Percolator.Core.Proofs.PortfolioUpToDate

/-! # Cross margin: paid money is shared by all positions

"Covered" means: with all results booked, the free money and all locks together pay all maintenance margins. Then
closing broke positions is refused, a refresh fills every lock, and a takeover is refused. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMargin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Impl.Portfolio
open Percolator.Core.Impl.Settle (most least)
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.Settle

def margins (l : List Position) : Nat := (l.map (·.trader.mm.toNat)).sum

theorem locked_le_margins {l : List Position} (h : ∀ q ∈ l, q.trader.cash.toNat ≤ q.trader.mm.toNat) :
    locked l ≤ margins l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    have a := h q List.mem_cons_self
    have b := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [locked, margins, List.map_cons, List.sum_cons] at b ⊢
    omega

theorem full_of_covered {l : List Position} (h : ∀ q ∈ l, q.trader.cash.toNat ≤ q.trader.mm.toNat)
    (c : margins l ≤ locked l) : ∀ q ∈ l, q.trader.cash = q.trader.mm := by
  induction l with
  | nil => exact fun q hq => absurd hq List.not_mem_nil
  | cons q l ih =>
    have a := h q List.mem_cons_self
    have rest := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have b := locked_le_margins rest
    simp only [locked, margins, List.map_cons, List.sum_cons] at b c ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact UInt64.toNat_inj.mp (by omega)
    · exact ih rest (by omega) x hx

/-- **After a refresh of a covered portfolio every lock is full.** -/
theorem covered_fills_every_lock {free free' : UInt64} {l r : List Position}
    (h : (refreshAll free l).eval = .ok (free', r)) (c : margins r ≤ free'.toNat + locked r) :
    ∀ q ∈ r, q.trader.cash = q.trader.mm := by
  obtain ⟨current, none | full⟩ := refreshAll_upToDate h
  · subst none
    exact full_of_covered (fun q hq => (current q hq).lock) (by simpa using c)
  · exact full

/-- **No position of a covered portfolio is closed as broke.** `s` are the positions with their results booked and
    `w` the free money and the losses that no lock paid. -/
theorem covered_closes_nothing {free : UInt64} {l s : List Position} {w : Purse}
    (booked : (settleAll ⟨free, 0⟩ l).eval = .ok (w, s))
    (c : margins s + debts s ≤ w.free.toNat + locked s) (r : UInt64 × List Position) :
    (closeAll free l).eval ≠ .ok r := by
  intro h
  simp only [closeAll, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨⟨w', s'⟩, h1, _, broke, -⟩ := h
  rw [booked] at h1
  cases h1
  have few := locked_le_margins fun q hq => (settleAll_settled booked q hq).lock
  have sum := settleAll_debts booked
  have z := zero_toNat
  replace broke := of_decide_eq_true broke
  rw [UInt64.lt_iff_toNat_lt] at broke
  dsimp only at *
  omega

/-- **A covered portfolio cannot be taken over**, whatever gains count. The second premise says that no other position
    holds more than its margin, which is so after every refresh, and stays so while margins rise. -/
theorem covered_is_not_taken (p : TradeFill.Purse) (x : TradeFill.Position) (gains : UInt64)
    (c : p.allMm.toNat ≤ p.free.toNat + p.locked.toNat) (one : x.mm.toNat ≤ p.allMm.toNat)
    (part : x.lock.toNat ≤ p.locked.toNat)
    (others : p.locked.toNat - x.lock.toNat ≤ p.allMm.toNat - x.mm.toNat) :
    (Takeover.allowed p x gains).eval ≠ .ok true := by
  intro h
  simp only [Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨all, sum, reach, sum', limit, share, h⟩ := h
  have a := checkedAdd_exact sum
  have b := checkedAdd_exact sum'
  have fifths := (mulDivFloor_exact share).2.2.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, short | low⟩ := h
  all_goals
    simp only [UInt64.lt_iff_toNat_lt] at *
  · have s := add_toNat (a := all) (b := least gains (most - all)) (by
      have := least_toNat gains (most - all)
      have := sub_toNat (a := most) (b := all) (by have := all.toNat_lt; rw [most_toNat]; omega)
      have := most_toNat
      omega)
    omega
  · have s := add_toNat (a := reach) (b := least x.unpaid (most - reach)) (by
      have := least_toNat x.unpaid (most - reach)
      have := sub_toNat (a := most) (b := reach) (by have := reach.toNat_lt; rw [most_toNat]; omega)
      have := most_toNat
      omega)
    have : limit.toNat ≤ x.mm.toNat := by
      rw [fifths]
      simp
      omega
    omega

/-- **Unpaid gains count too:** if paid money and the gains that count cover all margins, a takeover needs a position
    whose own money (lock, its own unpaid gain, free money) is below three fifths of its margin. -/
theorem covered_by_gains_leaves_three_fifths (p : TradeFill.Purse) (x : TradeFill.Position) (gains : UInt64)
    (c : p.allMm.toNat ≤ p.free.toNat + p.locked.toNat + gains.toNat)
    (h : (Takeover.allowed p x gains).eval = .ok true) :
    x.lock.toNat < x.mm.toNat ∧
      (p.free.toNat + x.lock.toNat + x.unpaid.toNat) * 5 < x.mm.toNat * 3 := by
  simp only [Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨all, sum, reach, sum', limit, share, h⟩ := h
  have a := checkedAdd_exact sum
  have b := checkedAdd_exact sum'
  have fifths := (mulDivFloor_exact share).2.2.1
  have mm := x.mm.toNat_lt
  have big := p.allMm.toNat_lt
  have m := most_toNat
  have g := least_toNat gains (most - all)
  have g' := sub_toNat (a := most) (b := all) (by have := all.toNat_lt; omega)
  have u := least_toNat x.unpaid (most - reach)
  have u' := sub_toNat (a := most) (b := reach) (by have := reach.toNat_lt; omega)
  have s := add_toNat (a := all) (b := least gains (most - all)) (by have := all.toNat_lt; omega)
  have t := add_toNat (a := reach) (b := least x.unpaid (most - reach)) (by have := reach.toNat_lt; omega)
  have l : limit.toNat = x.mm.toNat * 3 / 5 := by rw [fifths]; rfl
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨short, no | low⟩ := h
  all_goals
    simp only [UInt64.lt_iff_toNat_lt] at *
  · omega
  · exact ⟨short, by omega⟩

end Percolator.Core.Proofs.CrossMargin
