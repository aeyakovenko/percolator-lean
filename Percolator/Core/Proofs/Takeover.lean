import Percolator.Core.Impl.Takeover
import Percolator.Core.Proofs.TradeFill

/-! # A takeover settles nothing

The fill books both traders first. If both portfolios are up to date, that changes nothing: no result is left to book,
and a gain that is still unpaid stays unpaid, because the market cannot pay it now. -/
namespace Percolator.Core.Proofs.Takeover

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeBook Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeBook

/-- The market cannot pay the gains it owes. -/
def CannotPay (t : Terms) (p : Pool) : Prop := t.active = false ∨
  p.cash.toNat + min p.insurance.toNat ((backing p).toNat * t.lendBps.toNat / 10000 - p.lent.toNat) < p.owed.toNat

/-- Nothing is left to do for this trader: his result is booked, and he has no gain that could be paid. -/
structure Quiet (t : Terms) (k : UInt64) (p : Pool) (x : Trader) : Prop where
  booked : x.units = 0 ∨ x.entryK = k
  owed : x.unpaid.toNat ≤ p.owed.toNat
  waits : x.unpaid = 0 ∨ CannotPay t p

theorem collect_zero {p p' : Pool} (h : (collect p 0).eval = .ok p') : p' = p := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨i, h1, c, h2, rfl⟩ := h
  have zero : least 0 p.lent = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.zero_min _)
  rw [zero] at h1 h2 ⊢
  rw [(checkedAdd_exact h1).2.1, (checkedAdd_exact h2).2.1]
  simp only [UInt64.sub_zero, UInt64.add_zero]

theorem settle_quiet {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64} (q : Quiet t k p x)
    (h : (settle k p x).eval = .ok (p', x', debt)) : p' = p ∧ x' = { x with entryK := k } ∧ debt = 0 := by
  simp only [settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨won, w, lost, l, owed, o, p3, c, rfl, rfl, rfl⟩ := h
  have none : won = 0 ∧ lost = 0 := by
    have scale : (POS_SCALE * K_SCALE).toNat = 10 ^ 10 := rfl
    have zero : x.units.toNat * (excess k x.entryK).toNat = 0 ∧ x.units.toNat * (excess x.entryK k).toNat = 0 := by
      rcases q.booked with u | e
      · rw [u]
        exact ⟨Nat.zero_mul _, Nat.zero_mul _⟩
      · rw [e, excess_toNat, Nat.sub_self]
        exact ⟨Nat.mul_zero _, Nat.mul_zero _⟩
    have a := shareDown_ok (by decide) w
    have b := shareUp_ok (by decide) l
    rw [zero.1] at a
    rw [zero.2] at b
    exact ⟨UInt64.toNat_inj.mp (by rw [a]; simp), UInt64.toNat_inj.mp (by rw [b, scale]; decide)⟩
  obtain ⟨rfl, rfl⟩ := none
  have z (n : UInt64) : least 0 n = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.zero_min _)
  simp only [z, UInt64.sub_zero, UInt64.add_zero] at o c ⊢
  have e := (checkedSub_exact o).2.1
  rw [UInt64.sub_zero] at e
  subst e
  exact ⟨collect_zero c, by simp⟩

theorem payGains_quiet {t : Terms} {p p' : Pool} {x x' : Trader} (waits : x.unpaid = 0 ∨ CannotPay t p)
    (h : (payGains t p x).eval = .ok (p', x')) : p' = p ∧ x' = x := by
  obtain ⟨limit, funds, paid, h1, h2, h3, -, -, -, h4⟩ := (payGains_iff ..).mp h
  have none : paid = 0 := by
    rw [h3]
    rcases waits with z | off | short
    · rw [z]
      split <;> rfl
    · rw [off]
      rfl
    · rw [(bpsFloor_exact h1).2.1] at h2
      have no : ¬ p.owed ≤ funds := by
        rw [UInt64.le_iff_toNat_le]
        have : BPS_DEN.toNat = 10000 := rfl
        omega
      simp [no]
  subst none
  simp only [Prod.mk.injEq] at h4
  have zero : least 0 p.cash = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.zero_min _)
  obtain ⟨rfl, rfl⟩ := h4
  simp only [pays, zero, UInt64.sub_zero, UInt64.add_zero, and_self]

/-- **Between two portfolios that are up to date a fill settles nothing.** -/
theorem bookBoth_quiet {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (qa : Quiet t kA p a) (qb : Quiet t kB p b) (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) :
    p' = p ∧ a' = { a with entryK := kA } ∧ b' = { b with entryK := kB } ∧ debtA = 0 ∧ debtB = 0 := by
  have one {k : UInt64} {q : Pool} {x y : Trader} {d : UInt64} (quiet : Quiet t k p x)
      (h : (book k p x).eval = .ok (q, y, d)) : q = p ∧ y = { x with entryK := k } ∧ d = 0 := by
    simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨p1, x1, d1⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := settle_quiet quiet h1
    exact ⟨collect_zero h2, rfl, rfl⟩
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := bookBoth_ok h
  obtain ⟨rfl, rfl, rfl⟩ := one qa h1
  obtain ⟨rfl, rfl, rfl⟩ := one qb h2
  obtain ⟨rfl, rfl⟩ := payGains_quiet (x := { a with entryK := kA }) qa.waits h3
  obtain ⟨rfl, rfl⟩ := payGains_quiet (x := { b with entryK := kB }) qb.waits h4
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.Takeover
