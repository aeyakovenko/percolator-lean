import Percolator.Core.Proofs.TradeBook

/-! # Booking never lowers what a market can pay

Unpaid gains count towards initial margins in the share that the market has money for. A trade is promised to work by
the numbers of the market before it; this is why that is safe: the booking either pays both gains into the traders' cash,
or it pays none and the market can pay at least as much as before. -/
namespace Percolator.Core.Proofs.CreditSafe

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeBook
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeBook

/-- What the pool can pay winners: the money that losers paid, and insurance that it may still lend. -/
def fundsNat (t : Terms) (p : Pool) : Nat := p.cash.toNat + min p.insurance.toNat
  (min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 - p.lent.toNat)

theorem collect_funds {t : Terms} {p p' : Pool} {money : UInt64} (h : (collect p money).eval = .ok p') :
    fundsNat t p ≤ fundsNat t p' := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨ins, h1, cash, h2, rfl⟩ := h
  obtain ⟨-, -, i⟩ := checkedAdd_exact h1
  obtain ⟨-, -, e2⟩ := checkedAdd_exact h2
  have m := least_toNat money p.lent
  have s := sub_toNat (a := money) (b := least money p.lent) (by omega)
  have l := sub_toNat (a := p.lent) (b := least money p.lent) (by omega)
  have c : p.cash.toNat ≤ cash.toNat := by omega
  have total : ins.toNat + (p.lent - least money p.lent).toNat = p.insurance.toNat + p.lent.toNat := by omega
  unfold fundsNat
  dsimp only
  rw [total]
  generalize min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 = cap
  omega

theorem book_funds {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) : fundsNat t p ≤ fundsNat t p' := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, -, -, -, h4, -, -⟩ := settle_split h1
  exact Nat.le_trans (collect_funds (p := { p with owed }) h4) (collect_funds h2)

/-- Both gains are paid into the cash, or the pool and both traders stay as they are. -/
theorem payBoth_cases {t : Terms} {p p' : Pool} {a b a' b' : Trader}
    (h : (payBoth t p a b).eval = .ok (p', a', b')) :
    (a'.unpaid = 0 ∧ b'.unpaid = 0 ∧ a'.cash.toNat = a.cash.toNat + a.unpaid.toNat ∧
      b'.cash.toNat = b.cash.toNat + b.unpaid.toNat) ∨ (a' = a ∧ b' = b ∧ fundsNat t p ≤ fundsNat t p') := by
  simp only [payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨gains, h1, ⟨q, x⟩, h2, cashA, h3, cashB, h4, h⟩ := h
  obtain ⟨limit, funds, paid, -, -, l3, -, -, l6, l7⟩ := (payGains_iff ..).mp h2
  simp only [Prod.mk.injEq] at h l7
  obtain ⟨rfl, rfl⟩ := l7
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨c1, eg, g⟩ := checkedAdd_exact h1
  obtain ⟨c3, e3, -⟩ := checkedAdd_exact h3
  obtain ⟨c4, e4, -⟩ := checkedAdd_exact h4
  dsimp only at l3 c3 e3 c4 e4 ⊢
  rw [UInt64.zero_add] at *
  subst e3 e4
  split at l3
  · subst l3
    have toA : least a.unpaid paid = a.unpaid := UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
    have toB : paid - a.unpaid = b.unpaid := UInt64.toNat_inj.mp (by rw [sub_toNat (by omega)]; omega)
    rw [toA] at c3 c4 ⊢
    rw [toB] at c4 ⊢
    exact .inl ⟨UInt64.sub_self _, UInt64.sub_self _, add_toNat c3, add_toNat c4⟩
  · subst l3
    have none : least a.unpaid 0 = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.min_zero _)
    rw [none, UInt64.sub_zero]
    refine .inr ⟨by simp, by simp, ?_⟩
    have l := least_toNat 0 p.cash
    have z : least 0 p.cash = 0 := least_zero _
    simp [fundsNat, pays, z]

/-- The whole booking. `a₁` and `b₁` are the two traders settled but not paid. -/
theorem bookBoth_credit {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) : ∃ p1 p2 a1 b1,
    (book kA p a).eval = .ok (p1, a1, debtA) ∧ (book kB p1 b).eval = .ok (p2, b1, debtB) ∧
    ((a'.unpaid = 0 ∧ b'.unpaid = 0 ∧ a'.cash.toNat = a1.cash.toNat + a1.unpaid.toNat ∧
      b'.cash.toNat = b1.cash.toNat + b1.unpaid.toNat) ∨ (a' = a1 ∧ b' = b1 ∧ fundsNat t p ≤ fundsNat t p')) := by
  simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, dA⟩, h1, ⟨p2, b1, dB⟩, h2, ⟨p3, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨p1, p2, a1, b1, h1, h2, ?_⟩
  rcases payBoth_cases h3 with paid | ⟨ea, eb, more⟩
  · exact .inl paid
  · exact .inr ⟨ea, eb, Nat.le_trans (book_funds h1) (Nat.le_trans (book_funds h2) more)⟩

end Percolator.Core.Proofs.CreditSafe
