import Percolator.Core.Proofs.TradeSentences

/-!
# Sentence 11 of the trade, from `Done`: nothing else changes, and `Sane` is true again
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool Settle.Trader TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)
open Percolator.Core.Proofs.TradeEffects (hasUnits)

/-! ### The market's money -/

/-- What a booking leaves of the lent insurance: nothing is made or lost between insurance and loan, a loan exists only
    while the pool is empty, and the loan does not grow. -/
structure Kept11 (p p' : Impl.Settle.Pool) : Prop where
  total : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat
  empty : (p.cash = 0 ∨ p.lent = 0) → (p'.cash = 0 ∨ p'.lent = 0)

theorem Kept11.trans {p q r : Impl.Settle.Pool} (a : Kept11 p q) (b : Kept11 q r) : Kept11 p r :=
  ⟨b.total.trans a.total, fun h => b.empty (a.empty h)⟩

private theorem zero_of {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h

theorem collect_kept {p p' : Impl.Settle.Pool} {money : UInt64} (h : (Impl.Settle.collect p money).eval = .ok p') :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.Settle.collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨insurance, h1, cash, h2, rfl⟩ := h
  have e1 := (checkedAdd_exact h1).2.2
  have e2 := (checkedAdd_exact h2).2.2
  have least_ := Proofs.Settle.least_toNat money p.lent
  have s1 := Proofs.Settle.sub_toNat (a := p.lent) (b := Impl.Settle.least money p.lent) (by omega)
  have s2 := Proofs.Settle.sub_toNat (a := money) (b := Impl.Settle.least money p.lent) (by omega)
  refine ⟨⟨by dsimp only; omega, fun empty => ?_⟩, by dsimp only; omega⟩
  dsimp only
  by_cases all : money.toNat ≤ p.lent.toNat
  · rcases empty with z | z
    · refine .inl (zero_of ?_)
      have : p.cash.toNat = 0 := by rw [z]; rfl
      omega
    · refine .inr (zero_of ?_)
      have : p.lent.toNat = 0 := by rw [z]; rfl
      omega
  · exact .inr (zero_of (by omega))

theorem book_kept {k : UInt64} {p p' : Impl.Settle.Pool} {x x' : Impl.Settle.Trader} {debt : UInt64}
    (h : (Impl.TradeBook.book k p x).eval = .ok (p', x', debt)) :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  simp only [Impl.Settle.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h1
  obtain ⟨_, -, _, -, owed, -, q, h3, h1⟩ := h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, -, -⟩ := h1
  have a := collect_kept h3
  have b := collect_kept h2
  have a' : Kept11 p q := ⟨a.1.total, a.1.empty⟩
  exact ⟨a'.trans b.1, Nat.le_trans b.2 a.2⟩

/-- Paying gains: insurance may be lent, up to the market's share of all insurance. -/
theorem payGains_kept {t : Impl.Settle.Terms} {p : Impl.Settle.Pool} {x : Impl.Settle.Trader}
    {r : Impl.Settle.Pool × Impl.Settle.Trader} (h : (Impl.Settle.payGains t p x).eval = .ok r) :
    Kept11 p r.1 ∧ r.1.lent.toNat ≤
      max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, -, l7⟩ := (Proofs.TradeBook.payGains_iff ..).mp h
  subst l7
  have share := (bpsFloor_exact l1).2.1
  have back := Proofs.TradeBook.backing_toNat p
  have most : limit.toNat ≤ (p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000 := by
    rw [share]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have covered : paid.toNat ≤ funds.toNat := by
    by_cases can : (t.active && decide (p.owed ≤ funds)) = true
    · have c := can
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
      omega
    · rw [ite_eq_right can] at l3
      rw [l3]
      exact Nat.zero_le _
  have least_ := Proofs.Settle.least_toNat paid p.cash
  have s1 := Proofs.Settle.sub_toNat (a := paid) (b := Impl.Settle.least paid p.cash) (by omega)
  have s2 := Proofs.Settle.sub_toNat (a := p.cash) (b := Impl.Settle.least paid p.cash) (by omega)
  have s3 := Proofs.Settle.sub_toNat (a := p.insurance) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  have bound := p.insurance.toNat_lt
  have bound2 := p.lent.toNat_lt
  have lim := limit.toNat_lt
  have s4 := Proofs.Settle.add_toNat (a := p.lent) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  unfold Proofs.TradeBook.pays
  refine ⟨⟨by dsimp only; omega, fun empty => ?_⟩, by dsimp only; omega⟩
  dsimp only
  by_cases all : paid.toNat ≤ p.cash.toNat
  · rcases empty with z | z
    · refine .inl (zero_of ?_)
      have : p.cash.toNat = 0 := by rw [z]; rfl
      omega
    · refine .inr (zero_of ?_)
      have : p.lent.toNat = 0 := by rw [z]; rfl
      omega
  · exact .inl (zero_of (by omega))

theorem bookBoth_kept {t : Impl.Settle.Terms} {kA kB : UInt64} {p p' : Impl.Settle.Pool}
    {a b a' b' : Impl.Settle.Trader} {dA dB : UInt64}
    (h : (Impl.TradeBook.bookBoth t kA kB p a b).eval = .ok (p', a', b', dA, dB)) :
    Kept11 p p' ∧ p'.lent.toNat ≤
      max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  simp only [Impl.TradeBook.bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, d1⟩, h1, ⟨p2, b1, d2⟩, h2, ⟨p3, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have x := book_kept h1
  have y := book_kept h2
  simp only [Impl.TradeBook.payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
  obtain ⟨gains, -, ⟨q, z⟩, h4, _, -, _, -, h3⟩ := h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, -⟩ := h3
  have c := payGains_kept h4
  have before := x.1.trans y.1
  refine ⟨before.trans c.1, ?_⟩
  have total := before.total
  have le := c.2
  dsimp only at le
  rw [total] at le
  have l1 := x.2
  have l2 := y.2
  have l0 : p2.lent.toNat ≤ p.lent.toNat := Nat.le_trans l2 l1
  exact Nat.le_trans le (Nat.max_le.mpr ⟨Nat.le_trans l0 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

/-! ### The contracts of the two sides -/

/-- A move never splits a contract into more units than before. -/
theorem move_share {s s' : Impl.Settle.Side} {had held removes adds taken added : UInt64}
    (cut : s.contracts ≤ s.units) (hadLe : had ≤ s.units)
    (heldIs : held.toNat = Proofs.TradeSides.worth s.units.toNat s.contracts.toNat had.toNat)
    (le : removes ≤ held) (h : (Impl.TradeSides.move s had held removes adds).eval = .ok (s', taken, added))
    (kept : ShareKept s.contracts.toNat s.units.toNat) : ShareKept s'.contracts.toNat s'.units.toNat := by
  have moved := Proofs.TradeSides.move_ok cut hadLe heldIs le h
  have cs := moved.contracts
  have us := moved.units
  have en := moved.enough
  have c' := UInt64.le_iff_toNat_le.mp cut
  have r' := UInt64.le_iff_toNat_le.mp le
  have h' := UInt64.le_iff_toNat_le.mp hadLe
  unfold ShareKept UNITS_PER_CONTRACT at kept ⊢
  by_cases full : s.contracts = s.units
  · have u := (moved.uncut full).1
    have := congrArg UInt64.toNat u
    omega
  have lt : s.contracts.toNat < s.units.toNat :=
    Nat.lt_of_le_of_ne c' fun e => full (UInt64.toNat_inj.mp e)
  have heldC : held.toNat ≤ s.contracts.toNat := by
    rw [heldIs, Proofs.TradeSides.worth, ite_eq_right (by omega)]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h')
  simp only [Impl.TradeSides.move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    Scalar.eval_ite] at h
  obtain ⟨a, ha, t, ht, contracts, -, units, -, -, -, h⟩ := h
  have pair := Prod.mk.inj (Prod.mk.inj h).2
  rw [pair.2] at ha
  rw [pair.1] at ht
  by_cases zero : s.contracts.toNat = 0
  · have none : adds.toNat = 0 := by
      refine Classical.byContradiction fun no => ?_
      have d : decide (adds = 0 ∨ s.units = s.contracts) = false :=
        decide_eq_false fun x => x.elim (fun e => no (by rw [e]; rfl)) fun e => full e.symm
      rw [d] at ha
      have := (mulDivFloor_exact ha).1
      omega
    exact .inl (by omega)
  have floor : added.toNat * s.contracts.toNat ≤ adds.toNat * s.units.toNat := by
    by_cases d : adds = 0 ∨ s.units = s.contracts
    · rw [decide_eq_true d] at ha
      have e : adds = added := Except.ok.inj ha
      rcases d with d | d
      · have z : added.toNat = 0 := by rw [← e, d]; rfl
        rw [z, Nat.zero_mul]
        exact Nat.zero_le _
      · exact absurd d.symm full
    · rw [decide_eq_false d] at ha
      obtain ⟨-, -, -, q, -⟩ := mulDivFloor_exact ha
      exact q
  have ceil : removes.toNat * s.units.toNat ≤ taken.toNat * s.contracts.toNat := by
    by_cases d : removes = held
    · rw [decide_eq_true d] at ht
      have e : had = taken := Except.ok.inj ht
      have q : removes.toNat = had.toNat * s.contracts.toNat / s.units.toNat := by
        rw [d, heldIs, Proofs.TradeSides.worth, ite_eq_right (by omega)]
      rw [q, ← e]
      exact Nat.div_mul_le_self _ _
    · rw [decide_eq_false d] at ht
      obtain ⟨-, -, -, q, -⟩ := mulDivCeil_exact ht
      exact q
  have key : s'.units.toNat * s.contracts.toNat ≤ s.units.toNat * s'.contracts.toNat := by
    have m1 := congrArg (· * s.contracts.toNat) us
    have m2 := congrArg (s.units.toNat * ·) cs
    rw [Nat.add_mul, Nat.add_mul] at m1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm s.units.toNat removes.toNat,
      Nat.mul_comm s.units.toNat adds.toNat] at m2
    omega
  refine .inr (Nat.le_of_mul_le_mul_right (c := s.contracts.toNat) ?_ (by omega))
  have := Nat.mul_le_mul_right s'.contracts.toNat (kept.resolve_left zero)
  calc s'.units.toNat * s.contracts.toNat ≤ s.units.toNat * s'.contracts.toNat := key
    _ ≤ 1000 * s.contracts.toNat * s'.contracts.toNat := this
    _ = 1000 * s'.contracts.toNat * s.contracts.toNat := by grind

end Percolator.Core.Proofs.TradeDone
