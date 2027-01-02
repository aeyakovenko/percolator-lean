import Percolator.Core.Proofs.TradeFill
import Percolator.Core.Proofs.TradeSides

/-! # When the parts of a fill succeed

Every part refuses on overflow. Here are the conditions under which none does. They follow from `Sane` and
    `VaultCovers`. -/
namespace Percolator.Core.Proofs.TradeWorks

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Proofs.Settle
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Impl.TradeBook (payBoth bookBoth)
open Percolator.Core.Proofs.TradeBook (backing backing_toNat payGains_iff)
open Percolator.Core.Impl.TradeSides (move)

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem add_works {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) (err : UInt64) :
    (checkedAdd a b err).eval = .ok (a + b) := (checkedAdd_eval_ok_iff ..).mpr ⟨h, rfl, add_toNat h⟩

theorem sub_works {a b : UInt64} (h : b.toNat ≤ a.toNat) (err : UInt64) :
    (checkedSub a b err).eval = .ok (a - b) := (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, sub_toNat h⟩

theorem floor_works {a b d : UInt64} (hd : 0 < d.toNat) (h : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q, (mulDivFloor a b d).eval = .ok q :=
  ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨hd, h, rfl, ofNat_toNat h⟩⟩

theorem ceil_works {a b d : UInt64} (hd : 0 < d.toNat) (h : ceilDiv (a.toNat * b.toNat) d.toNat < 2 ^ 64) :
    ∃ q, (mulDivCeil a b d).eval = .ok q := by
  rw [Proofs.Settle.ceilDiv_eq] at h
  exact ⟨_, (mulDivCeil_eval_ok_iff ..).mpr ⟨hd, h, rfl, ofNat_toNat h⟩⟩

theorem shareDown_works (a b : UInt64) {d : UInt64} (hd : 0 < d.toNat) : ∃ q, (shareDown a b d).eval = .ok q := by
  rw [shareDown, Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · rename_i hc
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, mulHi64_toNat, Nat.not_le] at hc
    refine floor_works hd ?_
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (2 ^ 64)]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hc

theorem shareUp_works (a b : UInt64) {d : UInt64} (hd : 0 < d.toNat) : ∃ q, (shareUp a b d).eval = .ok q := by
  obtain ⟨q, h⟩ := shareDown_works a b hd
  simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, q, h, rfl⟩

/-- What booking takes from a trader: the loss that his unpaid gains do not cover. -/
def lossOf (k : UInt64) (p : Pool) (x : Trader) : Nat := (-((x.unpaid.toNat : Int) + booked k p x)).toNat

/-- It does not depend on the cash, nor on what the market owes. -/
theorem loss_any (k : UInt64) (p p' : Pool) (x : Trader) (cash : UInt64) :
    lossOf k p x = lossOf k p' { x with cash } := by
  have := p.owed.toNat_lt
  have := p'.owed.toNat_lt
  have := x.unpaid.toNat_lt
  unfold lossOf booked accrued
  dsimp only
  omega

/-- The change of the index per written contract is computed also with no factor at all. -/
private theorem down_works (a b d : UInt64) : ∃ q, (shareDown a b d).eval = .ok q := by
  rcases Nat.eq_zero_or_pos d.toNat with zero | pos
  · rw [shareDown, Scalar.eval_ite, decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))]
    exact ⟨_, rfl⟩
  · exact shareDown_works a b pos

private theorem up_works (a b d : UInt64) : ∃ q, (shareUp a b d).eval = .ok q := by
  obtain ⟨q, h⟩ := down_works a b d
  simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, q, h, rfl⟩

/-- Settling always works. -/
theorem settle_works {k : UInt64} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat < 2 ^ 64) :
    ∃ p' x' debt, (settle k p x).eval = .ok (p', x', debt) := by
  have hd : 0 < (POS_SCALE * K_SCALE * PARTS).toNat := by decide
  obtain ⟨up, h0⟩ := down_works (excess k x.entryK) FACTOR_ONE x.factor
  obtain ⟨down, h0'⟩ := up_works (excess x.entryK k) FACTOR_ONE x.factor
  obtain ⟨won, h1⟩ := shareDown_works x.qty up hd
  obtain ⟨low, h2⟩ := shareUp_works x.qty down hd
  simp only [settle, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  obtain ⟨lost, lostIs⟩ : ∃ lost, lost = if down = most then (if x.qty = 0 then 0 else most) else low := ⟨_, rfl⟩
  have b1 := p.owed.toNat_lt
  have g1 := greatest_toNat p.owed x.unpaid
  have r1 := sub_toNat (a := most) (b := greatest p.owed x.unpaid) (by
    rw [most_toNat]
    have := (greatest p.owed x.unpaid).toNat_lt
    omega)
  rw [most_toNat] at r1
  have w1 := least_toNat won (most - greatest p.owed x.unpaid)
  generalize hg : least won (most - greatest p.owed x.unpaid) = got at *
  have a1 := add_toNat (a := x.unpaid) (b := got) (by omega)
  have a2 := add_toNat (a := p.owed) (b := got) (by omega)
  have m1 := least_toNat lost (x.unpaid + got)
  have m2 := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  have m3 := least_toNat (least (lost - least lost (x.unpaid + got)) x.cash) p.lent
  have s6 := sub_toNat (a := least (lost - least lost (x.unpaid + got)) x.cash)
    (b := least (least (lost - least lost (x.unpaid + got)) x.cash) p.lent) (by omega)
  have e3 := sub_works (a := p.owed + got) (b := least lost (x.unpaid + got)) (by omega)
  have e4 := add_works (a := p.crossMarginBuffer)
    (b := least (least (lost - least lost (x.unpaid + got)) x.cash) p.lent) (by omega)
  have e5 := add_works (a := p.cash) (b := least (lost - least lost (x.unpaid + got)) x.cash -
    least (least (lost - least lost (x.unpaid + got)) x.cash) p.lent) (by omega)
  subst hg lostIs
  exact ⟨_, _, _, up, h0, down, h0', won, h1, low, h2, _, e3 _, _, ⟨_, e4 _, _, e5 _, rfl⟩, rfl, rfl, rfl⟩

/-- Booking always works, if there is so much money. It takes the loss from the lock, and the rest is the debt. -/
theorem book_works {k : UInt64} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (written : Written x.qty x.factor)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat + (lossOf k p x - x.cash.toNat) < 2 ^ 64) :
    ∃ p' x' debt, (TradeBook.book k p x).eval = .ok (p', x', debt) ∧ debt.toNat = lossOf k p x - x.cash.toNat ∧
      x.cash.toNat ≤ x'.cash.toNat + lossOf k p x ∧
      p'.crossMarginBuffer.toNat + p'.cash.toNat + x'.cash.toNat =
        p.crossMarginBuffer.toNat + p.cash.toNat + x.cash.toNat + debt.toNat ∧
      p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  obtain ⟨p1, x1, debt, h⟩ := settle_works (k := k) owed (by omega)
  obtain ⟨m, -, broke⟩ := settle_ok 0 0 written h
  have w := m.worth
  have c := m.claims
  have e := m.money
  have o := m.owed
  unfold Settle.worth at w
  have eD : debt.toNat = lossOf k p x - x.cash.toNat := by
    unfold lossOf
    by_cases c : 0 < debt.toNat
    · obtain ⟨c1, c2⟩ := broke c
      omega
    · omega
  have m3 := least_toNat debt p1.lent
  have s6 := sub_toNat (a := debt) (b := least debt p1.lent) (by omega)
  have e4 := add_works (a := p1.crossMarginBuffer) (b := least debt p1.lent) (by omega)
  have e5 := add_works (a := p1.cash) (b := debt - least debt p1.lent) (by omega)
  have a4 := add_toNat (a := p1.crossMarginBuffer) (b := least debt p1.lent) (by omega)
  have a5 := add_toNat (a := p1.cash) (b := debt - least debt p1.lent) (by omega)
  obtain ⟨p2, g, q1, q2, q3⟩ : ∃ p2, (TradeBook.book k p x).eval = .ok (p2, x1, debt) ∧
      p2.crossMarginBuffer = p1.crossMarginBuffer + least debt p1.lent ∧
          p2.cash = p1.cash + (debt - least debt p1.lent) ∧
      p2.owed = p1.owed := by
    simp only [TradeBook.book, collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, ⟨_, h, _, ⟨_, e4 _, _, e5 _, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨p2, x1, debt, g, eD, ?_, ?_, ?_⟩
  · unfold lossOf
    omega
  · rw [q1, q2]
    omega
  · rw [q3]
    exact o

/-- Paying both gains, or none, always works. -/
theorem payBoth_works {t : Terms} {p : Pool} {a b : Trader} (bps : t.lendBps.toNat ≤ 10000)
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + a.cash.toNat + b.cash.toNat < 2 ^ 64) :
    ∃ r, (payBoth t p a b).eval = .ok r := by
  have b1 := p.owed.toNat_lt
  have sum := add_toNat (a := a.unpaid) (b := b.unpaid) (by omega)
  have lim : (excess (backing p) t.newMoney).toNat * t.lendBps.toNat / 10000 < 2 ^ 64 := by
    have := (excess (backing p) t.newMoney).toNat_lt
    have := Nat.mul_le_mul_left (excess (backing p) t.newMoney).toNat bps
    omega
  have hl := (bpsFloor_eval_ok_iff (excess (backing p) t.newMoney) t.lendBps _).mpr ⟨lim, rfl, ofNat_toNat lim⟩
  generalize UInt64.ofNat ((excess (backing p) t.newMoney).toNat * t.lendBps.toNat / 10000) = limit at *
  have hf := ofNat_toNat (n := p.cash.toNat + min p.crossMarginBuffer.toNat (limit.toNat - p.lent.toNat)) (by omega)
  generalize UInt64.ofNat (p.cash.toNat + min p.crossMarginBuffer.toNat (limit.toNat - p.lent.toNat)) = funds at *
  have paid : ∀ paid, paid = (if t.active && p.owed ≤ funds then a.unpaid + b.unpaid else 0) →
      paid.toNat ≤ p.cash.toNat + p.crossMarginBuffer.toNat ∧ paid.toNat ≤ p.owed.toNat := by
    rintro _ rfl
    split
    · rename_i c
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
      omega
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨l1, l2⟩ := paid _ rfl
  simp only [payBoth, Scalar.eval_ok_bind]
  have z : (0 : UInt64).toNat = 0 := rfl
  generalize hq : (if t.active && p.owed ≤ funds then a.unpaid + b.unpaid else 0) = q at *
  have m1 := least_toNat a.unpaid (0 + q)
  rw [UInt64.zero_add] at m1
  have s1 := sub_toNat (a := q) (b := least a.unpaid q) (by omega)
  have g := (payGains_iff t p ⟨0, 0, 0, 0, a.unpaid + b.unpaid, 0, 0⟩ _).mpr
    ⟨limit, funds, q, hl, hf, by rw [payable_full]; exact hq.symm, by omega, l2, by dsimp only; omega, rfl⟩
  have e1 := add_works (a := a.cash) (b := least a.unpaid (0 + q)) (by rw [UInt64.zero_add]; omega)
  have e2 := add_works (a := b.cash) (b := 0 + q - least a.unpaid (0 + q)) (by rw [UInt64.zero_add]; omega)
  exact ⟨_, _, add_works (a := a.unpaid) (b := b.unpaid) (by omega) _, _, g, _, e1 _, _, e2 _, rfl⟩

/-- Both margins of a position fit, if its side is within the limits of the program: at most 10^11 dollars. -/
theorem setMargins_works {t : Terms} {s : Side} {x : Trader} (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000)
    (minimum : t.minMargin.toNat ≤ 10 ^ 17) (oi : s.contracts.toNat ≤ 10 ^ 13)
    (value : s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) (written : Written x.qty x.factor)
    (hx : contractsNat s x.qty x.factor ≤ s.contracts.toNat) :
    ∃ x', (setMargins t s x).eval = .ok x' ∧ x'.mm.toNat ≤ 2 ^ 57 ∧ x'.im.toNat ≤ 2 ^ 57 := by
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have e4 : BPS_DEN.toNat = 10000 := rfl
  have eP : PARTS.toNat = 1000000 := rfl
  obtain ⟨n, hn⟩ : ∃ n, (contractsOf s x.qty x.factor).eval = .ok n := by
    unfold contractsOf
    rw [Scalar.eval_ite]
    split
    · exact ⟨_, rfl⟩
    rename_i c
    rw [decide_eq_true_eq] at c
    have pos : 0 < x.factor.toNat := written.resolve_left c
    have whole : ∃ parts, (Scalar.ite (s.factor = x.factor) (Scalar.pure x.qty)
        (mulDivCeil x.qty s.factor x.factor)).eval = .ok parts := by
      rw [Scalar.eval_ite]
      split
      · exact ⟨_, rfl⟩
      · refine ceil_works pos (Nat.lt_of_le_of_lt (m := 10 ^ 19) ?_ (by decide))
        unfold contractsNat at hx
        rw [eP, ← Proofs.Settle.ceilDiv_ceilDiv _ _ _ pos (by decide)] at hx
        have := Nat.le_trans hx oi
        generalize ceilDiv (x.qty.toNat * s.factor.toNat) x.factor.toNat = w at this ⊢
        rw [Proofs.Settle.ceilDiv_eq] at this
        omega
    obtain ⟨parts, hp⟩ := whole
    have one : (1 : UInt64).toNat = 1 := rfl
    obtain ⟨r, hr⟩ := ceil_works (a := parts) (b := 1) (d := PARTS) (by decide) (by
      rw [one, Nat.mul_one, eP, Proofs.Settle.ceilDiv_eq]
      have := parts.toNat_lt
      omega)
    exact ⟨r, by simp only [Scalar.eval_ok_bind]; exact ⟨parts, hp, hr⟩⟩
  have en := contractsOf_ok written hn
  have v : ceilDiv (n.toNat * t.mark.toNat) 1000000 ≤ 10 ^ 17 := by
    have := Nat.mul_le_mul_right t.mark.toNat (Nat.le_trans (Nat.le_of_eq en) hx)
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have margin (bps : UInt64) (hb : bps.toNat ≤ 10000) : ∃ m, (marginFor t x.qty n bps).eval = .ok m ∧
      m.toNat ≤ 2 ^ 57 := by
    have sh : ceilDiv (ceilDiv (n.toNat * t.mark.toNat) 1000000 * bps.toNat) 10000 ≤ 10 ^ 17 := by
      have := Nat.mul_le_mul v hb
      generalize ceilDiv (n.toNat * t.mark.toNat) 1000000 * bps.toNat = w at *
      simp only [Proofs.Settle.ceilDiv_eq]
      omega
    obtain ⟨w, h1⟩ := ceil_works (a := n) (b := t.mark) (d := POS_SCALE) (by decide) (by rw [e6]; omega)
    have ew := (mulDivCeil_exact h1).2.2.1
    rw [e6] at ew
    obtain ⟨r, h2⟩ := ceil_works (a := w) (b := bps) (d := LeanSVM.Verify.BPS_SCALE) (by decide) (by
      rw [scale, e4, ew, ← Proofs.Settle.ceilDiv_eq]
      exact Nat.lt_of_le_of_lt sh (by decide))
    have h3 : (shareOfValue t.mark n bps).eval = .ok r := by
      simp only [shareOfValue, Scalar.eval_ok_bind]
      exact ⟨w, h1, h2⟩
    have er := shareOfValue_ok h3
    rw [e6, e4] at er
    simp only [marginFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    refine ⟨_, ⟨r, h3, rfl⟩, ?_⟩
    split
    · exact Nat.zero_le _
    · rw [greatest_toNat]
      omega
  obtain ⟨mm, h1, b1⟩ := margin _ bps.1
  obtain ⟨im, h2, b2⟩ := margin _ bps.2
  simp only [setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, ⟨n, hn, mm, h1, im, h2, rfl⟩, b1, b2⟩

/-- A position that the side's count has room for: what is written as `qty` at `factor` is, at the side's factor, at
    most the side's contracts. `Sane` says it of every position. -/
def Within (s : Side) (qty factor : UInt64) : Prop :=
  qty = 0 ∨ (0 < factor.toNat ∧ qty.toNat * s.factor.toNat ≤ s.contracts.toNat * (factor.toNat * PARTS.toNat))

theorem Within.written {s : Side} {qty factor : UInt64} (h : Within s qty factor) : Written qty factor :=
  h.imp_right And.left

/-- Nobody holds more contracts than the side has. -/
theorem move_few {s : Side} {qty factor held : UInt64} (fit : Within s qty factor)
    (hHeld : (contractsDown s.factor qty factor).eval = .ok held) : held.toNat ≤ s.contracts.toNat := by
  rw [contractsDown_ok fit.written hHeld]
  rcases fit with rfl | ⟨-, fit⟩
  · simp
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (factor.toNat * PARTS.toNat)]; exact fit)

/-- What `partsAt` gives for a position within the side's count: at most the count, in millionths. -/
private theorem parts_works {s : Side} {qty factor : UInt64} (oi : s.contracts.toNat ≤ 10 ^ 13)
    (fit : Within s qty factor) :
    ∃ parts, (partsAt s.factor qty factor).eval = .ok parts ∧ parts.toNat ≤ s.contracts.toNat * PARTS.toNat := by
  have eP : PARTS.toNat = 1000000 := rfl
  have g := greatest_toNat factor 1
  have o : (1 : UInt64).toNat = 1 := rfl
  have le : qty.toNat * s.factor.toNat / (greatest factor 1).toNat ≤ s.contracts.toNat * PARTS.toNat := by
    rcases fit with rfl | ⟨pos, fit⟩
    · simp
    · rw [g, o, show max factor.toNat 1 = factor.toNat by omega]
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_left_comm]
      exact fit
  obtain ⟨parts, h⟩ := floor_works (a := qty) (b := s.factor) (d := greatest factor 1) (by omega)
    (Nat.lt_of_le_of_lt le (by rw [eP]; omega))
  exact ⟨parts, h, by rw [(mulDivFloor_exact h).2.2.1]; exact le⟩

/-- Taking contracts off a side always works. -/
theorem move_works {s : Side} {xQty xFactor held removes yQty yFactor : UInt64} (oi : s.contracts.toNat ≤ 10 ^ 13)
    (hx : Within s xQty xFactor) (hy : Within s yQty yFactor)
    (hHeld : (contractsDown s.factor xQty xFactor).eval = .ok held) (hr : removes ≤ held) :
    ∃ s' x y, (move s xQty xFactor held removes yQty yFactor 0).eval = .ok (s', x, y) := by
  have eP : PARTS.toNat = 1000000 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  have few := move_few hx hHeld
  rw [UInt64.le_iff_toNat_le] at hr
  obtain ⟨xParts, h1, -⟩ := parts_works oi hx
  obtain ⟨yParts, h2, b2⟩ := parts_works oi hy
  have eHeld : held.toNat = xParts.toNat / PARTS.toNat := by
    simp only [contractsDown, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at hHeld
    obtain ⟨parts, h, rfl⟩ := hHeld
    rw [show parts = xParts from Except.ok.inj (h.symm.trans h1), UInt64.toNat_div]
  have bc := s.contracts.toNat_lt
  have fitsOff : removes.toNat * PARTS.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show removes.toNat ≤ 10 ^ 13 by omega) (Nat.le_of_eq eP)) (by decide)
  have fitsOn : (0 : UInt64).toNat * PARTS.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_eq z) (Nat.le_of_eq eP)) (by decide)
  obtain ⟨off, h3⟩ : ∃ off, (checkedMul removes PARTS).eval = .ok off :=
    ⟨_, (checkedMul_eval_ok_iff ..).mpr ⟨fitsOff, rfl, ofNat_toNat fitsOff⟩⟩
  have eOff := (checkedMul_exact h3).2.2
  obtain ⟨x, h4⟩ : ∃ x, (Scalar.ite (removes = held) (Scalar.pure 0) (checkedSub xParts off)).eval = .ok x := by
    rw [Scalar.eval_ite]
    split
    · exact ⟨0, rfl⟩
    · refine ⟨_, sub_works ?_ _⟩
      have := Nat.div_mul_le_self xParts.toNat PARTS.toNat
      have := Nat.mul_le_mul_right PARTS.toNat hr
      rw [eHeld] at this
      omega
  obtain ⟨on, h5⟩ : ∃ on, (checkedMul 0 PARTS).eval = .ok on :=
    ⟨_, (checkedMul_eval_ok_iff ..).mpr ⟨fitsOn, rfl, ofNat_toNat fitsOn⟩⟩
  have eOn := (checkedMul_exact h5).2.2
  rw [z, Nat.zero_mul] at eOn
  have h6 := fun err => add_works (a := yParts) (b := on) (by have := yParts.toNat_lt; omega) err
  have s1 := sub_toNat (a := s.contracts) (b := removes) (by omega)
  have h7 := fun err => add_works (a := s.contracts - removes) (b := 0) (by omega) err
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, _, xParts, h1, off, h3, x, h4, yParts, h2, on, h5, _, h6 _, _, h7 _, rfl⟩

/-- More to divide, or a larger share of it, never makes the rounded quotient smaller. -/
theorem ceilDiv_le {a b d e : Nat} (hd : 0 < d) (he : 0 < e) (h : a * e ≤ b * d) : ceilDiv a d ≤ ceilDiv b e := by
  simp only [Proofs.Settle.ceilDiv_eq]
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
  have f := Nat.lt_div_mul_add (a := b + e - 1) he
  generalize (b + e - 1) / e = q at *
  have g : b * d ≤ q * e * d := Nat.mul_le_mul_right d (by omega)
  have : a ≤ q * d := by
    refine Nat.le_of_mul_le_mul_right (c := e) (Nat.le_trans h (Nat.le_trans g (Nat.le_of_eq ?_))) he
    grind
  rw [Nat.succ_mul]
  omega

/-- **Reducing never raises a margin**: who takes contracts off a side. -/
theorem margin_falls {t : Terms} {s s' : Side} {xQty xFactor held removes yQty yFactor adds x y bps : UInt64}
    (written : Written xQty xFactor)
    (m : TradeSides.Moved s s' xQty xFactor held removes yQty yFactor adds x y) :
    marginNat t s' x s'.factor bps ≤ marginNat t s xQty xFactor bps := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have eP : PARTS.toNat = 1000000 := rfl
  by_cases none_ : x = 0
  · unfold marginNat
    rw [ite_eq_left none_]
    exact Nat.zero_le _
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun e => none_ (UInt64.toNat_inj.mp e)
  have part : removes ≠ held := fun e => none_ (m.all e)
  have le : x.toNat ≤ TradeSides.partsNat s.factor xQty xFactor := by
    have := m.rest part
    omega
  unfold TradeSides.partsNat at le
  have some_ : xQty ≠ 0 := fun e => by
    rw [e, z, Nat.zero_mul, Nat.zero_div] at le
    omega
  have hf : 0 < xFactor.toNat := written.resolve_left some_
  rw [show max xFactor.toNat 1 = xFactor.toNat by omega] at le
  have below : x.toNat * xFactor.toNat ≤ xQty.toNat * s.factor.toNat := (Nat.le_div_iff_mul_le hf).mp le
  have hs : 0 < s.factor.toNat := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.mul_zero] at below
    exact absurd below (Nat.not_le.mpr (Nat.mul_pos pos hf))
  have fewer : contractsNat s' x s'.factor ≤ contractsNat s xQty xFactor := by
    unfold contractsNat
    rw [m.factor]
    have hp : 0 < PARTS.toNat := by decide
    refine Nat.le_trans (ceilDiv_le (b := x.toNat) (Nat.mul_pos hs hp) hp (Nat.le_of_eq (by grind))) ?_
    refine ceilDiv_le hp (Nat.mul_pos hf hp) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ below
  have mono {a b d : Nat} (hd : 0 < d) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
    ceilDiv_le hd hd (Nat.mul_le_mul_right d h)
  have value := mono (d := BPS_DEN.toNat) (by decide) (Nat.mul_le_mul_right bps.toNat
    (mono (d := POS_SCALE.toNat) (by decide) (Nat.mul_le_mul_right t.mark.toNat fewer)))
  unfold marginNat
  rw [ite_eq_right none_, ite_eq_right some_]
  omega

end Percolator.Core.Proofs.TradeWorks
