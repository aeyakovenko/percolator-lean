import Percolator.Core.Impl.TradeStep
import Percolator.Core.Proofs.Settle

/-! # What `openBoth` and `movePremium` do, proved for every input that they accept -/
namespace Percolator.Core.Proofs.TradeStep

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeStep
open Percolator.Core.Impl.Settle (least excess Side Pool Trader)
open Percolator.Core.Proofs.Settle

/-! ### Words -/

/-- Price difference to the mark for `qty` contracts, rounded up. -/
def gap (t : Terms) (qty price : UInt64) : Nat :=
  ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) POS_SCALE.toNat
def feeOf (t : Terms) (qty : UInt64) : Nat :=
  ceilDiv (ceilDiv (qty.toNat * t.mark.toNat) POS_SCALE.toNat * t.feeBps.toNat) BPS_DEN.toNat
/-- What the buyer pays the seller for the price: positive above the mark, negative below. -/
def priceDiff (t : Terms) (qty price : UInt64) : Int :=
  if t.mark ≤ price then gap t qty price else -gap t qty price
/-- All claims and the two old positions' results fit in 64 bits: 18 trillion dollars. Beyond that a gain is cut. -/
def Fits (m : Book) (b s : Trader) : Prop :=
  m.money.owed.toNat + b.unpaid.toNat + s.unpaid.toNat + (accrued m.long.k b).natAbs + (accrued m.short.k s).natAbs
    < 2 ^ 64 - 1

/-! ### The parts -/

theorem bringUpToDate_ok {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader}
    (h : (bringUpToDate t k p x).eval = .ok (p', x')) :
    Moves t.lendBps p p' x x' (booked k p x) ∧ x'.entryK = k := by
  simp only [bringUpToDate, Scalar.eval_ok_bind] at h
  obtain ⟨⟨p1, x1, u⟩, h1, v, h2, h3⟩ := h
  dsimp only at h2 h3
  have h0 : u = 0 := of_decide_eq_true (Scalar.eval_ok_require.mp h2)
  subst h0
  obtain ⟨m1, k1, -⟩ := settle_ok t.lendBps h1
  obtain ⟨m2, k2, -⟩ := payGains_ok h3
  have := m1.trans m2
  rw [show ((0 : UInt64).toNat : Int) = 0 from rfl, Int.add_zero] at this
  exact ⟨this, k2.trans k1⟩

theorem grow_ok {t : Terms} {side : Side} {x x' : Trader} {qty gets pays : UInt64}
    (h : (grow t side x qty gets pays).eval = .ok x') :
    x'.units.toNat = x.units.toNat + qty.toNat ∧ x'.cash.toNat + pays.toNat = x.cash.toNat + gets.toNat ∧
    x'.unpaid = x.unpaid ∧ x'.entryK = x.entryK ∧ x'.mm.toNat ≤ x'.cash.toNat := by
  simp only [grow, Scalar.eval_ok_bind] at h
  obtain ⟨more, h1, cash, h2, units, h3, y, h4, u, h5, h⟩ := h
  simp only [Scalar.eval_ok_pure] at h
  subst h
  have e1 := (checkedAdd_exact h1).2.2
  obtain ⟨l2, -, e2⟩ := checkedSub_exact h2
  have e3 := (checkedAdd_exact h3).2.2
  have e4 := (setMargins_ok h4).1
  have e5 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Scalar.eval_ok_require.mp h5))
  have c1 : y.units = units := by rw [e4]
  have c2 : y.cash = cash := by rw [e4]
  exact ⟨c1 ▸ e3, by rw [c2]; omega, by rw [e4], by rw [e4], e5⟩

/-- One side pays the difference `d` and the other nothing. -/
theorem direction (d : UInt64) (c : Prop) [Decidable c] :
    (if c then d else 0).toNat + (d - if c then d else 0).toNat = d.toNat ∧
    ((if c then d else 0).toNat : Int) - (d - if c then d else 0).toNat = if c then (d.toNat : Int) else -d.toNat := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  by_cases h : c
  · have := sub_toNat (Nat.le_refl d.toNat)
    simp only [ite_eq_left h]
    omega
  · have := sub_toNat (a := d) (b := 0) (by omega)
    simp only [ite_eq_right h]
    omega

/-! ### The trade -/

/-- What an accepted trade did. The DEX totals (B) are the handler's.
    `m`, `b` and `s` are the market, buyer and seller before; `'` is after. -/
structure Opened (t : Terms) (qty price : UInt64) (m m' : Book) (b b' s s' : Trader) : Prop where
  /-- Both positions and both sides of the market grow by exactly the quantity (1, 10). -/
  sizes : b'.units.toNat = b.units.toNat + qty.toNat ∧ s'.units.toNat = s.units.toNat + qty.toNat ∧
    m'.long.contracts.toNat = m.long.contracts.toNat + qty.toNat ∧
    m'.short.contracts.toNat = m.short.contracts.toNat + qty.toNat
  /-- Nothing of the old positions is left to settle, and the trade does not move the counters (2). -/
  settled : b'.entryK = m.long.k ∧ s'.entryK = m.short.k ∧ m'.long.k = m.long.k ∧ m'.short.k = m.short.k
  /-- Each side pays the price difference and the fee, nothing else (3). -/
  buyer : worth b' = worth b + accrued m.long.k b - priceDiff t qty price - feeOf t qty
  seller : worth s' = worth s + accrued m.short.k s + priceDiff t qty price - feeOf t qty
  /-- Both fees go to the market's reward account (4). -/
  fees : m'.fees.toNat = m.fees.toNat + 2 * feeOf t qty
  /-- A trade never turns cash into a claim: claims grow only by gains (A). -/
  claims : b'.unpaid.toNat ≤ (b.unpaid.toNat + accrued m.long.k b).toNat ∧
    s'.unpaid.toNat ≤ (s.unpaid.toNat + accrued m.short.k s).toNat
  /-- Money is moved between the market and the two traders, never made or lost (C). -/
  money : m'.money.cash.toNat + m'.money.insurance.toNat + m'.fees.toNat + b'.cash.toNat + s'.cash.toNat =
    m.money.cash.toNat + m.money.insurance.toNat + m.fees.toNat + b.cash.toNat + s.cash.toNat
  /-- The market owes exactly the traders' claims more or less (C). -/
  owed : m'.money.owed.toNat + b.unpaid.toNat + s.unpaid.toNat =
    m.money.owed.toNat + b'.unpaid.toNat + s'.unpaid.toNat
  /-- Insurance leaves only as a loan that is remembered, and only up to the market's limit (C). -/
  lent : m'.money.insurance.toNat + m'.money.lent.toNat = m.money.insurance.toNat + m.money.lent.toNat ∧
    m'.money.lent.toNat ≤ max m.money.lent.toNat
      ((m.money.insurance.toNat + m.money.lent.toNat) * t.lendBps.toNat / BPS_DEN.toNat)
  /-- The maintenance margin is there in cash. -/
  margin : b'.mm.toNat ≤ b'.cash.toNat ∧ s'.mm.toNat ≤ s'.cash.toNat
  /-- The price was near the mark. -/
  near : (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
    t.mark.toNat * (t.imBps.toNat - t.mmBps.toNat) / BPS_DEN.toNat

theorem gap_eq (t : Terms) (price : UInt64) : (excess price t.mark + excess t.mark price).toNat =
    (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) := by
  have x1 := excess_toNat price t.mark
  have x2 := excess_toNat t.mark price
  have := price.toNat_lt
  have := t.mark.toNat_lt
  rw [add_toNat (by omega), x1, x2]

theorem openBoth_ok {t : Terms} {qty price : UInt64} {m m' : Book} {b b' s s' : Trader} (hFit : Fits m b s)
    (h : (openBoth t qty price m b s).eval = .ok (m', b', s')) : Opened t qty price m m' b b' s s' := by
  simp only [openBoth, Scalar.eval_ok_bind] at h
  obtain ⟨-, -, spread, h1, maxGap, h2, u, h3, ⟨p2, b2⟩, h4, ⟨p4, s2⟩, h6, h⟩ := h
  dsimp only at h h6
  obtain ⟨longs, h8, shorts, h9, value, h10, -, -, diff, h11, fee, h12, bOut, h13, sOut, h14, b3, h15, s3, h16,
    both, h17, fees, h18, legs, h19, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨⟨a5, wB, cB, nB, oB, lB, uB⟩, kB⟩ := bringUpToDate_ok h4
  obtain ⟨⟨a5', wS, cS, nS, oS, lS, uS⟩, kS⟩ := bringUpToDate_ok h6
  unfold Fits at hFit
  have fB : booked m.long.k m.money b = accrued m.long.k b := booked_eq (by omega)
  rw [fB] at wB cB
  have fS : booked m.short.k p2 s = accrued m.short.k s := booked_eq (by omega)
  rw [fS] at wS cS
  rw [lB] at uS
  obtain ⟨g1, g2, g3, g4, g5⟩ := grow_ok h15
  obtain ⟨g1', g2', g3', g4', g5'⟩ := grow_ok h16
  have e1 := (checkedSub_exact h1).2.2
  have e2 := (mulDivFloor_exact h2).2.2.1
  rw [e1] at e2
  have e3 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Scalar.eval_ok_require.mp h3))
  rw [gap_eq] at e3
  have e8 := (checkedAdd_exact h8).2.2
  have e9 := (checkedAdd_exact h9).2.2
  have e11 := (mulDivCeil_exact h11).2.2.1
  rw [gap_eq] at e11
  have eD : diff.toNat = gap t qty price := by rw [e11, gap, ceilDiv]
  have eF : fee.toNat = feeOf t qty := shareOfValue_ok h12
  have e13 := (checkedAdd_exact h13).2.2
  have e14 := (checkedAdd_exact h14).2.2
  have e17 := (checkedAdd_exact h17).2.2
  have e18 := (checkedAdd_exact h18).2.2
  obtain ⟨hSum, hDir⟩ := direction diff (t.mark ≤ price)
  have hPrice : (if t.mark ≤ price then (diff.toNat : Int) else -diff.toNat) = priceDiff t qty price := by
    rw [eD, priceDiff]
  rw [hPrice] at hDir
  unfold worth at wB wS
  rw [a5] at g1
  rw [a5'] at g1'
  refine ⟨⟨g1, g1', e8, e9⟩, ⟨g4.trans kB, g4'.trans kS, rfl, rfl⟩, ?_, ?_, by dsimp only; omega,
    ⟨by rw [g3]; exact cB, by rw [g3']; exact cS⟩, by dsimp only; omega, ?_, ⟨by dsimp only; omega, ?_⟩,
    ⟨g5, g5'⟩, by rwa [e2, scale] at e3⟩
  · unfold worth
    rw [g3]
    omega
  · unfold worth
    rw [g3']
    omega
  · dsimp only
    rw [g3, g3']
    omega
  · dsimp only
    omega

/-! ### The premium -/

/-- The trade's distance from the mark in millionths, cut at the market's largest move per step. -/
def distance (t : Terms) (price : UInt64) : Nat :=
  Nat.min (((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat)) * 1000000 / t.mark.toNat)
    (t.maxMoveBps.toNat * 100)
/-- The stored premium of a trade at `price`. -/
def target (t : Terms) (price : UInt64) : Nat :=
  if t.mark ≤ price then PREM_ZERO.toNat + distance t price else PREM_ZERO.toNat - distance t price

theorem scaled_toNat {a c : UInt64} (h : a.toNat ≤ 10 ^ 13) :
    (a * POS_SCALE / c).toNat = a.toNat * 1000000 / c.toNat := by
  have ps : POS_SCALE.toNat = 1000000 := by decide
  rw [UInt64.toNat_div, UInt64.toNat_mul, ps, Nat.mod_eq_of_lt (by omega)]

/-- A share of at most a quarter, and at most `qty` of `contracts`. -/
theorem part_ok {n w qty contracts : Nat} (hw : w ≤ 250000) (hs : w * contracts ≤ qty * 1000000) :
    4 * (n * w / 1000000) ≤ n ∧ n * w / 1000000 * contracts ≤ n * qty := by
  have a1 : n * w ≤ n * 250000 := Nat.mul_le_mul_left _ hw
  refine ⟨by omega, Nat.le_of_mul_le_mul_right (c := 1000000) ?_ (by decide)⟩
  calc n * w / 1000000 * contracts * 1000000
      = n * w / 1000000 * 1000000 * contracts := Nat.mul_right_comm _ _ _
    _ ≤ n * w * contracts := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = n * (w * contracts) := Nat.mul_assoc _ _ _
    _ ≤ n * (qty * 1000000) := Nat.mul_le_mul_left _ hs
    _ = n * qty * 1000000 := (Nat.mul_assoc _ _ _).symm

theorem weighted_toNat {n w : UInt64} (hn : n.toNat ≤ 2 * 10 ^ 12) (hw : w.toNat ≤ 250000) :
    (n * w / POS_SCALE).toNat = n.toNat * w.toNat / 1000000 := by
  have ps : POS_SCALE.toNat = 1000000 := by decide
  have : n.toNat * w.toNat ≤ 2 * 10 ^ 12 * 250000 := Nat.mul_le_mul hn hw
  rw [UInt64.toNat_div, UInt64.toNat_mul, ps, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))]

/-- What a trade does to the premium average `old`, in a market with prices and quantities in range. -/
structure Pulled (t : Terms) (qty contracts price old new : UInt64) : Prop where
  /-- Without a fee, or in a market that does not keep it, nothing. -/
  free : t.feeBps = 0 ∨ t.premium = false → new = old
  /-- It moves towards the trade's own premium and never past it. -/
  between : min old.toNat (target t price) ≤ new.toNat ∧ new.toNat ≤ max old.toNat (target t price)
  /-- At most a quarter of the way. -/
  quarter : 4 * ((new.toNat : Int) - old.toNat).natAbs ≤ ((target t price : Int) - old.toNat).natAbs
  /-- At most the trade's share of the open contracts of the way. -/
  share : ((new.toNat : Int) - old.toNat).natAbs * contracts.toNat ≤
    ((target t price : Int) - old.toNat).natAbs * qty.toNat

theorem movePremium_ok {t : Terms} {qty contracts price old : UInt64}
    (hMove : t.maxMoveBps.toNat ≤ 10000) (hPrice : price.toNat ≤ 10 ^ 12) (hMark : t.mark.toNat ≤ 10 ^ 12)
    (hQty : qty.toNat ≤ 10 ^ 13)
    (hOld : PREM_ZERO.toNat ≤ old.toNat + 10 ^ 6 ∧ old.toNat ≤ PREM_ZERO.toNat + 10 ^ 6) :
    Pulled t qty contracts price old (movePremium t qty contracts price old) := by
  have z : PREM_ZERO.toNat = 4611686018427387904 := by decide
  have mw : MAX_PREM_WEIGHT_E6.toNat = 250000 := by decide
  have g := gap_eq t price
  have hd : (least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark) (t.maxMoveBps * 100)).toNat =
      distance t price := by
    have h2 : (t.maxMoveBps * 100).toNat = t.maxMoveBps.toNat * 100 := by
      rw [UInt64.toNat_mul, show (100 : UInt64).toNat = 100 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    rw [least_toNat, scaled_toNat (by omega), h2, g]
    rfl
  have hD : distance t price ≤ 10 ^ 6 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have hw : (least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6).toNat =
      Nat.min (qty.toNat * 1000000 / contracts.toNat) 250000 := by
    rw [least_toNat, scaled_toNat hQty, mw]
  unfold movePremium
  dsimp only
  generalize least ((excess price t.mark + excess t.mark price) * POS_SCALE / t.mark) (t.maxMoveBps * 100) = d at *
  generalize least (qty * POS_SCALE / contracts) MAX_PREM_WEIGHT_E6 = w at *
  have hShare : w.toNat * contracts.toNat ≤ qty.toNat * 1000000 := by
    rw [hw]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  have hQuarter : w.toNat ≤ 250000 := by
    rw [hw]
    exact Nat.min_le_right _ _
  have hT : (if t.mark ≤ price then PREM_ZERO + d else PREM_ZERO - d).toNat = target t price := by
    unfold target
    split
    · rw [add_toNat (by omega), hd]
    · rw [sub_toNat (by omega), hd]
  have hNear : PREM_ZERO.toNat ≤ target t price + 10 ^ 6 ∧ target t price ≤ PREM_ZERO.toNat + 10 ^ 6 := by
    unfold target
    split <;> omega
  generalize (if t.mark ≤ price then PREM_ZERO + d else PREM_ZERO - d) = goal at *
  clear hw g hd hD hMove hPrice hMark hQty
  by_cases hf : (t.feeBps = 0 || !t.premium) = true
  · rw [ite_eq_left hf]
    exact ⟨fun _ => rfl, by omega, by omega, by simp⟩
  · rw [ite_eq_right hf]
    by_cases hc : old ≤ goal
    · rw [ite_eq_left hc]
      rw [UInt64.le_iff_toNat_le] at hc
      have s1 := sub_toNat hc
      have e := weighted_toNat (n := goal - old) (w := w) (by omega) hQuarter
      obtain ⟨p1, p2⟩ := part_ok (n := (goal - old).toNat) hQuarter hShare
      rw [← e] at p1 p2
      generalize (goal - old) * w / POS_SCALE = q at *
      have a := add_toNat (a := old) (b := q) (by omega)
      have n1 : (((old + q).toNat : Int) - old.toNat).natAbs = q.toNat := by omega
      have n2 : ((target t price : Int) - old.toNat).natAbs = (goal - old).toNat := by omega
      exact ⟨fun h => absurd (by rcases h with h | h <;> simp [h]) hf, by omega, by omega, by rw [n1, n2]; exact p2⟩
    · rw [ite_eq_right hc]
      rw [UInt64.le_iff_toNat_le] at hc
      have s1 := sub_toNat (a := old) (b := goal) (by omega)
      have e := weighted_toNat (n := old - goal) (w := w) (by omega) hQuarter
      obtain ⟨p1, p2⟩ := part_ok (n := (old - goal).toNat) hQuarter hShare
      rw [← e] at p1 p2
      generalize (old - goal) * w / POS_SCALE = q at *
      have a := sub_toNat (a := old) (b := q) (by omega)
      have n1 : (((old - q).toNat : Int) - old.toNat).natAbs = q.toNat := by omega
      have n2 : ((target t price : Int) - old.toNat).natAbs = (old - goal).toNat := by omega
      exact ⟨fun h => absurd (by rcases h with h | h <;> simp [h]) hf, by omega, by omega, by rw [n1, n2]; exact p2⟩

end Percolator.Core.Proofs.TradeStep
