import Percolator.Core.Impl.TradeStep

/-! # What `openBoth` does, proved for every input that it accepts -/
namespace Percolator.Core.Proofs.TradeStep

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeStep

/-! ### Words -/

/-- Gain (or loss, negative) of the old position up to counter `k`, rounded down. -/
def accrued (k : UInt64) (x : Trader) : Int :=
  (x.size.toNat : Int) * (k.toNat - x.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
def worth (x : Trader) : Int := x.cash.toNat + x.unpaid.toNat
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d
/-- Price difference to the mark for `qty` contracts, rounded up. -/
def gap (t : Terms) (qty price : UInt64) : Nat :=
  ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) POS_SCALE.toNat
def feeOf (t : Terms) (qty : UInt64) : Nat :=
  ceilDiv (ceilDiv (qty.toNat * t.mark.toNat) POS_SCALE.toNat * t.feeBps.toNat) BPS_DEN.toNat
/-- What the buyer pays the seller for the price: positive above the mark, negative below. -/
def priceDiff (t : Terms) (qty price : UInt64) : Int :=
  if t.mark ≤ price then gap t qty price else -gap t qty price

/-! ### The parts -/

theorem least_toNat (a b : UInt64) : (least a b).toNat = min a.toNat b.toNat := by
  unfold least
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega
theorem excess_toNat (a b : UInt64) : (excess a b).toNat = a.toNat - b.toNat := by
  unfold excess
  split <;> rename_i h
  · exact UInt64.toNat_sub_of_le _ _ h
  · rw [UInt64.le_iff_toNat_le] at h
    have : (0 : UInt64).toNat = 0 := rfl
    omega
theorem sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem scale : LeanSVM.Verify.BPS_SCALE = BPS_DEN := rfl

/-- A loss rounded up is the rounded-down negative gain. -/
theorem accrued_eq (k : UInt64) (x : Trader) :
    accrued k x = ((x.size.toNat * (k.toNat - x.entryK.toNat) / (POS_SCALE * K_SCALE).toNat : Nat) : Int) -
      (ceilDiv (x.size.toNat * (x.entryK.toNat - k.toNat)) (POS_SCALE * K_SCALE).toNat : Nat) := by
  have hd : (POS_SCALE * K_SCALE).toNat = 10000000000 := by decide
  have he : ((POS_SCALE.toNat : Int) * K_SCALE.toNat) = 10000000000 := by decide
  unfold accrued ceilDiv
  rw [hd, he]
  rcases Nat.le_total x.entryK.toNat k.toNat with h | h
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    have e1 : (k.toNat : Int) - x.entryK.toNat = n := by omega
    have e2 : k.toNat - x.entryK.toNat = n := by omega
    have e3 : x.entryK.toNat - k.toNat = 0 := by omega
    rw [e1, e2, e3, Nat.mul_zero, ← Int.natCast_mul]
    omega
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    have e1 : (k.toNat : Int) - x.entryK.toNat = -(n : Int) := by omega
    have e2 : k.toNat - x.entryK.toNat = 0 := by omega
    have e3 : x.entryK.toNat - k.toNat = n := by omega
    rw [e1, e2, e3, Nat.mul_zero, Int.mul_neg, ← Int.natCast_mul]
    omega

/-- The market's numbers around the settling and paying of one trader: contracts and fees stay, money and
    claims are only moved between the market and this trader, and lent insurance is remembered. -/
structure Moves (lendBps : UInt64) (p p' : Pool) (x x' : Trader) (gain : Int) : Prop where
  same : p'.longs = p.longs ∧ p'.shorts = p.shorts ∧ p'.openLegs = p.openLegs ∧ p'.fees = p.fees ∧ x'.size = x.size
  worth : worth x' = worth x + gain
  claims : x'.unpaid.toNat ≤ (x.unpaid.toNat + gain).toNat
  money : p'.cash.toNat + p'.insurance.toNat + x'.cash.toNat = p.cash.toNat + p.insurance.toNat + x.cash.toNat
  owed : p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat
  lent : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat
  limit : p'.lent.toNat ≤ max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * lendBps.toNat / BPS_DEN.toNat)

theorem settle_ok {k : UInt64} {p p' : Pool} {x x' : Trader} (lendBps : UInt64)
    (h : (settle k p x).eval = .ok (p', x')) : Moves lendBps p p' x x' (accrued k x) ∧ x'.entryK = k := by
  simp only [settle, Scalar.eval_ok_bind] at h
  obtain ⟨won, h1, lost, h2, gains, h3, owed, h4, left, h5, cash, h6, ins, h7, wait, h8, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hAcc := accrued_eq k x
  have e1 := (mulDivFloor_exact h1).2.2.1
  have e2 := (mulDivCeil_exact h2).2.2.1
  rw [excess_toNat] at e1 e2
  rw [ceilDiv, ← e1, ← e2] at hAcc
  have e3 := (checkedAdd_exact h3).2.2
  have e4 := (checkedAdd_exact h4).2.2
  obtain ⟨l5, -, e5⟩ := checkedSub_exact h5
  obtain ⟨l6, -, e6⟩ := checkedSub_exact h6
  have e7 := (checkedAdd_exact h7).2.2
  have e8 := (checkedAdd_exact h8).2.2
  have m1 := least_toNat lost gains
  have s1 := sub_toNat (a := lost) (b := least lost gains) (by omega)
  have m2 := least_toNat (lost - least lost gains) p.lent
  have s2 := sub_toNat (a := lost - least lost gains) (b := least (lost - least lost gains) p.lent) (by omega)
  have s3 := sub_toNat (a := p.lent) (b := least (lost - least lost gains) p.lent) (by omega)
  have s4 := sub_toNat (a := gains) (b := least lost gains) (by omega)
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · dsimp only [worth]
    omega
  all_goals
    dsimp only
    omega

theorem payGains_ok {t : Terms} {p p' : Pool} {x x' : Trader} (h : (payGains t p x).eval = .ok (p', x')) :
    Moves t.lendBps p p' x x' 0 ∧ x'.entryK = x.entryK := by
  simp only [payGains, Scalar.eval_ok_bind] at h
  obtain ⟨all, h1, limit, h2, funds, h3, ins, h4, owed, h5, cash, h6, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e1 := (checkedAdd_exact h1).2.2
  have e2 := (mulDivFloor_exact h2).2.2.1
  rw [e1] at e2
  have e3 := (checkedAdd_exact h3).2.2
  obtain ⟨l4, -, e4⟩ := checkedSub_exact h4
  obtain ⟨l5, -, e5⟩ := checkedSub_exact h5
  have e6 := (checkedAdd_exact h6).2.2
  have m1 := least_toNat p.insurance (excess limit p.lent)
  rw [excess_toNat] at m1
  generalize hp : (if p.owed ≤ funds then x.unpaid else 0) = paid at *
  have hPaid : paid.toNat = 0 ∨ (paid = x.unpaid ∧ p.owed.toNat ≤ funds.toNat) := by
    split at hp
    · exact .inr ⟨hp.symm, UInt64.le_iff_toNat_le.mp (by assumption)⟩
    · exact .inl (hp ▸ rfl)
  have hLe : paid.toNat ≤ x.unpaid.toNat := by
    rcases hPaid with h0 | ⟨h0, -⟩
    · omega
    · rw [h0]
      exact Nat.le_refl _
  have m2 := least_toNat paid p.cash
  have s1 := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
  have s2 := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
  have s3 := sub_toNat (a := x.unpaid) (b := paid) hLe
  have hSum : p.lent.toNat + (paid - least paid p.cash).toNat < 2 ^ 64 := by
    have := all.toNat_lt
    omega
  have s4 : (p.lent + (paid - least paid p.cash)).toNat = _ := LeanSVM.Verify.MathAuto.toNat_add_eq hSum
  rw [scale] at e2
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · dsimp only [worth]
    omega
  all_goals
    dsimp only
    omega

theorem Moves.trans {b : UInt64} {p p' p'' : Pool} {x x' x'' : Trader} {g : Int} (h : Moves b p p' x x' g)
    (h' : Moves b p' p'' x' x'' 0) : Moves b p p'' x x'' g := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, w, c, m, o, l, u⟩ := h
  obtain ⟨⟨a1', a2', a3', a4', a5'⟩, w', c', m', o', l', u'⟩ := h'
  rw [l] at u'
  exact ⟨⟨a1' ▸ a1, a2' ▸ a2, a3' ▸ a3, a4' ▸ a4, a5' ▸ a5⟩, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem grow_ok {t : Terms} {x x' : Trader} {qty gets pays : UInt64} (h : (grow t x qty gets pays).eval = .ok x') :
    x'.size.toNat = x.size.toNat + qty.toNat ∧ x'.cash.toNat + pays.toNat = x.cash.toNat + gets.toNat ∧
    x'.unpaid = x.unpaid ∧ x'.entryK = x.entryK ∧ x'.mm.toNat ≤ x'.cash.toNat ∧
    x'.mm.toNat = max t.minMargin.toNat (ceilDiv (ceilDiv (x'.size.toNat * t.mark.toNat) POS_SCALE.toNat *
      t.mmBps.toNat) BPS_DEN.toNat) ∧
    x'.im.toNat = max t.minMargin.toNat (ceilDiv (ceilDiv (x'.size.toNat * t.mark.toNat) POS_SCALE.toNat *
      t.imBps.toNat) BPS_DEN.toNat) := by
  simp only [grow, Scalar.eval_ok_bind] at h
  obtain ⟨more, h1, cash, h2, size, h3, value, h4, mm, h5, im, h6, u, h7, h⟩ := h
  simp only [Scalar.eval_ok_pure] at h
  subst h
  have e1 := (checkedAdd_exact h1).2.2
  obtain ⟨l2, -, e2⟩ := checkedSub_exact h2
  have e3 := (checkedAdd_exact h3).2.2
  have e4 := (mulDivCeil_exact h4).2.2.1
  have e5 := (mulDivCeil_exact h5).2.2.1
  have e6 := (mulDivCeil_exact h6).2.2.1
  have e7 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Scalar.eval_ok_require.mp h7))
  have big (a b : UInt64) : (if a ≤ b then b else a).toNat = max a.toNat b.toNat := by
    split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega
  refine ⟨e3, by dsimp only; omega, rfl, rfl, e7, ?_, ?_⟩
  · rw [big, e5, e4, scale, ceilDiv, ceilDiv]
  · rw [big, e6, e4, scale, ceilDiv, ceilDiv]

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
    `p`, `b` and `s` are the market, buyer and seller before; `'` is after. -/
structure Opened (t : Terms) (qty price : UInt64) (p p' : Pool) (b b' s s' : Trader) : Prop where
  /-- Both positions and both sides of the market grow by exactly the quantity (1, 10). -/
  sizes : b'.size.toNat = b.size.toNat + qty.toNat ∧ s'.size.toNat = s.size.toNat + qty.toNat ∧
    p'.longs.toNat = p.longs.toNat + qty.toNat ∧ p'.shorts.toNat = p.shorts.toNat + qty.toNat
  /-- Nothing of the old positions is left to settle (2). -/
  settled : b'.entryK = t.kLong ∧ s'.entryK = t.kShort
  /-- Each side pays the price difference and the fee, nothing else (3). -/
  buyer : worth b' = worth b + accrued t.kLong b - priceDiff t qty price - feeOf t qty
  seller : worth s' = worth s + accrued t.kShort s + priceDiff t qty price - feeOf t qty
  /-- Both fees go to the market's reward account (4). -/
  fees : p'.fees.toNat = p.fees.toNat + 2 * feeOf t qty
  /-- A trade never turns cash into a claim: claims grow only by gains (A). -/
  claims : b'.unpaid.toNat ≤ (b.unpaid.toNat + accrued t.kLong b).toNat ∧
    s'.unpaid.toNat ≤ (s.unpaid.toNat + accrued t.kShort s).toNat
  /-- Money is moved between the market and the two traders, never made or lost (C). -/
  money : p'.cash.toNat + p'.insurance.toNat + p'.fees.toNat + b'.cash.toNat + s'.cash.toNat =
    p.cash.toNat + p.insurance.toNat + p.fees.toNat + b.cash.toNat + s.cash.toNat
  /-- The market owes exactly the traders' claims more or less (C). -/
  owed : p'.owed.toNat + b.unpaid.toNat + s.unpaid.toNat = p.owed.toNat + b'.unpaid.toNat + s'.unpaid.toNat
  /-- Insurance leaves only as a loan that is remembered, and only up to the market's limit (C). -/
  lent : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat ∧
    p'.lent.toNat ≤ max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / BPS_DEN.toNat)
  /-- The maintenance margin is there in cash. -/
  margin : b'.mm.toNat ≤ b'.cash.toNat ∧ s'.mm.toNat ≤ s'.cash.toNat
  /-- The price was near the mark. -/
  near : (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
    t.mark.toNat * (t.imBps.toNat - t.mmBps.toNat) / BPS_DEN.toNat

theorem openBoth_ok {t : Terms} {qty price : UInt64} {p p' : Pool} {b b' s s' : Trader}
    (h : (openBoth t qty price p b s).eval = .ok (p', b', s')) : Opened t qty price p p' b b' s s' := by
  simp only [openBoth, Scalar.eval_ok_bind] at h
  obtain ⟨-, -, spread, h1, maxGap, h2, u, h3, ⟨p1, b1⟩, h4, ⟨p2, b2⟩, h5, ⟨p3, s1⟩, h6, ⟨p4, s2⟩, h7, h⟩ := h
  dsimp only at h h5 h6 h7
  obtain ⟨longs, h8, shorts, h9, value, h10, -, -, diff, h11, fee, h12, bOut, h13, sOut, h14, b3, h15, s3, h16,
    both, h17, fees, h18, legs, h19, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨mB, kB⟩ := settle_ok t.lendBps h4
  obtain ⟨mB', kB'⟩ := payGains_ok h5
  obtain ⟨mS, kS⟩ := settle_ok t.lendBps h6
  obtain ⟨mS', kS'⟩ := payGains_ok h7
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, wB, cB, nB, oB, lB, uB⟩ := mB.trans mB'
  obtain ⟨⟨a1', a2', a3', a4', a5'⟩, wS, cS, nS, oS, lS, uS⟩ := mS.trans mS'
  rw [lB] at uS
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := grow_ok h15
  obtain ⟨g1', g2', g3', g4', g5', -, -⟩ := grow_ok h16
  have e1 := (checkedSub_exact h1).2.2
  have e2 := (mulDivFloor_exact h2).2.2.1
  rw [e1] at e2
  have gEq : (excess price t.mark + excess t.mark price).toNat =
      (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) := by
    have x1 := excess_toNat price t.mark
    have x2 := excess_toNat t.mark price
    have := price.toNat_lt
    have := t.mark.toNat_lt
    rw [LeanSVM.Verify.MathAuto.toNat_add_eq (by omega), x1, x2]
  have e3 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Scalar.eval_ok_require.mp h3))
  rw [gEq] at e3
  have e8 := (checkedAdd_exact h8).2.2
  have e9 := (checkedAdd_exact h9).2.2
  have e11 := (mulDivCeil_exact h11).2.2.1
  rw [gEq] at e11
  have eD : diff.toNat = gap t qty price := by rw [e11, gap, ceilDiv]
  have eF : fee.toNat = feeOf t qty := by
    simp only [shareOfValue, Scalar.eval_ok_bind] at h12
    obtain ⟨v, v1, v2⟩ := h12
    have w1 := (mulDivCeil_exact v1).2.2.1
    have w2 := (mulDivCeil_exact v2).2.2.1
    rw [w2, w1, scale, feeOf, ceilDiv, ceilDiv]
  have e13 := (checkedAdd_exact h13).2.2
  have e14 := (checkedAdd_exact h14).2.2
  have e17 := (checkedAdd_exact h17).2.2
  have e18 := (checkedAdd_exact h18).2.2
  obtain ⟨hSum, hDir⟩ := direction diff (t.mark ≤ price)
  have hPrice : (if t.mark ≤ price then (diff.toNat : Int) else -diff.toNat) = priceDiff t qty price := by
    rw [eD, priceDiff]
  rw [hPrice] at hDir
  rw [a1', a1] at e8
  rw [a2', a2] at e9
  rw [a4', a4] at e18
  unfold worth at wB wS
  rw [a5] at g1
  rw [a5'] at g1'
  refine ⟨⟨g1, g1', e8, e9⟩, ⟨by rw [g4, kB', kB], by rw [g4', kS', kS]⟩, ?_, ?_, by dsimp only; omega,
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

end Percolator.Core.Proofs.TradeStep
