import Percolator.Core.Audit.Positions

/-! A margin that the program records is at most `2 ^ 57`. -/
namespace Percolator.Core.Proofs.MarginBound

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- A position that is at most its side's contracts, rounded up is still at most them. -/
theorem contractsUp_le (l : Rec.Leg) (m : Rec.Market)
    (inside : l.qty.toNat * (sideFactor l m).toNat ≤ (sideContracts l m).toNat * (l.factor.toNat * Audit.PARTS)) :
    contractsUp l m ≤ (sideContracts l m).toNat := by
  unfold contractsUp divUp
  split
  · omega
  · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    rw [Nat.mul_succ, Nat.mul_comm (l.factor.toNat * Audit.PARTS) (sideContracts l m).toNat]
    omega

/-- The value is at most `MAX_MKT_NOTIONAL` and the rate at most 100%. -/
theorem needed_le (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) (limits : Limits m) (rate : bps ≤ BPS_DEN)
    (inside : l.qty.toNat * (sideFactor l m).toNat ≤ (sideContracts l m).toNat * (l.factor.toNat * Audit.PARTS)) :
    marginNeeded l m bps ≤ 2 ^ 57 := by
  have minm : m.minMm ≤ MAX_MKT_NOTIONAL := limits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have notional : max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat ≤
      MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := limits.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, oiL, oiS, -⟩ := limits
  have e1 : MAX_OI.toNat = 10 ^ 13 := rfl
  have e2 : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  have e3 : POS_SCALE.toNat = 10 ^ 6 := rfl
  have e4 : BPS_DEN.toNat = 10 ^ 4 := rfl
  have side : (sideContracts l m).toNat ≤ 10 ^ 13 ∧
      (sideContracts l m).toNat * m.markPrice.toNat ≤ 10 ^ 17 * 10 ^ 6 := by
    have a := UInt64.le_iff_toNat_le.mp oiL
    have b := UInt64.le_iff_toNat_le.mp oiS
    have le : (sideContracts l m).toNat ≤ max m.oiLong.toNat m.oiShort.toNat := by
      unfold sideContracts
      split
      · exact Nat.le_max_left ..
      · exact Nat.le_max_right ..
    refine ⟨?_, ?_⟩
    · unfold sideContracts
      split <;> omega
    · rw [e2, e3] at notional
      exact Nat.le_trans (Nat.mul_le_mul_right _ le) notional
  have n := contractsUp_le l m inside
  have value : divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat ≤ 10 ^ 17 := by
    have := Nat.le_trans (Nat.mul_le_mul_right m.markPrice.toNat n) side.2
    unfold divUp
    rw [e3]
    split
    · omega
    · omega
  have byValue : divUp (divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat ≤
      10 ^ 17 := by
    have r := UInt64.le_iff_toNat_le.mp rate
    have := Nat.mul_le_mul value r
    generalize divUp (contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat = w at *
    unfold divUp
    rw [e4] at this ⊢
    split
    · omega
    · omega
  have floor := UInt64.le_iff_toNat_le.mp minm
  unfold marginNeeded
  dsimp only
  split
  · omega
  · omega

/-- Both margins of a position, as the market gives them. -/
theorem margins_le (l : Rec.Leg) (m : Rec.Market) (limits : Limits m)
    (inside : l.qty.toNat * (sideFactor l m).toNat ≤ (sideContracts l m).toNat * (l.factor.toNat * Audit.PARTS)) :
    mm l m ≤ 2 ^ 57 ∧ im l m ≤ 2 ^ 57 := by
  have mmim : m.mmBps ≤ m.imBps := limits.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have imb : m.imBps ≤ BPS_DEN := limits.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨needed_le l m _ limits (UInt64.le_trans mmim imb) inside, needed_le l m _ limits imb inside⟩

/-- One of numbers that are not negative is at most their sum. -/
private theorem le_sum_of_mem : ∀ (xs : List Rat), (∀ x ∈ xs, 0 ≤ x) → ∀ x ∈ xs, x ≤ xs.sum := by
  have more : ∀ a b : Rat, 0 ≤ b → a ≤ a + b := fun a b h => by
    have := (Rat.add_le_add_left (c := a)).mpr h
    rwa [Rat.add_zero] at this
  have total : ∀ xs : List Rat, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => exact fun _ => Rat.le_refl
    | cons y ys ih =>
      intro h
      rw [List.sum_cons]
      exact Rat.add_nonneg (h y List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
  intro xs
  induction xs with
  | nil => intro _ x hx; cases hx
  | cons y ys ih =>
    intro h x hx
    have rest := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact more _ _ (total ys rest)
    · rw [Rat.add_comm]
      exact Rat.le_trans (ih rest x hx) (more _ _ (h y List.mem_cons_self))

private theorem share (a b : Nat) : (0 : Rat) ≤ (a : Rat) / (b : Rat) := by
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · rw [Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero, Rat.mul_zero]
    exact Rat.le_refl
  have b0 : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr pos
  refine Rat.le_of_mul_le_mul_right (c := (b : Rat)) ?_ b0
  rw [Rat.zero_mul, Rat.div_mul_cancel fun h => by rw [h] at b0; exact absurd b0 (by decide)]
  exact Rat.natCast_nonneg

/-- A position holds at most the contracts of its side, if the market has none without a holder less than none. -/
theorem inside {c : Chain} {p : Pubkey} {l : Rec.Leg} (mine : l ∈ positions c p)
    (sides : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) (flat : l.side = SIDE_FLAT ↔ l.qty = 0)
    (written : l.side ≠ SIDE_FLAT → 0 < l.factor) (long : 0 ≤ withoutHolder c [p] l.market SIDE_LONG)
    (short : 0 ≤ withoutHolder c [p] l.market SIDE_SHORT) :
    l.qty.toNat * (sideFactor l (marketAt c l.market)).toNat ≤
      (sideContracts l (marketAt c l.market)).toNat * (l.factor.toNat * Audit.PARTS) := by
  rcases Decidable.em (l.side = SIDE_FLAT) with none | live
  · rw [flat.mp none, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul]
    exact Nat.zero_le _
  have pos : 0 < l.factor.toNat * Audit.PARTS :=
    Nat.mul_pos (UInt64.lt_iff_toNat_lt.mp (written live)) (by decide)
  have one (side : UInt8) (is : l.side = side) (room : 0 ≤ withoutHolder c [p] l.market side)
      (oi : UInt64) (oiIs : oi = if side = SIDE_LONG then (marketAt c l.market).oiLong
        else (marketAt c l.market).oiShort) :
      l.qty.toNat * (sideFactor l (marketAt c l.market)).toNat ≤ oi.toNat * (l.factor.toNat * Audit.PARTS) := by
    have size : exactOn side (marketAt c l.market) l ≤ (oi.toNat : Rat) := by
      have mem : exactOn side (marketAt c l.market) l ∈
          ((positions c p).filter (·.market = l.market)).map (exactOn side (marketAt c l.market)) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨mine, decide_eq_true rfl⟩)
      have nonneg : ∀ x ∈ ((positions c p).filter (·.market = l.market)).map (exactOn side (marketAt c l.market)),
          0 ≤ x := by
        intro x hx
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
        unfold exactOn
        split
        · rw [← Rat.natCast_mul]
          exact share _ _
        · exact Rat.le_refl
      have le := le_sum_of_mem _ nonneg _ mem
      have all : ∀ a : Rat, [a].sum = a := fun a => by rw [List.sum_cons, List.sum_nil, Rat.add_zero]
      unfold withoutHolder at room
      simp only [List.map_cons, List.map_nil, all] at room
      rw [← oiIs] at room
      exact Rat.le_trans le ((Rat.le_iff_sub_nonneg _ _).mpr room)
    unfold exactOn at size
    rw [ite_eq_left is, ← Rat.natCast_mul] at size
    generalize l.factor.toNat * Audit.PARTS = d at size pos ⊢
    generalize l.qty.toNat * (sideFactor l (marketAt c l.market)).toNat = n at size ⊢
    generalize oi.toNat = k at size ⊢
    refine Nat.le_of_not_lt fun more => ?_
    refine Rat.not_lt.mpr size ((Rat.lt_div_iff (Rat.natCast_pos.mpr pos)).mpr ?_)
    rw [← Rat.natCast_mul]
    exact Rat.natCast_lt_natCast.mpr more
  rcases sides with h | h | h
  · exact absurd h live
  · exact one _ h long _ (by unfold sideContracts; simp [h])
  · have d : SIDE_SHORT ≠ SIDE_LONG := by decide
    exact one _ h short _ (by unfold sideContracts; simp [h, d])

/-- Margins recorded as the market of a sane DEX gives them are small. -/
theorem recorded {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mine : l ∈ positions c p) :
    mm l (marketAt c l.market) ≤ 2 ^ 57 ∧ im l (marketAt c l.market) ≤ 2 ^ 57 := by
  obtain ⟨-, -, -, each⟩ := sane.2.1 p isP
  obtain ⟨isM, -, -, sides, flat, written, -⟩ := each l mine
  have sums := sane.1 [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) l.market isM
  exact margins_le l _ (sane.2.2.1 l.market isM).1
    (inside mine sides flat (fun h => (written h).1) sums.2.2.1 sums.2.2.2.1)

/-- A flat position records no margin. -/
theorem flat_none {c : Chain} {p : Pubkey} {l : Rec.Leg} (sums : SumsExact (c.acctOrEmpty p).data)
    (mine : l ∈ positions c p) (flat : l.side = SIDE_FLAT) : l.cachedMm = 0 ∧ l.cachedIm = 0 := by
  unfold positions at mine
  obtain ⟨j, small, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mine).1
  have h := sums.2.2.2 j (List.mem_range.mp small) (.inr flat)
  exact ⟨h.2.1, h.2.2⟩

private theorem sum_le_each (g : Nat → Nat) (b : Nat) : ∀ js : List Nat, (∀ j ∈ js, g j ≤ b) →
    (js.map g).sum ≤ js.length * b
  | [], _ => Nat.zero_le _
  | j :: js, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have first := h j List.mem_cons_self
    have rest := sum_le_each g b js fun k hk => h k (List.mem_cons_of_mem _ hk)
    omega

/-- The margin sums in a portfolio's header are at most `8 · 2 ^ 57`, so they are far below `2 ^ 64`. -/
theorem header_small {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) :
    (portfolioAt c p).totalMm.toNat ≤ 2 ^ 62 ∧ (portfolioAt c p).totalIm.toNat ≤ 2 ^ 62 := by
  obtain ⟨sums, -, -, each⟩ := sane.2.1 p isP
  unfold portfolioAt
  have all (g : Rec.Leg → UInt64) (small : ∀ l ∈ positions c p, (g l).toNat ≤ 2 ^ 57) :
      sumOf g (c.acctOrEmpty p).data ≤ 2 ^ 62 := by
    refine Nat.le_trans (sum_le_each _ (2 ^ 57) _ fun j hj => ?_) ?_
    · dsimp only
      split
      · exact Nat.zero_le _
      · rename_i taken
        exact small _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, hj, rfl⟩, decide_eq_true taken⟩)
    · rw [List.length_range]
      decide
  refine ⟨?_, ?_⟩
  · rw [sums.2.1]
    exact all _ fun l hl => (each l hl).2.2.2.2.2.2.2.1
  · rw [sums.2.2.1]
    exact all _ fun l hl => (each l hl).2.2.2.2.2.2.2.2

end Percolator.Core.Proofs.MarginBound
