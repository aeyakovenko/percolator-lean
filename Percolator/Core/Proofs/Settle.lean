import Percolator.Core.Audit.Plain
import Percolator.Core.Impl.Settle

/-! # What settling does, proved for every input that it accepts -/
namespace Percolator.Core.Impl

/-- Exact ceiling division `⌈a / d⌉` matching `mulDiv64Ceil` (0 when `a = 0` or `d = 0`). -/
def ceilDiv (a d : Nat) : Nat :=
  if a = 0 ∨ d = 0 then 0 else (a + d - 1) / d

end Percolator.Core.Impl

namespace Percolator.Core.Proofs.Settle

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator Percolator.Core.Impl.Settle

/-! ### Words -/

/-- The change of the index for one written contract, as the program takes it: `moved` of the pages. -/
def movedBy (k entryK factor : UInt64) : Int :=
  let exact := ((k.toNat : Int) - entryK.toNat) * FACTOR_ONE.toNat / factor.toNat
  if exact ≤ -(2 ^ 64 - 1) then -(2 ^ 128) else min exact (2 ^ 64 - 1)
/-- Gain (or loss, negative) of the position up to counter `k`, rounded down. -/
def accrued (k : UInt64) (x : Trader) : Int :=
  (x.qty.toNat : Int) * movedBy k x.entryK x.factor / (POS_SCALE.toNat * K_SCALE.toNat * PARTS.toNat)
/-- What `settle` and the margins need of a position: one that holds something was written at a factor above 0. -/
def Written (qty factor : UInt64) : Prop := qty = 0 ∨ 0 < factor.toNat
/-- The part of `accrued` that is booked: all of it, unless a number does not fit in 64 bits. A gain that does not
    fit is cut, which costs only the winner. -/
def booked (k : UInt64) (p : Pool) (x : Trader) : Int :=
  max (-(2 ^ 64 - 1)) (min (accrued k x) (2 ^ 64 - 1 - max p.owed.toNat x.unpaid.toNat))
def worth (x : Trader) : Int := x.cash.toNat + x.unpaid.toNat
export Percolator.Core.Impl (ceilDiv)
/-- The page's `ceilDiv` needs no case for 0. -/
theorem ceilDiv_eq (a d : Nat) : ceilDiv a d = (a + d - 1) / d := by
  unfold Percolator.Core.Impl.ceilDiv
  split
  · next h =>
    rcases h with rfl | rfl
    · rcases Nat.eq_zero_or_pos d with rfl | pos
      · rfl
      · exact (Nat.div_eq_of_lt (by omega)).symm
    · exact (Nat.div_zero _).symm
  · rfl
/-- Contracts of a position, rounded up. -/
def contractsNat (s : Side) (qty factor : UInt64) : Nat :=
  ceilDiv (qty.toNat * s.factor.toNat) (factor.toNat * PARTS.toNat)
/-- Margin at the rate `bps`: at least the minimum. -/
def marginNat (t : Terms) (s : Side) (qty factor bps : UInt64) : Nat :=
  if qty = 0 then 0
  else max t.minMargin.toNat
    (ceilDiv (ceilDiv (contractsNat s qty factor * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat)

/-! ### Numbers -/

theorem least_toNat (a b : UInt64) : (least a b).toNat = min a.toNat b.toNat := by
  unfold least
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega
theorem greatest_toNat (a b : UInt64) : (greatest a b).toNat = max a.toNat b.toNat := by
  unfold greatest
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
theorem add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat :=
  LeanSVM.Verify.MathAuto.toNat_add_eq h
theorem least_zero (a : UInt64) : least 0 a = 0 := by
  rw [← UInt64.toNat_inj, least_toNat]
  exact Nat.zero_min _
theorem most_toNat : most.toNat = 2 ^ 64 - 1 := rfl
theorem scale : LeanSVM.Verify.BPS_SCALE = BPS_DEN := rfl

theorem shareDown_ok {a b d q : UInt64} (hd : 0 < d.toNat) (h : (shareDown a b d).eval = .ok q) :
    q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) := by
  rw [shareDown, Scalar.eval_ite] at h
  split at h
  · rename_i hc
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, mulHi64_toNat] at hc
    have : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
      rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide)).mp hc
    obtain rfl := Except.ok.inj h
    rw [most_toNat]
    omega
  · have := mulDivFloor_exact h
    omega

theorem shareUp_ok {a b d q : UInt64} (hd : 0 < d.toNat) (h : (shareUp a b d).eval = .ok q) :
    q.toNat = min (2 ^ 64 - 1) (ceilDiv (a.toNat * b.toNat) d.toNat) := by
  simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨f, h1, h⟩ := h
  have e := shareDown_ok hd h1
  have hDiv := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
  have hMod := Nat.mod_lt (a.toNat * b.toNat) hd
  have hCeil : ceilDiv (a.toNat * b.toNat) d.toNat =
      a.toNat * b.toNat / d.toNat + if a.toNat * b.toNat % d.toNat = 0 then 0 else 1 := by
    simp only [ceilDiv_eq]
    generalize a.toNat * b.toNat = n at *
    generalize hq : n / d.toNat = m at *
    generalize n % d.toNat = r at *
    split
    · rw [Nat.add_zero, Nat.div_eq_iff hd]
      constructor <;> rw [Nat.mul_comm] at hDiv <;> omega
    · rw [Nat.div_eq_iff hd, Nat.add_mul]
      rw [Nat.mul_comm] at hDiv
      omega
  by_cases hm : f = most
  · simp only [hm, decide_true, Bool.true_or, ↓reduceIte] at h
    rw [← h, most_toNat]
    rw [hm, most_toNat] at e
    omega
  · have hlt : f.toNat < 2 ^ 64 - 1 := by
      have := f.toNat_lt
      have : f.toNat ≠ most.toNat := fun hh => hm (UInt64.toNat_inj.mp hh)
      rw [most_toNat] at this
      omega
    have hf : f.toNat = a.toNat * b.toNat / d.toNat := by omega
    have hExact : (f * d = a * b) ↔ a.toNat * b.toNat % d.toNat = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_mul, hf, Nat.mul_comm (_ / _)]
      have := d.toNat_lt
      generalize d.toNat * (a.toNat * b.toNat / d.toNat) = m at *
      omega
    rw [hCeil]
    simp only [hm, hExact, decide_false, Bool.false_or, decide_eq_true_eq] at h
    split at h
    · rename_i h0
      rw [← h, ite_eq_left h0]
      omega
    · rename_i h0
      rw [← h, ite_eq_right h0, add_toNat (by have : (1 : UInt64).toNat = 1 := rfl; omega)]
      have : (1 : UInt64).toNat = 1 := rfl
      omega

/-- Rounding a negative number down is rounding its size up. -/
theorem neg_ediv (a d : Nat) (pos : 0 < d) : (-(a : Int)) / (d : Int) = -((ceilDiv a d : Nat) : Int) := by
  rw [ceilDiv_eq]
  have split := Nat.div_add_mod (a + d - 1) d
  have less := Nat.mod_lt (a + d - 1) pos
  generalize (a + d - 1) / d = q at split ⊢
  refine ((Int.ediv_emod_unique (r := ((d * q : Nat) : Int) - a) (by omega)).mpr ⟨?_, by omega, by omega⟩).1
  rw [Int.mul_neg, ← Int.natCast_mul]
  omega

/-- The index rose: the change of one written contract is rounded down. -/
theorem movedBy_up {k entryK factor : UInt64} (h : entryK.toNat ≤ k.toNat) :
    movedBy k entryK factor =
      ((min (2 ^ 64 - 1) ((k.toNat - entryK.toNat) * FACTOR_ONE.toNat / factor.toNat) : Nat) : Int) := by
  have e : ((k.toNat : Int) - entryK.toNat) = ((k.toNat - entryK.toNat : Nat) : Int) := by omega
  unfold movedBy
  dsimp only
  rw [e, ← Int.natCast_mul, ← Int.natCast_ediv]
  generalize (k.toNat - entryK.toNat) * FACTOR_ONE.toNat / factor.toNat = n
  split <;> omega

theorem movedBy_same (k factor : UInt64) : movedBy k k factor = 0 := by
  rw [movedBy_up (Nat.le_refl _), Nat.sub_self, Nat.zero_mul, Nat.zero_div]
  omega

/-- The index fell: the change is rounded up, and one that does not fit is a loss without end. -/
theorem movedBy_down {k entryK factor : UInt64} (h : k.toNat ≤ entryK.toNat) (pos : 0 < factor.toNat) :
    movedBy k entryK factor =
      (let n := ceilDiv ((entryK.toNat - k.toNat) * FACTOR_ONE.toNat) factor.toNat
       if 2 ^ 64 - 1 ≤ n then -(2 ^ 128) else -(n : Int)) := by
  have e : ((k.toNat : Int) - entryK.toNat) = -((entryK.toNat - k.toNat : Nat) : Int) := by omega
  unfold movedBy
  dsimp only
  rw [e, Int.neg_mul, ← Int.natCast_mul, neg_ediv _ _ pos]
  generalize ceilDiv ((entryK.toNat - k.toNat) * FACTOR_ONE.toNat) factor.toNat = n
  split <;> split <;> omega

/-- Everything is booked if it fits. -/
theorem booked_eq {k : UInt64} {p : Pool} {x : Trader}
    (h : p.owed.toNat + x.unpaid.toNat + (accrued k x).natAbs < 2 ^ 64) : booked k p x = accrued k x := by
  unfold booked
  generalize accrued k x = a at *
  omega

/-! ### The parts -/

/-- Money and claims are only moved between the market and this trader, and lent cross-margin buffer is remembered.
    `gain` is what the trader's worth changes by. -/
structure Moves (lendBps newMoney : UInt64) (p p' : Pool) (x x' : Trader) (gain : Int) : Prop where
  size : x'.qty = x.qty ∧ x'.factor = x.factor
  worth : worth x' = worth x + gain
  claims : x'.unpaid.toNat ≤ (x.unpaid.toNat + gain).toNat
  money : p'.cash.toNat + p'.crossMarginBuffer.toNat + x'.cash.toNat =
      p.cash.toNat + p.crossMarginBuffer.toNat + x.cash.toNat
  owed : p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat
  lent : p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat
  limit : p'.lent.toNat ≤
    max p.lent.toNat ((min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) - newMoney.toNat) * lendBps.toNat /
      BPS_DEN.toNat)

/-- What is won (`got`) or lost, and how it is booked. -/
theorem settle_split {k : UInt64} {p p' : Pool} {x x' : Trader} {unpayable : UInt64} (written : Written x.qty x.factor)
    (h : (settle k p x).eval = .ok (p', x', unpayable)) :
    ∃ got lost owed : UInt64, booked k p x = got.toNat - lost.toNat ∧ (got.toNat = 0 ∨ lost.toNat = 0) ∧
      p.owed.toNat + got.toNat < 2 ^ 64 ∧ x.unpaid.toNat + got.toNat < 2 ^ 64 ∧
      let gains := x.unpaid + got
      let fromGains := least lost gains
      let fromCash := least (lost - fromGains) x.cash
      (checkedSub (p.owed + got) fromGains).eval = .ok owed ∧ (collect { p with owed } fromCash).eval = .ok p' ∧
      x' = { x with cash := x.cash - fromCash, entryK := k, unpaid := gains - fromGains } ∧
      unpayable = lost - fromGains - fromCash := by
  simp only [settle, Scalar.eval_ok_bind] at h
  obtain ⟨up, hu, down, hn, won, h1, low, h2, owed, h3, p1, h4, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hd : 0 < (POS_SCALE * K_SCALE * PARTS).toNat := by decide
  have dIs : (POS_SCALE * K_SCALE * PARTS).toNat = 10000000000000000 := by decide
  have dInt : ((POS_SCALE.toNat : Int) * K_SCALE.toNat * PARTS.toNat) = 10000000000000000 := by decide
  have e1 := shareDown_ok hd h1
  have e2 := shareUp_ok hd h2
  have z : (0 : UInt64).toNat = 0 := rfl
  have zero : ceilDiv 0 10000000000000000 = 0 := by decide
  generalize lostIs : (if down = most then (if x.qty = 0 then 0 else most) else low) = lost at h3 h4 ⊢
  have b1 := p.owed.toNat_lt
  have b2 := x.unpaid.toNat_lt
  have g1 := greatest_toNat p.owed x.unpaid
  have r1 := sub_toNat (a := most) (b := greatest p.owed x.unpaid) (by rw [most_toNat]; omega)
  rw [most_toNat] at r1
  have w1 := least_toNat won (most - greatest p.owed x.unpaid)
  rw [dIs] at e1 e2
  -- the booked number is what was won less what was lost, and one of the two is 0
  have main : booked k p x = (least won (most - greatest p.owed x.unpaid)).toNat - (lost.toNat : Int) ∧
      ((least won (most - greatest p.owed x.unpaid)).toNat = 0 ∨ lost.toNat = 0) := by
    generalize least won (most - greatest p.owed x.unpaid) = got at w1 ⊢
    unfold booked accrued
    rw [dInt]
    rcases written with none | pos
    · have q : x.qty.toNat = 0 := by rw [none, z]
      rw [q] at e1 e2 ⊢
      rw [Nat.zero_mul] at e1 e2
      rw [Nat.zero_div] at e1
      rw [zero] at e2
      have l : lost.toNat = 0 := by
        rw [← lostIs, ite_eq_left none]
        split
        · exact z
        · omega
      rw [Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
      omega
    have hf : 0 < x.factor.toNat := pos
    have u := shareDown_ok hf hu
    have v := shareUp_ok hf hn
    rw [excess_toNat] at u v
    rcases Nat.le_total x.entryK.toNat k.toNat with rose | fell
    · have flat : x.entryK.toNat - k.toNat = 0 := by omega
      have c : ceilDiv (0 * FACTOR_ONE.toNat) x.factor.toNat = 0 := by rw [Nat.zero_mul, ceilDiv_eq]; 
                                                                        exact Nat.div_eq_of_lt (by omega)
      rw [flat, c] at v
      have dn : down.toNat = 0 := by omega
      have notMost : down ≠ most := fun hh => by rw [hh, most_toNat] at dn; omega
      rw [dn, Nat.mul_zero, zero] at e2
      have l : lost.toNat = 0 := by rw [← lostIs, ite_eq_right notMost]; omega
      rw [movedBy_up rose, ← u, ← Int.natCast_mul]
      generalize x.qty.toNat * up.toNat = n at e1 ⊢
      omega
    · have flat : k.toNat - x.entryK.toNat = 0 := by omega
      rw [flat, Nat.zero_mul, Nat.zero_div] at u
      have u0 : up.toNat = 0 := by omega
      rw [u0, Nat.mul_zero, Nat.zero_div] at e1
      have w0 : won.toNat = 0 := by omega
      rw [movedBy_down fell hf]
      dsimp only
      generalize ceilDiv ((x.entryK.toNat - k.toNat) * FACTOR_ONE.toNat) x.factor.toNat = c at v ⊢
      by_cases big : 2 ^ 64 - 1 ≤ c
      · have isMost : down = most := UInt64.toNat_inj.mp (by rw [most_toNat]; omega)
        rw [ite_eq_left big]
        by_cases none : x.qty = 0
        · have q : x.qty.toNat = 0 := by rw [none, z]
          have l : lost.toNat = 0 := by rw [← lostIs, ite_eq_left isMost, ite_eq_left none, z]
          rw [q, Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
          omega
        · have q : x.qty.toNat ≠ 0 := fun hh => none (UInt64.toNat_inj.mp hh)
          have l : lost.toNat = 2 ^ 64 - 1 := by rw [← lostIs, ite_eq_left isMost, ite_eq_right none, most_toNat]
          have far : (x.qty.toNat : Int) * -(2 ^ 128) / 10000000000000000 ≤ -18446744073709551615 := by
            refine Int.le_trans (Int.ediv_le_ediv (b := -(2 ^ 128)) (by decide) ?_) (by decide)
            have := Int.mul_le_mul_of_nonpos_right (c := -(2 ^ 128 : Int))
              (show (1 : Int) ≤ x.qty.toNat by omega) (by decide)
            rwa [Int.one_mul] at this
          generalize (x.qty.toNat : Int) * -(2 ^ 128) / 10000000000000000 = far' at far ⊢
          omega
      · rw [ite_eq_right big]
        have dn : down.toNat = c := by omega
        have notMost : down ≠ most := fun hh => by rw [hh, most_toNat] at dn; omega
        rw [dn] at e2
        have l : lost.toNat = min (2 ^ 64 - 1) (ceilDiv (x.qty.toNat * c) 10000000000000000) := by
          rw [← lostIs, ite_eq_right notMost]
          exact e2
        rw [Int.mul_neg, ← Int.natCast_mul]
        have down' := neg_ediv (x.qty.toNat * c) 10000000000000000 (by decide)
        rw [show ((10000000000000000 : Nat) : Int) = 10000000000000000 from rfl] at down'
        rw [down']
        generalize ceilDiv (x.qty.toNat * c) 10000000000000000 = m at l ⊢
        omega
  refine ⟨least won (most - greatest p.owed x.unpaid), lost, owed, main.1, main.2, ?_, ?_, h3, h4, rfl, rfl⟩
  all_goals omega

/-- Settling books the gain or loss. Only a trader who has nothing left keeps a part of a loss unpaid. -/
theorem settle_ok {k : UInt64} {p p' : Pool} {x x' : Trader} {unpayable : UInt64} (lendBps newMoney : UInt64)
    (written : Written x.qty x.factor)
    (h : (settle k p x).eval = .ok (p', x', unpayable)) :
    Moves lendBps newMoney p p' x x' (booked k p x + unpayable.toNat) ∧ x'.entryK = k ∧
    (0 < unpayable.toNat → x'.cash.toNat = 0 ∧ x'.unpaid.toNat = 0) := by
  obtain ⟨got, lost, owed, hBooked, hOther, r1, r2, h3, h4, rfl, rfl⟩ := settle_split written h
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h4
  obtain ⟨ins, h4, wait, h5, rfl⟩ := h4
  rw [hBooked]
  clear hBooked h
  have a1 := add_toNat (a := x.unpaid) (b := got) (by omega)
  have a2 := add_toNat (a := p.owed) (b := got) (by omega)
  obtain ⟨l3, -, e3⟩ := checkedSub_exact h3
  have e4 := (checkedAdd_exact h4).2.2
  have e5 := (checkedAdd_exact h5).2.2
  have m1 := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := lost) (b := least lost (x.unpaid + got)) (by omega)
  have s4 := sub_toNat (a := x.unpaid + got) (b := least lost (x.unpaid + got)) (by omega)
  generalize least lost (x.unpaid + got) = fromGains at *
  have m2 := least_toNat (lost - fromGains) x.cash
  have s2 := sub_toNat (a := lost - fromGains) (b := least (lost - fromGains) x.cash) (by omega)
  have s5 := sub_toNat (a := x.cash) (b := least (lost - fromGains) x.cash) (by omega)
  generalize least (lost - fromGains) x.cash = fromCash at *
  have m3 := least_toNat fromCash p.lent
  have s3 := sub_toNat (a := p.lent) (b := least fromCash p.lent) (by omega)
  have s6 := sub_toNat (a := fromCash) (b := least fromCash p.lent) (by omega)
  refine ⟨⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · dsimp only [worth]
    omega
  all_goals
    dsimp only
    omega

/-- Settling alone never raises cash or lent cross-margin buffer. -/
theorem cash_le {k : UInt64} {p p' : Pool} {x x' : Trader} {unpayable : UInt64}
    (h : (settle k p x).eval = .ok (p', x', unpayable)) :
    x'.cash.toNat ≤ x.cash.toNat ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [settle, collect, Scalar.eval_ok_bind] at h
  obtain ⟨up, -, down, -, won, h1, low, h2, owed, h3, p1, ⟨ins, h4, wait, h5, hp⟩, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h hp
  subst hp
  obtain ⟨rfl, rfl, rfl⟩ := h
  dsimp only
  generalize (if down = most then (if x.qty = 0 then 0 else most) else low) - _ = a
  have m1 := least_toNat a x.cash
  have s1 := sub_toNat (a := x.cash) (b := least a x.cash) (by omega)
  have m2 := least_toNat (least a x.cash) p.lent
  have s2 := sub_toNat (a := p.lent) (b := least (least a x.cash) p.lent) (by omega)
  omega

/-- `Impl.Settle.payable` in plain numbers. -/
theorem payable_toNat (inPart a : Bool) (p : Pool) (m u : UInt64) : (payable inPart a p m u).toNat =
    if a = true ∧ p.owed.toNat ≤ m.toNat then u.toNat
    else if a = true ∧ inPart = true then p.cash.toNat - (p.owed.toNat - u.toNat) else 0 := by
  have part : (excess p.cash (excess p.owed u)).toNat = p.cash.toNat - (p.owed.toNat - u.toNat) := by
    rw [excess_toNat, excess_toNat]
  have z : (0 : UInt64).toNat = 0 := rfl
  unfold payable
  cases a
  · simp
  by_cases h : p.owed ≤ m
  · simp [h, UInt64.le_iff_toNat_le.mp h]
  · have h' : ¬ p.owed.toNat ≤ m.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    cases inPart <;> simp [h, h', part]

/-- A trade pays in full or not at all. -/
theorem payable_full (a : Bool) (p : Pool) (m u : UInt64) :
    payable false a p m u = if (a && decide (p.owed ≤ m)) = true then u else 0 := by
  unfold payable
  cases a <;> simp

theorem payGains_ok {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader}
    (h : (payGains inPart t p x).eval = .ok (p', x')) :
    Moves t.lendBps t.newMoney p p' x x' 0 ∧ x'.entryK = x.entryK ∧ (t.active = false ∨ x.unpaid = 0 → p' = p ∧ x' = x) := by
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind] at h
  obtain ⟨funds, ⟨limit, h2, h3⟩, ins, h4, owed, h5, cash, h6, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have b1 := p.crossMarginBuffer.toNat_lt
  have b2 := p.lent.toNat_lt
  have r1 := sub_toNat (a := most) (b := p.crossMarginBuffer) (by rw [most_toNat]; omega)
  rw [most_toNat] at r1
  have r2 := least_toNat p.lent (most - p.crossMarginBuffer)
  have e1 := add_toNat (a := p.crossMarginBuffer) (b := least p.lent (most - p.crossMarginBuffer)) (by omega)
  have e2 := (mulDivFloor_exact h2).2.2.1
  have hAll : (excess (p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)) t.newMoney).toNat ≤
      min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) - t.newMoney.toNat := by
    rw [excess_toNat]
    omega
  have hLim : limit.toNat ≤
      (min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) - t.newMoney.toNat) * t.lendBps.toNat /
        BPS_DEN.toNat := by
    rw [e2, scale]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hAll)
  have e3 := (checkedAdd_exact h3).2.2
  obtain ⟨l4, -, e4⟩ := checkedSub_exact h4
  obtain ⟨l5, -, e5⟩ := checkedSub_exact h5
  have e6 := (checkedAdd_exact h6).2.2
  have m1 := least_toNat p.crossMarginBuffer (excess limit p.lent)
  rw [excess_toNat] at m1
  have hf : p.cash.toNat ≤ funds.toNat := by omega
  have part : (excess p.cash (excess p.owed x.unpaid)).toNat = p.cash.toNat - (p.owed.toNat - x.unpaid.toNat) := by
    rw [excess_toNat, excess_toNat]
  have hNone : t.active = false ∨ x.unpaid = 0 → payable inPart t.active p funds x.unpaid = 0 := by
    rintro (h | h)
    · simp [payable, h]
    · unfold payable
      split
      · rfl
      split
      · exact h
      split
      · rename_i hc _
        refine UInt64.toNat_inj.mp ?_
        rw [part, h, show (0 : UInt64).toNat = 0 from rfl]
        rw [UInt64.le_iff_toNat_le] at hc
        omega
      · rfl
  have hPaid : (payable inPart t.active p funds x.unpaid).toNat ≤ x.unpaid.toNat ∧
      ((payable inPart t.active p funds x.unpaid).toNat ≤ p.cash.toNat ∨ p.owed.toNat ≤ funds.toNat) := by
    unfold payable
    split
    · simp
    split
    · rename_i hc
      exact ⟨Nat.le_refl _, .inr (UInt64.le_iff_toNat_le.mp hc)⟩
    split
    · rename_i hc _
      rw [UInt64.le_iff_toNat_le] at hc
      rw [part]
      omega
    · simp
  generalize payable inPart t.active p funds x.unpaid = paid at *
  obtain ⟨hLe, hPaid⟩ := hPaid
  have m2 := least_toNat paid p.cash
  have s1 := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
  have s2 := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
  have s3 := sub_toNat (a := x.unpaid) (b := paid) hLe
  refine ⟨⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  case refine_7 =>
    intro hh
    have h0 := hNone hh
    subst h0
    have z : least 0 p.cash = 0 := least_zero p.cash
    obtain rfl : ins = p.crossMarginBuffer := by rw [(checkedSub_exact h4).2.1, z]; simp
    obtain rfl : owed = p.owed := by rw [(checkedSub_exact h5).2.1]; simp
    obtain rfl : cash = x.cash := by rw [(checkedAdd_exact h6).2.1]; simp
    simp [z]
  all_goals
    have s4 := add_toNat (a := p.lent) (b := paid - least paid p.cash) (by have := limit.toNat_lt; omega)
    dsimp only [worth]
    omega

theorem Moves.trans {b y : UInt64} {p p' p'' : Pool} {x x' x'' : Trader} {g : Int} (h : Moves b y p p' x x' g)
    (h' : Moves b y p' p'' x' x'' 0) : Moves b y p p'' x x'' g := by
  obtain ⟨a, w, c, m, o, l, u⟩ := h
  obtain ⟨a', w', c', m', o', l', u'⟩ := h'
  rw [l] at u'
  exact ⟨⟨a'.1.trans a.1, a'.2.trans a.2⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem shareOfValue_ok {mark n bps r : UInt64} (h : (shareOfValue mark n bps).eval = .ok r) :
    r.toNat = ceilDiv (ceilDiv (n.toNat * mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat := by
  simp only [shareOfValue, Scalar.eval_ok_bind] at h
  obtain ⟨v, h1, h2⟩ := h
  rw [(mulDivCeil_exact h2).2.2.1, (mulDivCeil_exact h1).2.2.1, scale, ceilDiv_eq, ceilDiv_eq]

/-- Rounding up twice is rounding up once. -/
theorem ceilDiv_ceilDiv (a b c : Nat) (hb : 0 < b) (hc : 0 < c) : ceilDiv (ceilDiv a b) c = ceilDiv a (b * c) := by
  have le : ∀ (a d n : Nat), 0 < d → (ceilDiv a d ≤ n ↔ a ≤ n * d) := fun a d n hd => by
    rw [ceilDiv_eq, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
    omega
  have : ∀ n, ceilDiv (ceilDiv a b) c ≤ n ↔ ceilDiv a (b * c) ≤ n := fun n => by
    rw [le _ _ _ hc, le _ _ _ hb, le _ _ _ (Nat.mul_pos hb hc), Nat.mul_assoc, Nat.mul_comm c b]
  exact Nat.le_antisymm ((this _).mpr (Nat.le_refl _)) ((this _).mp (Nat.le_refl _))

theorem contractsDown_ok {side qty factor r : UInt64} (written : Written qty factor)
    (h : (contractsDown side qty factor).eval = .ok r) :
    r.toNat = qty.toNat * side.toNat / (factor.toNat * PARTS.toNat) := by
  simp only [contractsDown, partsAt, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨parts, h1, rfl⟩ := h
  have e := (mulDivFloor_exact h1).2.2.1
  have g := greatest_toNat factor 1
  rw [UInt64.toNat_div, e]
  rcases written with rfl | pos
  · simp
  · have : (greatest factor 1).toNat = factor.toNat := by
      have o : (1 : UInt64).toNat = 1 := rfl
      omega
    rw [this, Nat.div_div_eq_div_mul]

theorem contractsOf_ok {s : Side} {qty factor r : UInt64} (written : Written qty factor)
    (h : (contractsOf s qty factor).eval = .ok r) : r.toNat = contractsNat s qty factor := by
  rw [contractsOf, Scalar.eval_ite] at h
  unfold contractsNat
  have parts : 0 < PARTS.toNat := by decide
  have o : (1 : UInt64).toNat = 1 := rfl
  by_cases none : qty = 0
  · simp only [none, decide_true, ↓reduceIte] at h
    obtain rfl := Except.ok.inj h
    rw [none, ceilDiv_eq, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
    rcases Nat.eq_zero_or_pos (factor.toNat * PARTS.toNat) with h0 | h0
    · rw [h0, Nat.div_zero]
    · exact (Nat.div_eq_of_lt (by omega)).symm
  have pos : 0 < factor.toNat := written.resolve_left none
  simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte, Scalar.eval_ok_bind] at h
  obtain ⟨n, h1, h2⟩ := h
  rw [(mulDivCeil_exact h2).2.2.1, o, Nat.mul_one, ← ceilDiv_eq, ← ceilDiv_ceilDiv _ _ _ pos parts]
  congr 1
  rw [Scalar.eval_ite] at h1
  split at h1
  · rename_i same
    obtain rfl := Except.ok.inj h1
    rw [decide_eq_true_eq] at same
    rw [same, ceilDiv_eq, Nat.add_sub_assoc pos, Nat.mul_comm, Nat.mul_add_div pos,
      Nat.div_eq_of_lt (show factor.toNat - 1 < factor.toNat by omega), Nat.add_zero]
  · rw [(mulDivCeil_exact h1).2.2.1, ceilDiv_eq]

theorem marginFor_ok {t : Terms} {s : Side} {qty factor n bps r : UInt64} (hn : n.toNat = contractsNat s qty factor)
    (h : (marginFor t qty n bps).eval = .ok r) : r.toNat = marginNat t s qty factor bps := by
  simp only [marginFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨a, h1, rfl⟩ := h
  have e1 := shareOfValue_ok h1
  rw [hn] at e1
  unfold marginNat
  split
  · rfl
  · rw [greatest_toNat, e1, Nat.max_comm]

theorem setMargins_ok {t : Terms} {s : Side} {x x' : Trader} (written : Written x.qty x.factor)
    (h : (setMargins t s x).eval = .ok x') :
    x' = { x with mm := x'.mm, im := x'.im } ∧ x'.mm.toNat = marginNat t s x.qty x.factor t.mmBps ∧
    x'.im.toNat = marginNat t s x.qty x.factor t.imBps := by
  simp only [setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨n, h1, mm, h2, im, h3, rfl⟩ := h
  exact ⟨rfl, marginFor_ok (contractsOf_ok written h1) h2, marginFor_ok (contractsOf_ok written h1) h3⟩

/-! ### Bringing one position up to date -/

/-- What `refresh` did to a trader and to the market. `p` and `x` are before, `'` is after. -/
structure Refreshed (t : Terms) (s : Side) (p p' : Pool) (x x' : Trader) (unpayable : UInt64) : Prop where
  /-- The trader keeps the position. It is worth the booked gain more, or the loss less; what the trader cannot pay is
      the third result, and then nothing is left. -/
  moves : Moves t.lendBps t.newMoney p p' x x' (booked s.k p x + unpayable.toNat)
  broke : 0 < unpayable.toNat → x'.cash.toNat = 0 ∧ x'.unpaid.toNat = 0
  /-- Nothing is left to settle: doing it again books nothing. -/
  settled : x'.entryK = s.k ∧ accrued s.k x' = 0
  /-- Cash falls only by a loss, and never while the position gained. -/
  cash : x.cash.toNat ≤ x'.cash.toNat + (-booked s.k p x).toNat
  /-- While the market winds down no gain is paid and no cross-margin buffer is lent. -/
  windDown : t.active = false → x'.cash.toNat ≤ x.cash.toNat ∧ p'.lent.toNat ≤ p.lent.toNat
  margins : x'.mm.toNat = marginNat t s x.qty x.factor t.mmBps ∧ x'.im.toNat = marginNat t s x.qty x.factor t.imBps

theorem refresh_ok {t : Terms} {s : Side} {p p' : Pool} {x x' : Trader} {unpayable : UInt64}
    (written : Written x.qty x.factor)
    (h : (refresh t s p x).eval = .ok (p', x', unpayable)) : Refreshed t s p p' x x' unpayable := by
  simp only [refresh, Scalar.eval_ok_bind] at h
  obtain ⟨⟨p1, x1, u⟩, h1, ⟨p2, x2⟩, h2, x3, h3, h⟩ := h
  dsimp only at h h2 h3
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨m1, k1, b1⟩ := settle_ok t.lendBps t.newMoney written h1
  obtain ⟨m2, k2, w2⟩ := payGains_ok h2
  have m := m1.trans m2
  obtain ⟨e, mm, im⟩ := setMargins_ok (x := x2) (by rw [m.size.1, m.size.2]; exact written) h3
  have hc : x3.cash = x2.cash := by rw [e]
  have hu : x3.unpaid = x2.unpaid := by rw [e]
  have hn : x3.qty = x2.qty ∧ x3.factor = x2.factor := by rw [e]; exact ⟨rfl, rfl⟩
  have hk : x3.entryK = s.k := by rw [e]; exact k2.trans k1
  rw [m.size.1, m.size.2] at mm im
  refine ⟨⟨⟨hn.1.trans m.size.1, hn.2.trans m.size.2⟩, by rw [← m.worth, worth, worth, hc, hu], hu ▸ m.claims, hc ▸ m.money, hu ▸ m.owed, m.lent,
    m.limit⟩, ?_, ⟨hk, by rw [accrued, hk, movedBy_same, Int.mul_zero, Int.zero_ediv]⟩, ?_, ?_, mm, im⟩
  · intro h0
    have := w2 (.inr (UInt64.toNat_inj.mp (b1 h0).2))
    rw [hc, hu, this.2]
    exact b1 h0
  · rw [hc]
    have := m1.worth
    have := m1.claims
    have := m2.worth
    have := m2.claims
    unfold worth at *
    omega
  · intro h0
    obtain ⟨rfl, rfl⟩ := w2 (.inl h0)
    rw [hc]
    have := m1.money
    have := m1.lent
    have := cash_le h1
    exact this

/-- Of the cash, `least mm cash` is locked. This is what moving money between the free and the locked part gives. -/
theorem lock_split (lock free mm : Nat) :
    (if mm < lock then mm else lock + min (mm - lock) free) = min mm (lock + free) := by
  split <;> omega

end Percolator.Core.Proofs.Settle
