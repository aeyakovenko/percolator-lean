import Percolator.Core.Proofs.TakeoverWorks

/-! # Nobody is blocked: the hand-over at the mark -/
namespace Percolator.Core.Proofs.TakeoverFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side shareOfValue greatest excess contractsDown)
open Percolator.Core.Impl.TradeStep (Terms movePremium)
open Percolator.Core.Impl.TradeMoney (Split split pay)
open Percolator.Core.Impl.TradeFill (Book Position Tally Order fill pick place recount count)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.TradeBook
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill
open Percolator.Core.Proofs.TradeReduces (place_works InLimits asTrader)

theorem add_zero_works (x e : UInt64) : (checkedAdd x 0 e).eval = .ok x := by
  have := add_works (a := x) (b := 0) (by have := x.toNat_lt; have : (0 : UInt64).toNat = 0 := rfl; omega) e
  rwa [UInt64.add_zero] at this

/-- The size rounded up is found, and holds the size rounded down. -/
theorem size_works {s : Side} {qty factor : UInt64} (written : Written qty factor)
    (inside : qty.toNat * s.factor.toNat ≤ s.contracts.toNat * (factor.toNat * PARTS.toNat))
    (few : s.contracts.toNat ≤ 10 ^ 13) : ∃ n, (Impl.Settle.contractsOf s qty factor).eval = .ok n := by
  unfold Impl.Settle.contractsOf
  rw [Scalar.eval_ite]
  split
  · exact ⟨0, rfl⟩
  next h =>
  rw [decide_eq_true_eq] at h
  have pos : 0 < factor.toNat := written.resolve_left h
  have million : PARTS.toNat = 10 ^ 6 := rfl
  have whole : qty.toNat * s.factor.toNat ≤ s.contracts.toNat * PARTS.toNat * factor.toNat := by
    rw [Nat.mul_assoc, Nat.mul_comm PARTS.toNat]
    exact inside
  have small : s.contracts.toNat * PARTS.toNat < 2 ^ 64 := by
    rw [million]
    omega
  have up {a d b : Nat} (hd : 0 < d) (le : a ≤ b * d) : Proofs.Settle.ceilDiv a d ≤ b := by
    rw [Proofs.Settle.ceilDiv_eq]
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
    rw [Nat.succ_mul]
    omega
  have works {a b d : UInt64} {n : Nat} (hd : 0 < d.toNat) (le : a.toNat * b.toNat ≤ n * d.toNat)
      (lt : n < 2 ^ 64) : ∃ v, (mulDivCeil a b d).eval = .ok v ∧ v.toNat ≤ n := by
    have c := up hd le
    rw [Proofs.Settle.ceilDiv_eq] at c
    have fits := Nat.lt_of_le_of_lt c lt
    exact ⟨_, (mulDivCeil_eval_ok_iff ..).mpr ⟨hd, fits, rfl, UInt64.toNat_ofNat_of_lt' fits⟩,
      (UInt64.toNat_ofNat_of_lt' fits).symm ▸ c⟩
  have parts : ∃ v, (Scalar.ite (s.factor = factor) (Scalar.pure qty) (mulDivCeil qty s.factor factor)).eval =
      .ok v ∧ v.toNat ≤ s.contracts.toNat * PARTS.toNat := by
    rw [Scalar.eval_ite]
    split
    · next e =>
      rw [decide_eq_true_eq] at e
      rw [e] at whole
      exact ⟨qty, rfl, Nat.le_of_mul_le_mul_right whole pos⟩
    · exact works pos whole small
  obtain ⟨v, h1, b1⟩ := parts
  have one : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨n, h2, -⟩ := works (a := v) (b := 1) (d := PARTS) (n := s.contracts.toNat) (by decide)
    (by rw [one, Nat.mul_one]; exact b1) s.contracts.toNat_lt
  exact ⟨n, by simp only [Scalar.eval_ok_bind]; exact ⟨v, h1, h2⟩⟩

/-- The fee never refuses. -/
theorem feeFor_works {t : Terms} {feeBps held lock qty : UInt64} (rate : feeBps.toNat ≤ 10 ^ 4)
    (value : qty.toNat * t.mark.toNat ≤ 10 ^ 23) (pos : 0 < held.toNat) (le : qty.toNat ≤ held.toNat) :
    ∃ fee, (Impl.Takeover.feeFor t feeBps held lock qty).eval = .ok fee := by
  have e6 : POS_SCALE.toNat = 10 ^ 6 := rfl
  obtain ⟨v, h1⟩ := floor_works (a := qty) (b := t.mark) (d := POS_SCALE) (by decide) (by rw [e6]; omega)
  have ev := (mulDivFloor_exact h1).2.2.1
  rw [e6] at ev
  have small : v.toNat * feeBps.toNat ≤ 10 ^ 17 * 10 ^ 4 := Nat.mul_le_mul (by omega) rate
  have lt : v.toNat * feeBps.toNat / 10000 < 2 ^ 64 := by omega
  have h2 := (bpsFloor_eval_ok_iff v feeBps _).mpr ⟨lt, rfl, ofNat_toNat lt⟩
  obtain ⟨share, h4⟩ := floor_works (a := lock) (b := qty) pos (Nat.lt_of_le_of_lt
    (Nat.div_le_of_le_mul (by rw [Nat.mul_comm held.toNat]; exact Nat.mul_le_mul_left _ le)) lock.toNat_lt)
  simp only [Impl.Takeover.feeFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, v, h1, _, h2, share, h4, rfl⟩

/-- A share of nothing is nothing. -/
theorem free_share {mark n : UInt64} (value : n.toNat * mark.toNat ≤ 10 ^ 23) :
    (shareOfValue mark n 0).eval = .ok 0 := by
  obtain ⟨w, h1⟩ := ceil_works (a := n) (b := mark) (d := POS_SCALE) (by decide) (by
    rw [show POS_SCALE.toNat = 1000000 from rfl]
    simp only [Proofs.Settle.ceilDiv_eq]
    omega)
  simp only [shareOfValue, Scalar.eval_ok_bind]
  refine ⟨w, h1, (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩⟩ <;>
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero] <;> decide

/-- At the mark and without a fee nobody pays anything, and the premium average stays. -/
theorem pay_free {t : Terms} {s : Split} {qty contracts fees premium : UInt64} (free : t.feeBps = 0)
    (whole : ∀ buyer, (s.charged buyer).toNat * t.mark.toNat ≤ 10 ^ 23) :
    (pay t s qty t.mark contracts fees premium).eval = .ok ⟨0, 0, 0, 0, fees, premium⟩ := by
  have none_ : excess t.mark t.mark + excess t.mark t.mark = 0 := by
    unfold excess
    simp
  have h1 : (mulDivCeil qty 0 POS_SCALE).eval = .ok 0 := by
    refine (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩ <;>
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero] <;> decide
  simp only [pay, none_, free, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨0, h1, 0, free_share (whole true), 0, free_share (whole false), 0, ?_, 0, ?_, 0, add_zero_works _ _, fees,
    add_zero_works _ _, ?_⟩
  · simpa using add_zero_works 0 _
  · simpa using add_zero_works 0 _
  · simp [movePremium, free]

/-- What is written for a position fits on its side. -/
def Sized (side : Side) (x : UInt64) : Prop :=
  x = 0 ∨ (0 < side.factor.toNat ∧ x.toNat ≤ side.contracts.toNat * PARTS.toNat)

/-- The side of one written position fits what `place` asks. -/
theorem side_fits {t : Terms} {m : Book} {long short : UInt64} (one : long = 0 ∨ short = 0)
    (oi : (m.long.contracts.toNat ≤ 10 ^ 13 ∧ m.long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) ∧
      (m.short.contracts.toNat ≤ 10 ^ 13 ∧ m.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23))
    (sL : Sized m.long long) (sS : Sized m.short short) :
    (sideOf m long short).contracts.toNat ≤ 10 ^ 13 ∧
      (sideOf m long short).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      Written (long + short) (sideOf m long short).factor ∧
      contractsNat (sideOf m long short) (long + short) (sideOf m long short).factor ≤
        (sideOf m long short).contracts.toNat := by
  have eP : PARTS.toNat = 1000000 := rfl
  have fits {side : Side} {x : UInt64} (h : Sized side x) :
      Written x side.factor ∧ contractsNat side x side.factor ≤ side.contracts.toNat := by
    rcases h with rfl | ⟨pos, le⟩
    · refine ⟨.inl rfl, ?_⟩
      unfold contractsNat
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul]
      simp [Percolator.Core.Impl.ceilDiv]
    refine ⟨.inr pos, ?_⟩
    unfold contractsNat
    refine TakeoverHelps.ceil_le (Nat.mul_pos pos (by decide)) (Nat.le_trans (Nat.mul_le_mul_right _ le)
      (Nat.le_of_eq ?_))
    ac_rfl
  unfold sideOf
  simp only [pick_eq]
  by_cases l : long = 0
  · by_cases sh : short = 0
    · subst l sh
      simp only [↓reduceIte]
      exact ⟨oi.2.1, oi.2.2, .inl rfl, by
        unfold contractsNat
        rw [show ((0 : UInt64) + 0).toNat = 0 from rfl, Nat.zero_mul]
        simp [Percolator.Core.Impl.ceilDiv]⟩
    subst l
    simp only [↓reduceIte, sh, UInt64.zero_add]
    exact ⟨oi.2.1, oi.2.2, (fits sS).1, (fits sS).2⟩
  have sh := one.resolve_left l
  subst sh
  simp only [↓reduceIte, l, UInt64.add_zero]
  exact ⟨oi.1.1, oi.1.2, (fits sL).1, (fits sL).2⟩

/-- A fill at the mark, without a fee, in which nobody opens. Every part works if booking and both sides do. -/
theorem fill_free {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (free : t.feeBps = 0)
    (price : o.price = 0)
    (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000) (order : t.mmBps ≤ t.imBps)
    (minimum : t.minMargin.toNat ≤ 10 ^ 17) (mark : t.mark.toNat ≤ 10 ^ 12)
    {heldShort heldLong : UInt64}
    (h1 : (contractsDown m.short.factor a.short a.factor).eval = .ok heldShort)
    (h2 : (contractsDown m.long.factor b.long b.factor).eval = .ok heldLong) (some : 0 < o.qty)
    (few : o.qty.toNat ≤ 10 ^ 13) (value : o.qty.toNat * t.mark.toNat ≤ 10 ^ 23)
    (opens : (split o.qty heldShort heldLong).opens = 0)
    {pool : Impl.Settle.Pool} {x y : Impl.Settle.Trader} {dA dB : UInt64}
    (h3 : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool (asTrader a)
      (asTrader b)).eval = .ok (pool, x, y, dA, dB))
    {long short : Side} {sold bought covered shorted : UInt64}
    (h4 : (move m.long b.long b.factor heldLong ((split o.qty heldShort heldLong).takenOff false) a.long a.factor
      ((split o.qty heldShort heldLong).charged true)).eval = .ok (long, sold, bought))
    (h5 : (move m.short a.short a.factor heldShort ((split o.qty heldShort heldLong).takenOff true) b.short b.factor
      ((split o.qty heldShort heldLong).charged false)).eval = .ok (short, covered, shorted))
    (sL : long.contracts.toNat ≤ 10 ^ 13 ∧ long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (sS : short.contracts.toNat ≤ 10 ^ 13 ∧ short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (oneA : bought = 0 ∨ covered = 0) (oneB : sold = 0 ∨ shorted = 0)
    (uA : Sized long bought ∧ Sized short covered) (uB : Sized long sold ∧ Sized short shorted)
    (hl : (count a.long + count b.long).toNat ≤ m.holdersLong.toNat) (rl : m.holdersLong.toNat < 2 ^ 63)
    (hs : (count a.short + count b.short).toNat ≤ m.holdersShort.toNat) (rs : m.holdersShort.toNat < 2 ^ 63)
    (legs : (count (a.long + a.short) + count (b.long + b.short)).toNat ≤ m.openLegs.toNat)
    (room : m.openLegs.toNat < 2 ^ 63) :
    ∃ m' a' fa b' fb, m'.long.contracts.toNat ≤ long.contracts.toNat ∧
      m'.short.contracts.toNat ≤ short.contracts.toNat ∧
      (bought ≠ 0 ∨ sold ≠ 0 → m'.long.factor = long.factor) ∧
      (covered ≠ 0 ∨ shorted ≠ 0 → m'.short.factor = short.factor) ∧ (fill t o slot m a b).eval = .ok (m',
        (a', ⟨dA, fa, 0, 0, (split o.qty heldShort heldLong).charged true != 0⟩),
        (b', ⟨dB, fb, 0, 0, (split o.qty heldShort heldLong).charged false != 0⟩)) ∧
      Placed t m' a.lock x.cash x.unpaid bought covered a' fa ∧
      Placed t m' b.lock y.cash y.unpaid sold shorted b' fb ∧
      (a'.mm.toNat ≤ 2 ^ 57 ∧ a'.im.toNat ≤ 2 ^ 57) ∧ b'.mm.toNat ≤ 2 ^ 57 ∧ b'.im.toNat ≤ 2 ^ 57 := by
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  have atMark : pick o.price o.price t.mark = t.mark := by rw [pick_eq, ite_eq_left price]
  have small (buyer : Bool) : ((split o.qty heldShort heldLong).charged buyer).toNat * t.mark.toNat ≤ 10 ^ 23 := by
    obtain ⟨-, -, w⟩ := TradeMoney.split_ok o.qty heldShort heldLong
    have : ((split o.qty heldShort heldLong).charged buyer).toNat ≤ o.qty.toNat := by
      unfold Split.charged
      rw [opens, UInt64.zero_add]
      split <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) value
  have gC := greatest_toNat long.contracts short.contracts
  obtain ⟨v, h6⟩ := ceil_works (a := greatest long.contracts short.contracts) (b := t.mark) (d := POS_SCALE)
    (by decide) (by
      have : max long.contracts.toNat short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
        rcases Nat.le_total long.contracts.toNat short.contracts.toNat with h | h
        · rw [Nat.max_eq_right h]
          exact sS.2
        · rw [Nat.max_eq_left h]
          exact sL.2
      rw [gC, e6]
      simp only [Proofs.Settle.ceilDiv_eq]
      omega)
  have h7 := pay_free (qty := o.qty) (contracts := greatest long.contracts short.contracts) (fees := m.fees)
    (premium := Proofs.TradeFill.faded t slot m) free small
  have one (v : UInt64) : (count v).toNat ≤ 1 := by
    unfold count
    split <;> decide
  have counted {n c d : UInt64} (le : (count c + count d).toNat ≤ n.toNat) (room : n.toNat < 2 ^ 63) (e f : UInt64) :
      ∃ r, (recount n c d e f).eval = .ok r := by
    have sub := fun err => sub_works le err
    have es := sub_toNat le
    have := one e
    have := one f
    have two : (count e + count f).toNat ≤ 2 := by
      rw [UInt64.toNat_add]
      exact Nat.le_trans (Nat.mod_le _ _) (by omega)
    unfold recount
    simp only [Scalar.eval_ok_bind]
    exact ⟨_, _, sub _, add_works (by omega) _⟩
  obtain ⟨hL, h8⟩ := counted hl rl bought sold
  obtain ⟨hS, h9⟩ := counted hs rs covered shorted
  obtain ⟨openCount, h10⟩ := counted legs room (bought + covered) (sold + shorted)
  let L : Side := ⟨long.k, pick (hL ||| hS) long.contracts 0, pick hL long.factor FACTOR_ONE⟩
  have hLong : (⟨long.k, pick (hL ||| hS) long.contracts 0, pick hL long.factor FACTOR_ONE⟩ : Side) = L := rfl
  let S : Side := ⟨short.k, pick (hL ||| hS) short.contracts 0, pick hS short.factor FACTOR_ONE⟩
  have hShort : (⟨short.k, pick (hL ||| hS) short.contracts 0, pick hS short.factor FACTOR_ONE⟩ : Side) = S := rfl
  have cL : L.contracts.toNat ≤ long.contracts.toNat := by
    rw [← hLong]
    dsimp only
    rw [pick_eq]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have cS : S.contracts.toNat ≤ short.contracts.toNat := by
    rw [← hShort]
    dsimp only
    rw [pick_eq]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have held {h other : UInt64} {side : Side} {x : UInt64} (nz : x ≠ 0 → h ≠ 0) (any : h ≠ 0 → other ≠ 0)
      (sized : Sized side x) :
      Sized ⟨side.k, pick other side.contracts 0, pick h side.factor FACTOR_ONE⟩ x := by
    rcases sized with e | ⟨pos, le⟩
    · exact .inl e
    by_cases e : x = 0
    · exact .inl e
    refine .inr ?_
    dsimp only
    rw [pick_eq, pick_eq, ite_eq_right (nz e), ite_eq_right (any (nz e))]
    exact ⟨pos, le⟩
  have anyL : hL ≠ 0 → hL ||| hS ≠ 0 := fun h e => h (UInt64.or_eq_zero_iff.mp e).1
  have anyS : hS ≠ 0 → hL ||| hS ≠ 0 := fun h e => h (UInt64.or_eq_zero_iff.mp e).2
  have sizedA : Sized L bought ∧ Sized S covered := by
    rw [← hLong, ← hShort]
    exact ⟨held (fun e => TakeoverPiece.holder_after h8 (.inl e)) anyL uA.1,
      held (fun e => TakeoverPiece.holder_after h9 (.inl e)) anyS uA.2⟩
  have sizedB : Sized L sold ∧ Sized S shorted := by
    rw [← hLong, ← hShort]
    exact ⟨held (fun e => TakeoverPiece.holder_after h8 (.inr e)) anyL uB.1,
      held (fun e => TakeoverPiece.holder_after h9 (.inr e)) anyS uB.2⟩
  have both : (L.contracts.toNat ≤ 10 ^ 13 ∧ L.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) ∧
      (S.contracts.toNat ≤ 10 ^ 13 ∧ S.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) :=
    ⟨⟨Nat.le_trans cL sL.1, Nat.le_trans (Nat.mul_le_mul_right _ cL) sL.2⟩,
      Nat.le_trans cS sS.1, Nat.le_trans (Nat.mul_le_mul_right _ cS) sS.2⟩
  obtain ⟨a', fa, h11, pA, mA, iA⟩ := place_works (t := t) (m :=
      ⟨L, S, pool, hL, hS, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed, m.premiumStood⟩)
    (lock := a.lock) (money := x.cash) (unpaid := x.unpaid) (long := bought) (short := covered) bps minimum
    (side_fits oneA both sizedA.1 sizedA.2)
  obtain ⟨b', fb, h12, pB, mB, iB⟩ := place_works (t := t) (m :=
      ⟨L, S, pool, hL, hS, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed, m.premiumStood⟩)
    (lock := b.lock) (money := y.cash) (unpaid := y.unpaid) (long := sold) (short := shorted) bps minimum
    (side_fits oneB both sizedB.1 sizedB.2)
  obtain ⟨maxGap, h13⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g := by
    refine floor_works (by decide) ?_
    rw [UInt64.le_iff_toNat_le] at order
    have := sub_toNat order
    have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
    rw [scale, show BPS_DEN.toNat = 10000 from rfl]
    omega
  have near : (decide ((split o.qty heldShort heldLong).closes = o.qty) ||
      !decide (maxGap < excess t.mark t.mark + excess t.mark t.mark)) = true := by
    rw [Bool.or_eq_true]
    right
    rw [Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    unfold excess
    simp
  -- nobody pays, so nobody needs initial margin for the price
  have unpaid (c : UInt64) (far : Bool) : (c != 0 || (far && decide ((0 : UInt64) < 0))) = (c != 0) := by simp
  refine ⟨⟨L, S, pool, hL, hS, openCount, m.fees, m.premium, m.premiumSlot, m.fundingOwed, m.premiumStood⟩, a', fa, b', fb, cL, cS,
      fun e => ?_, fun e => ?_, ?_, pA, pB, ⟨mA, iA⟩, mB, iB⟩
  · rw [← hLong]
    dsimp only
    rw [pick_eq, ite_eq_right (TakeoverPiece.holder_after h8 e)]
  · rw [← hShort]
    dsimp only
    rw [pick_eq, ite_eq_right (TakeoverPiece.holder_after h9 e)]
  -- without a fee the premium's three words stay
  have stays : (if (split o.qty heldShort heldLong).over + (split o.qty heldShort heldLong).opens != 0 &&
      t.feeBps != 0 then (1 : UInt64) else 0) = 0 := by
    rw [free, bne_self_eq_false (a := (0 : UInt64)), Bool.and_false]
    rfl
  simp only [fill, near_eq, dear_eq, atMark, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  exact ⟨heldShort, h1, heldLong, h2, (), decide_eq_true some, maxGap, h13, (), near,
    (), by rw [decide_eq_true opens]; rfl, (), by rw [decide_eq_true opens]; rfl, _, h3, _, h4, _, h5, v, h6, (),
    by rw [decide_eq_true opens]; rfl, _, h7, _, h8, _, h9, _, h10, _, h11, _, h12,
    by dsimp only; rw [unpaid, unpaid, stays]; rfl⟩

/-! ### The size that the fee's share divides by

The price is 100 a contract, the fee rate is 100% so that the share of the lock is what caps the fee, 1000 are locked
and 5 contracts are taken. -/

private def exampleTerms : Terms :=
  ⟨⟨100000000, 1000, 500, 0, 0, 0, true⟩, 0, 0, 0, 0, 0, false⟩

/-- A side that was never cut: the size is whole, 10, rounded down and up alike, and the fee is half the lock. -/
example : (Impl.Settle.contractsDown FACTOR_ONE 10000000 FACTOR_ONE).eval.toOption = some 10 ∧
    (Impl.Settle.contractsOf ⟨0, 100, FACTOR_ONE⟩ 10000000 FACTOR_ONE).eval.toOption = some 10 ∧
    (Impl.Takeover.feeFor exampleTerms 10000 10 1000 5).eval.toOption = some 500 := by decide +kernel

/-- A side that a bankruptcy cut to half: 21.8 written contracts are 10.9. Ten whole contracts can be taken, the share
divides by 11, and the fee for 5 is 454 of the lock, not the half of it for 5 of 10.9. -/
example : (Impl.Settle.contractsDown 500000000000000000 21800000 FACTOR_ONE).eval.toOption = some 10 ∧
    (Impl.Settle.contractsOf ⟨0, 100, 500000000000000000⟩ 21800000 FACTOR_ONE).eval.toOption = some 11 ∧
    (Impl.Takeover.feeFor exampleTerms 10000 11 1000 5).eval.toOption = some 454 := by decide +kernel

end Percolator.Core.Proofs.TakeoverFill
