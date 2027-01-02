import Percolator.Core.Proofs.TradeReadFill

/-! # A fill that the promises allow is one that the calculation accepts

`Fits` of the promises, with `Sane`, gives all that the calculation asks of one fill. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Proofs.Settle (ceilDiv add_toNat sub_toNat)
open Percolator.Core.Proofs.TradeStep (gap feeOf priceDiff)
open Percolator.Core.Proofs.TradeWorks (ofNat_toNat lossOf)
open Percolator.Core.Proofs.TradeReduces (asTrader InLimits)
open Percolator.Core.Proofs.TradeAffords (creditBefore buyerGain sellerGain)
open Percolator.Core.Proofs.TradeSize (askedMargin sizeA sizeB newSize)
open Percolator.Core.Proofs.TradeEffects (heldOf)
open Percolator.Core.Proofs.CreditSafe (fundsNat shareNat)
open Percolator.Core.Proofs.PortfolioLegs (ceil_same)

variable {c : Chain} {pid dex : Pubkey} {f : Fill}

/-- A record's size rounded up, on its own side, is what the calculation calls its contracts. -/
theorem up_eq (m : Rec.Market) (l : Rec.Leg) (written : 0 < l.factor.toNat) :
    Proofs.Settle.contractsNat (if l.side = SIDE_LONG then (bookOf m).long else (bookOf m).short) l.qty l.factor =
      contractsUp l m := by
  have e : (if l.side = SIDE_LONG then (bookOf m).long else (bookOf m).short).factor = sideFactor l m := by
    unfold sideFactor bookOf
    simp only [beq_iff_eq]
    split <;> rfl
  have d : 0 < l.factor.toNat * Audit.PARTS := Nat.mul_pos written (by decide)
  unfold Proofs.Settle.contractsNat contractsUp
  rw [e, show PARTS.toNat = Audit.PARTS from rfl, ceil_same d]

/-- **The new size**, for the side `own` that the trade adds to. -/
theorem size_side (sane : Sane c pid dex) {p : Pubkey} (isP : PortfolioOf c pid dex p) (k : Pubkey) (qty : Nat) :
    let l := legAt c p k
    let m := marketAt c k
    newSize qty (bookOf m).long (bookOf m).short (holding l).long (holding l).short l.factor =
      (if (∃ x ∈ legsIn c p k, x.side = SIDE_LONG) ∨ qty < (position c p k).natAbs then
        ((legsIn c p k).map fun x =>
          if x.side = SIDE_LONG then contractsUp x m + qty else contractsUp x m - qty).sum
      else (position c p k + (qty : Int)).natAbs) ∧
    newSize qty (bookOf m).short (bookOf m).long (holding l).short (holding l).long l.factor =
      (if (∃ x ∈ legsIn c p k, x.side = SIDE_SHORT) ∨ qty < (position c p k).natAbs then
        ((legsIn c p k).map fun x =>
          if x.side = SIDE_SHORT then contractsUp x m + qty else contractsUp x m - qty).sum
      else (position c p k + -(qty : Int)).natAbs) := by
  have kind := leg_kind sane isP k
  have pos := position_eq (k := k) sane isP
  have ls : ¬ SIDE_LONG = SIDE_SHORT := by decide
  have sl : ¬ SIDE_SHORT = SIDE_LONG := by decide
  have fl : ¬ SIDE_FLAT = SIDE_LONG := by decide
  have fs : ¬ SIDE_FLAT = SIDE_SHORT := by decide
  have zero (s : Impl.Settle.Side) (g : UInt64) := Proofs.TradeEffects.heldOf_zero s g
  dsimp only at kind ⊢
  rcases legs_one sane isP k with none | ⟨l, member, -, only⟩
  · have e : legAt c p k = noPosition := by rw [legAt, none]; rfl
    have p0 : position c p k = 0 := by
      unfold position
      rw [none]
      rfl
    have h : holding noPosition = ⟨0, 0, noPosition.factor, 0, 0, 0, 0, 0⟩ := rfl
    rw [e, h, none, p0]
    simp [newSize, zero]
  have e : legAt c p k = l := by rw [legAt, only]; rfl
  rw [e] at kind pos ⊢
  obtain ⟨side, flat⟩ := kind
  have written : l.side ≠ SIDE_FLAT → 0 < l.factor.toNat := fun h =>
    UInt64.lt_iff_toNat_lt.mp (((sane.2.1 p isP).2.2.2 l member).2.2.2.2.2.1 h).1
  rw [only, pos]
  simp only [List.mem_singleton, exists_eq_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  unfold Proofs.TradeEffects.position newSize holding
  rcases side with s | s | s
  · have q := flat.mp s
    simp [s, fl, fs, zero]
  · have up := up_eq (marketAt c k) l (written (s ▸ by decide))
    rw [ite_eq_left s] at up
    have q : l.qty ≠ 0 := fun h => by
      have := flat.mpr h
      rw [s] at this
      exact absurd this (by decide)
    simp only [s, ls, ite_true, ite_false, ne_eq, not_true, not_false_eq_true, q, false_or, true_or, zero, up,
      Int.natCast_zero, Int.sub_zero, Int.natAbs_natCast]
    refine ⟨trivial, ?_⟩
    split
    · rfl
    · omega
  · have up := up_eq (marketAt c k) l (written (s ▸ by decide))
    rw [ite_eq_right (s ▸ sl)] at up
    have q : l.qty ≠ 0 := fun h => by
      have := flat.mpr h
      rw [s] at this
      exact absurd this (by decide)
    simp only [s, sl, ite_true, ite_false, ne_eq, not_true, not_false_eq_true, q, false_or, true_or, zero, up,
      Int.natCast_zero, Int.zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨?_, trivial⟩
    split
    · rfl
    · omega

attribute [local irreducible] marketAt legAt in
/-- **The new size** as the calculation tells it and as the page does. -/
theorem Real.size (r : Real c pid dex f) :
    sizeA (orderOf f) (bookOf (f.m c)) (buyerHas c f) = f.sizeAfter c f.buyer ∧
    sizeB (orderOf f) (bookOf (f.m c)) (sellerHas c f) = f.sizeAfter c f.seller := by
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  unfold sizeA sizeB Fill.sizeAfter
  simp only [ite_true, no, ite_false, q, holding_factor, Fill.m]
  exact ⟨(size_side r.sane r.buyer f.market f.qty).1, (size_side r.sane r.seller f.market f.qty).2⟩

theorem margin_eq (m : Rec.Market) (size : Nat) (bps : UInt64) :
    askedMargin (termsOf m) size bps = marginOf m size bps := by
  unfold askedMargin marginOf
  simp only [← ceil_same (show 0 < POS_SCALE.toNat by decide), ← ceil_same (show 0 < BPS_DEN.toNat by decide)]
  rfl

theorem funds_eq (m : Rec.Market) : fundsNat (termsOf m).toTerms (bookOf m).pool = funds m := by
  unfold fundsNat funds counted inBuffer termsOf bookOf Positions.most
  dsimp only
  rw [UInt16.toNat_toUInt64]
  rfl

/-- What a gain in the traded market counts. -/
theorem Real.credit_eq (r : Real c pid dex f) (gain : Nat) :
    creditBefore (termsOf (f.m c)) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) gain =
      share (f.m c) gain ((f.m c).totalPosPnl.toNat - unpaid c f.buyer f.market - unpaid c f.seller f.market +
        f.gain c f.buyer + f.gain c f.seller).toNat := by
  have two := r.owed
  unfold creditBefore share
  rw [r.gain_buyer.1, r.gain_seller.1, r.unpaid_eq.1, r.unpaid_eq.2, funds_eq, owed_pool]
  have owes : ((f.m c).totalPosPnl.toNat : Int) - (buyerHas c f).unpaid.toNat - (sellerHas c f).unpaid.toNat +
      f.gain c f.buyer + f.gain c f.seller = ((f.m c).totalPosPnl.toNat - (buyerHas c f).unpaid.toNat -
        (sellerHas c f).unpaid.toNat + f.gain c f.buyer + f.gain c f.seller : Nat) := by omega
  rw [owes, Int.toNat_natCast]
  have on : (termsOf (f.m c)).active = true ↔ (f.m c).status = STATUS_ACTIVE := beq_iff_eq
  by_cases h : (f.m c).status = STATUS_ACTIVE
  · rw [ite_eq_left (on.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (on.mp e)), ite_eq_right h]

theorem inLimits_of {m : Rec.Market} (limits : Limits m) : InLimits (termsOf m) (bookOf m) := by
  obtain ⟨-, l1, l2, -, -, -, -, -, -, -, value, ⟨-, order, -⟩, im, -, lend, floor, -, mark, -⟩ := limits
  have o := UInt64.le_iff_toNat_le.mp order
  have i : m.imBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp im
  have top : max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat ≤ 10 ^ 23 :=
    Nat.le_trans value (by decide)
  refine ⟨⟨Nat.le_trans o i, i, ?_⟩, order, UInt64.le_iff_toNat_le.mp floor, UInt64.le_iff_toNat_le.mp mark,
    ⟨UInt64.le_iff_toNat_le.mp l1, ?_⟩, UInt64.le_iff_toNat_le.mp l2, ?_⟩
  · change m.maxFrontBps.toUInt64.toNat ≤ _
    rw [UInt16.toNat_toUInt64]
    exact lend
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..)) top
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right ..)) top

theorem Real.inLimits (r : Real c pid dex f) : InLimits (termsOf (f.m c)) (bookOf (f.m c)) := inLimits_of r.limits

attribute [local irreducible] marketAt legAt in
/-- **What `Fits` says, is what the calculation asks.** -/
theorem Real.allowed (r : Real c pid dex f) :
    TradeAffords.Allowed (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) := by
  obtain ⟨some, high, -, -, -, -, active, alive, -, near, room⟩ := r.fits
  obtain ⟨sound, longs, shorts⟩ := r.accounts.sides
  obtain ⟨s1, s2, s3, s4⟩ := r.split
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  have open_ : (parts c f).opens = 0 ∨ 0 < f.bothOpen c := by
    rw [← s3]
    exact (Nat.eq_zero_or_pos _).imp_left fun h => UInt64.toNat_inj.mp h
  refine ⟨?_, ?_, sound, longs, shorts, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, q]
    exact some
  · exact (ofNat_toNat r.price).symm ▸ high
  · exact open_.imp_right alive
  · by_cases all : f.bothClose c = f.qty
    · exact .inl (UInt64.toNat_inj.mp (by rw [q, ← all]; exact s1))
    · refine .inr (Nat.not_lt.mp fun far => ?_)
      obtain ⟨priced, wide⟩ := r.outside.mp far
      have := near priced (by omega)
      change f.far c ≤ f.mark c * ((f.m c).imBps.toNat - (f.m c).mmBps.toNat) / BPS_DEN.toNat at this
      omega
  · exact open_.imp_right fun h => beq_iff_eq.mpr (active h)
  · refine open_.imp_right fun h oi member => ?_
    have := room h oi member
    change oi + (parts c f).opens.toNat - (parts c f).closes.toNat ≤ _ ∧ _
    rw [s1, s3, ← ceil_same (by decide)]
    exact this

/-- The fee account and the counts of positions have room. -/
theorem Real.sums (r : Real c pid dex f) (count : (f.m c).activeLegs.toNat ≤ 2 ^ 62)
    (holders : (f.m c).holdersLong.toNat ≤ 2 ^ 62 ∧ (f.m c).holdersShort.toNat ≤ 2 ^ 62)
    (fees : (f.m c).rewardAccrued.toNat + f.fee c f.buyer + f.fee c f.seller < 2 ^ 64) :
    TradeAffords.Sums (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) := by
  have inside := r.accounts.inside
  refine ⟨?_, r.owed, ⟨inside.longs, holders.1⟩, ⟨inside.shorts, holders.2⟩, ⟨inside.legs, count⟩, ?_⟩
  · have fee : (f.m c).tradeFeeBps ≤ 1000 := r.limits.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp fee) (by decide)
  · rw [r.fees.1, r.fees.2]
    exact fees

end Percolator.Core.Proofs.TradeRead
