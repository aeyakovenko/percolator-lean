import Percolator.Core.Proofs.PortfolioWorkable
import Percolator.Core.Proofs.TradeManyWorks
import Percolator.Core.Proofs.TradeSane

/-! # The numbers of a trade, read from the records

The calculation (`Impl/TradeFill`) sees numbers, the promises speak about accounts (`Audit/TradeWords`). Here is how the
numbers are read, and that every word of the promises means the same number. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.ExactSums (own)
open Percolator.Core.Audit.PortfolioText (resultOf)
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff)
open Percolator.Core.Proofs.Settle (ceilDiv add_toNat sub_toNat)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeWorks (ofNat_toNat)
open Percolator.Core.Proofs.PortfolioLegs (ceil_same)

/-! ### How the numbers are read -/

def termsOf (m : Rec.Market) : Impl.TradeStep.Terms :=
  ⟨⟨m.markPrice, m.imBps, m.mmBps, m.minMm, m.maxFrontBps.toUInt64, m.newMoney, m.status == STATUS_ACTIVE⟩, m.tradeFeeBps, m.maxOi,
    Impl.Funding.top m.fundingCfg m.maxMoveBps,
    Impl.Funding.speed m.fundingCfg (Impl.Funding.top m.fundingCfg m.maxMoveBps), m.lastOracleSlot, m.tradeFeeBps != 0⟩
def bookOf (m : Rec.Market) : Book :=
  ⟨⟨m.kLong, m.oiLong, m.factorLong⟩, ⟨m.kShort, m.oiShort, m.factorShort⟩,
    ⟨m.realizedPool, m.crossMarginBuffer, m.totalPosPnl, m.crossMarginLent⟩, m.holdersLong, m.holdersShort,
    m.activeLegs, m.rewardAccrued, m.premiumEwma, m.premiumSlot, m.fundingOwed, m.premiumStood⟩
def holding (l : Rec.Leg) : Position :=
  ⟨if l.side = SIDE_LONG then l.qty else 0, if l.side = SIDE_SHORT then l.qty else 0, l.factor, l.entryK, l.posPnl,
    l.cachedMm, l.cachedIm, l.lockedMm⟩
def orderOf (f : Fill) : Order := ⟨.ofNat f.qty, .ofNat f.price⟩
/-- The position of `p` in market `k`, or an empty one. -/
def legAt (c : Chain) (p k : Pubkey) : Rec.Leg := (legsIn c p k).headD noPosition
def purseOf (c : Chain) (p : Pubkey) : Purse :=
  let h := portfolioAt c p
  ⟨h.capital, h.totalLockedMm, h.totalMm, h.totalIm, ⟨0, 0, 0, 0, false⟩⟩

variable {c : Chain} {pid dex p k : Pubkey}

/-! ### One position in each market -/

theorem legs_one (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) :
    legsIn c p k = [] ∨ ∃ l ∈ positions c p, l.market = k ∧ legsIn c p k = [l] := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p isP
  match h : legsIn c p k with
  | [] => exact .inl rfl
  | [l] =>
    have := List.mem_filter.mp (h ▸ List.mem_singleton.mpr rfl : l ∈ legsIn c p k)
    exact .inr ⟨l, this.1, by simpa using this.2, rfl⟩
  | a :: b :: rest =>
    have ha := List.mem_filter.mp (h ▸ (by simp) : a ∈ legsIn c p k)
    have hb := List.mem_filter.mp (h ▸ (by simp) : b ∈ legsIn c p k)
    have n := (PortfolioSane.once_of once).filter (·.market = k)
    change (legsIn c p k).Nodup at n
    have e : a = b := PortfolioBooked.same_of_map once a ha.1 b hb.1 (by
      rw [(each a ha.1).2.1, (each b hb.1).2.1, show a.market = k by simpa using ha.2,
        show b.market = k by simpa using hb.2])
    rw [h, e] at n
    simp at n

/-- A sum over the positions in one market is the number of the one position. -/
theorem legs_nat (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) (g : Rec.Leg → Nat)
    (zero : g noPosition = 0) : ((legsIn c p k).map g).sum = g (legAt c p k) := by
  unfold legAt
  rcases legs_one sane isP k with h | ⟨l, -, -, h⟩
  · rw [h]
    exact zero.symm
  · rw [h]
    simp
theorem legs_int (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) (g : Rec.Leg → Int)
    (zero : g noPosition = 0) : ((legsIn c p k).map g).sum = g (legAt c p k) := by
  unfold legAt
  rcases legs_one sane isP k with h | ⟨l, -, -, h⟩
  · rw [h]
    exact zero.symm
  · rw [h]
    simp

/-- The side and the units of a position belong together. -/
theorem leg_kind (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) : let l := legAt c p k
    (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.qty = 0) := by
  dsimp only [legAt]
  rcases legs_one sane isP k with h | ⟨l, m, -, h⟩
  · rw [h]
    exact ⟨.inl rfl, by decide⟩
  · rw [h]
    exact ⟨((sane.2.1 p isP).2.2.2 l m).2.2.2.1, ((sane.2.1 p isP).2.2.2 l m).2.2.2.2.1⟩

theorem one_side (l : Rec.Leg) : (holding l).long = 0 ∨ (holding l).short = 0 := by
  unfold holding
  by_cases h : l.side = SIDE_LONG
  · exact .inr (ite_eq_right (h ▸ by decide))
  · exact .inl (ite_eq_right h)

/-- What is written of a position has a factor, if there is anything. -/
theorem written_leg (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) :
    Proofs.Settle.Written (holding (legAt c p k)).long (legAt c p k).factor ∧
    Proofs.Settle.Written (holding (legAt c p k)).short (legAt c p k).factor := by
  have kind := leg_kind sane isP k
  have factor : (legAt c p k).side ≠ SIDE_FLAT → 0 < (legAt c p k).factor.toNat := by
    intro side
    dsimp only [legAt] at side ⊢
    rcases legs_one sane isP k with h | ⟨l, m, -, h⟩
    · rw [h] at side
      exact absurd rfl side
    · rw [h] at side ⊢
      exact UInt64.lt_iff_toNat_lt.mp (((sane.2.1 p isP).2.2.2 l m).2.2.2.2.2.1 side).1
  dsimp only at kind
  generalize legAt c p k = l at kind factor ⊢
  dsimp only [holding]
  by_cases flat : l.side = SIDE_FLAT
  · simp only [Proofs.Settle.Written, kind.2.mp flat, ite_self, true_or, and_self]
  · exact ⟨.inr (factor flat), .inr (factor flat)⟩

theorem count_side (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (k : Pubkey) : let l := legAt c p k
    (Impl.TradeFill.count (holding l).long).toNat = holds SIDE_LONG l ∧
    (Impl.TradeFill.count (holding l).short).toNat = holds SIDE_SHORT l ∧
    (Impl.TradeFill.count ((holding l).long + (holding l).short)).toNat = if l.side = SIDE_FLAT then 0 else 1 := by
  have kind := leg_kind sane isP k
  dsimp only at kind ⊢
  generalize legAt c p k = l at kind ⊢
  obtain ⟨side, zero⟩ := kind
  have ls : ¬ SIDE_LONG = SIDE_SHORT := by decide
  have sl : ¬ SIDE_SHORT = SIDE_LONG := by decide
  have lf : ¬ SIDE_LONG = SIDE_FLAT := by decide
  have sf : ¬ SIDE_SHORT = SIDE_FLAT := by decide
  have fl : ¬ SIDE_FLAT = SIDE_LONG := by decide
  have fs : ¬ SIDE_FLAT = SIDE_SHORT := by decide
  unfold holding holds Impl.TradeFill.count
  rcases side with s | s | s
  · simp [s, fl, fs]
  · have q : l.qty ≠ 0 := fun e => lf (s ▸ zero.mpr e)
    simp [s, ls, lf, q]
  · have q : l.qty ≠ 0 := fun e => sf (s ▸ zero.mpr e)
    simp [s, sl, sf, q]

theorem holding_factor (l : Rec.Leg) : (holding l).factor = l.factor := rfl

/-- What two different traders hold in a market is part of what the market counts. -/
structure Inside (c : Chain) (a b k : Pubkey) : Prop where
  longs : (Impl.TradeFill.count (holding (legAt c a k)).long).toNat +
    (Impl.TradeFill.count (holding (legAt c b k)).long).toNat ≤ (marketAt c k).holdersLong.toNat
  shorts : (Impl.TradeFill.count (holding (legAt c a k)).short).toNat +
    (Impl.TradeFill.count (holding (legAt c b k)).short).toNat ≤ (marketAt c k).holdersShort.toNat
  /-- The exact sizes are at most what the side counts. -/
  exactLong : Proofs.TradeDone.size (marketAt c k).factorLong (holding (legAt c a k)).long (legAt c a k).factor +
    Proofs.TradeDone.size (marketAt c k).factorLong (holding (legAt c b k)).long (legAt c b k).factor ≤
    ((marketAt c k).oiLong.toNat : Rat)
  exactShort : Proofs.TradeDone.size (marketAt c k).factorShort (holding (legAt c a k)).short (legAt c a k).factor +
    Proofs.TradeDone.size (marketAt c k).factorShort (holding (legAt c b k)).short (legAt c b k).factor ≤
    ((marketAt c k).oiShort.toNat : Rat)
  owed : (legAt c a k).posPnl.toNat + (legAt c b k).posPnl.toNat ≤ (marketAt c k).totalPosPnl.toNat
  legs : (Impl.TradeFill.count ((holding (legAt c a k)).long + (holding (legAt c a k)).short)).toNat +
    (Impl.TradeFill.count ((holding (legAt c b k)).long + (holding (legAt c b k)).short)).toNat ≤
    (marketAt c k).activeLegs.toNat

attribute [local irreducible] marketAt in
theorem two_inside {a b : Pubkey} (sane : Sane c pid dex) (isA : PortfolioOf c pid dex a)
    (isB : PortfolioOf c pid dex b) (two : a ≠ b) (isM : MarketOf c pid dex k) : Inside c a b k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sane.1 [a, b] (by simpa using two) (by simpa using ⟨isA, isB⟩) k isM
  have sum (g : Rec.Leg → Nat) (zero : g noPosition = 0) : heldIn c [a, b] k g = g (legAt c a k) + g (legAt c b k) := by
    simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← legs_nat sane isA k g zero, ← legs_nat sane isB k g zero]
    rfl
  rw [sum _ rfl] at h1 h2 h5 h6
  have exact (p : Pubkey) (isP : PortfolioOf c pid dex p) :=
    Proofs.TradeDone.exact_read (k := k) sane isP (marketAt c k)
  have read (p : Pubkey) : Proofs.TradeDone.read c p k = holding (legAt c p k) := by
    unfold Proofs.TradeDone.read legAt
    cases legsIn c p k <;> rfl
  rw [ExactSums.withoutHolder_eq] at h3 h4
  have ls : ¬ SIDE_SHORT = SIDE_LONG := by decide
  simp only [ite_true, ls, ite_false, ExactSums.held, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.add_zero, (exact a isA).1, (exact b isB).1, (exact a isA).2, (exact b isB).2, read, holding_factor] at h3 h4
  have ca := count_side sane isA k
  have cb := count_side sane isB k
  have long : ∀ {x y z : Rat}, 0 ≤ z - (x + y) → x + y ≤ z := by grind
  exact ⟨by rw [ca.1, cb.1]; exact h1, by rw [ca.2.1, cb.2.1]; exact h2, long h3, long h4, h5,
    by rw [ca.2.2, cb.2.2]; exact h6⟩

/-- A position whose exact size is at most what its side counts is within the side. -/
theorem within_of {s : Impl.Settle.Side} {qty factor : UInt64} (written : Proofs.Settle.Written qty factor)
    (fits : Proofs.TradeDone.size s.factor qty factor ≤ (s.contracts.toNat : Rat)) :
    Proofs.TradeWorks.Within s qty factor := by
  rcases written with z | pos
  · exact .inl z
  refine .inr ⟨pos, ?_⟩
  have parts : 0 < factor.toNat * Audit.PARTS := Nat.mul_pos pos (by decide)
  have dr : (0 : Rat) < (factor.toNat * Audit.PARTS : Nat) := Rat.natCast_pos.mpr parts
  unfold Proofs.TradeDone.size at fits
  have le : ((qty.toNat * s.factor.toNat : Nat) : Rat) ≤
      ((s.contracts.toNat * (factor.toNat * Audit.PARTS) : Nat) : Rat) := by
    rw [Rat.natCast_mul s.contracts.toNat]
    exact Rat.not_lt.mp fun above => Rat.not_lt.mpr fits ((Rat.lt_div_iff dr).mpr above)
  exact Rat.natCast_le_natCast.mp le

/-- The parts of two positions whose exact sizes fit are at most the side's, in millionths. -/
theorem pair_of {s : Impl.Settle.Side} {q f r g : UInt64} (one : Proofs.Settle.Written q f)
    (two : Proofs.Settle.Written r g)
    (fits : Proofs.TradeDone.size s.factor q f + Proofs.TradeDone.size s.factor r g ≤ (s.contracts.toNat : Rat)) :
    Proofs.TradeSides.partsNat s.factor q f + Proofs.TradeSides.partsNat s.factor r g ≤
      s.contracts.toNat * PARTS.toNat := by
  have a := Proofs.TradeDone.parts_le s.factor q f one
  have b := Proofs.TradeDone.parts_le s.factor r g two
  have m := Rat.mul_le_mul_of_nonneg_right fits (show (0 : Rat) ≤ (Audit.PARTS : Rat) from Rat.natCast_nonneg)
  have le : ((Proofs.TradeSides.partsNat s.factor q f + Proofs.TradeSides.partsNat s.factor r g : Nat) : Rat) ≤
      ((s.contracts.toNat * Audit.PARTS : Nat) : Rat) := by
    rw [Rat.natCast_add, Rat.natCast_mul]
    grind
  exact Rat.natCast_le_natCast.mp le

/-- What a position is worth in contracts: the words and the calculation mean the same. -/
theorem contracts_held (l : Rec.Leg) (m : Rec.Market) (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    contracts l m = if l.side = SIDE_LONG then Proofs.TradeEffects.heldOf (bookOf m).long l.qty l.factor
      else Proofs.TradeEffects.heldOf (bookOf m).short l.qty l.factor := by
  unfold contracts sideFactor Proofs.TradeEffects.heldOf bookOf
  rcases side with h | h
  · simp only [h, beq_self_eq_true, ite_true]
    rfl
  · have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    simp only [h, beq_eq_false_iff_ne.mpr ne, ne, Bool.false_eq_true, ite_false]
    rfl

theorem position_eq (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) :
    position c p k = Proofs.TradeEffects.position (bookOf (marketAt c k)) (holding (legAt c p k)) := by
  unfold position
  rw [legs_int sane isP k _ (by rfl)]
  generalize legAt c p k = l
  unfold Proofs.TradeEffects.position holding
  by_cases h : l.side = SIDE_LONG
  · have n : ¬ l.side = SIDE_SHORT := h ▸ by decide
    simp only [h, ite_true]
    rw [ite_eq_right (by decide), Proofs.TradeEffects.heldOf_zero, contracts_held l _ (.inl h), ite_eq_left h]
    omega
  · by_cases s : l.side = SIDE_SHORT
    · simp only [s, ite_true]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), Proofs.TradeEffects.heldOf_zero,
        contracts_held l _ (.inr s), ite_eq_right h]
      omega
    · simp only [h, s, ite_false, Proofs.TradeEffects.heldOf_zero]
      rfl

end Percolator.Core.Proofs.TradeRead
