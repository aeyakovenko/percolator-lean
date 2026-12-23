import Percolator.Core.Impl.TradeFill
import Percolator.Core.Proofs.TradeBook
import Percolator.Core.Proofs.TradeMoney
import Percolator.Core.Proofs.TradeSides

/-! # What a whole fill does, proved for every fill that is accepted

This joins the parts, and it is the arithmetic of the trade sentences 6, 7, 9, 9a, 9b, 10 and 11. -/
namespace Percolator.Core.Proofs.TradeFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool excess)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff pay)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat least_toNat greatest_toNat excess_toNat marginNat setMargins_ok)
open Percolator.Core.Proofs.TradeMoney (split_ok takenOff_ok pay_ok Paid)

theorem pick_eq (b x y : UInt64) : pick b x y = if b = 0 then y else x := by
  unfold pick
  by_cases h : b = 0 <;> simp [h]

theorem worth_ok {s : Side} {units held : UInt64} (h : (worth s units).eval = .ok held) :
    held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat units.toNat := by
  unfold worth at h
  rw [Scalar.eval_ite] at h
  unfold TradeSides.worth
  by_cases c : s.units ≤ s.contracts
  · rw [decide_eq_true c] at h
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mp c), Except.ok.inj h]
  · rw [decide_eq_false c] at h
    rw [ite_eq_right (mt UInt64.le_iff_toNat_le.mpr c)]
    exact (mulDivFloor_exact h).2.2.1

/-- The sums of a portfolio contain the numbers of this position. -/
def Contains (x : Trader) : Prop := x.mm ≤ x.allMm ∧ x.im ≤ x.allIm ∧ x.lock ≤ x.locked

/-- **Not short**: every lock is full, and all money covers the initial margin of all positions. -/
def NotShort (x : Trader) : Prop := x.locked = x.allMm ∧ x.allIm.toNat ≤ x.free.toNat + x.locked.toNat

/-- The side on which a trader with `long` or `short` units stands. -/
def sideOf (b : Book) (long short : UInt64) : Side :=
  ⟨pick long b.long.k (pick short b.short.k 0), pick long b.long.contracts b.short.contracts,
    pick long b.long.units b.short.units⟩

/-- A trader after the fill. `x` is before, and `cash` is the money for this market, after the trade. -/
structure Closed (t : Terms) (b : Book) (x x' : Trader) (cash unpaid long short : UInt64) (more young : Bool) :
    Prop where
  units : x'.long = long ∧ x'.short = short
  entryK : x'.entryK = (sideOf b long short).k
  unpaid : x'.unpaid = unpaid
  mm : x'.mm.toNat = marginNat t.toTerms (sideOf b long short) (long + short) t.mmBps
  im : x'.im.toNat = marginNat t.toTerms (sideOf b long short) (long + short) t.imBps
  /-- As much as the margin needs is locked, the rest is free. -/
  lock : x'.lock.toNat = min cash.toNat x'.mm.toNat
  free : x'.free.toNat + x'.lock.toNat = cash.toNat
  sums : Contains x → x'.allMm.toNat + x.mm.toNat = x.allMm.toNat + x'.mm.toNat ∧
    x'.allIm.toNat + x.im.toNat = x.allIm.toNat + x'.im.toNat ∧
    x'.locked.toNat + x.lock.toNat = x.locked.toNat + x'.lock.toNat
  /-- Who adds contracts or pays (9, 9a, 11). -/
  more : more = true → young = true ∧ NotShort x'

theorem close_ok {t : Terms} {b : Book} {x x' : Trader} {cash unpaid long short : UInt64} {more young : Bool}
    (h : (close t b x cash unpaid long short more young).eval = .ok x') :
    Closed t b x x' cash unpaid long short more young := by
  simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨_, h0, y, h1, allMm, h2, allIm, h3, locked, h4, money, h5, _, h6, h⟩ := h
  simp only [Scalar.eval_ok_pure] at h
  subst h
  obtain ⟨-, mm, im⟩ := setMargins_ok h1
  have e2 := (checkedAdd_exact h2).2.2
  have e3 := (checkedAdd_exact h3).2.2
  have e4 := (checkedAdd_exact h4).2.2
  have e5 := (checkedAdd_exact h5).2.2
  have l := least_toNat cash y.mm
  have s := sub_toNat (a := cash) (b := Impl.Settle.least cash y.mm) (by omega)
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, mm, im, l, by dsimp only; omega, fun ⟨c1, c2, c3⟩ => ?_, fun f => ?_⟩
  · rw [UInt64.le_iff_toNat_le] at c1 c2 c3
    have := sub_toNat c1
    have := sub_toNat c2
    have := sub_toNat c3
    dsimp only
    omega
  · simp only [f, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h0 h6
    refine ⟨h0, h6.1, ?_⟩
    have := UInt64.le_iff_toNat_le.mp h6.2
    dsimp only
    omega

/-- What the mode allows, in contracts (7). -/
def ModeIsKept (mode qty short long : UInt64) : Prop :=
  mode ≤ 4 ∧ (mode = 0 → short = 0 ∧ long = 0) ∧ (mode = 1 → qty ≤ short ∧ qty ≤ long) ∧
  (mode = 2 → short = 0 ∧ qty ≤ long) ∧ (mode = 3 → qty ≤ short ∧ long = 0)

theorem allowed_iff (mode qty short long : UInt64) :
    allowed mode qty short long = true ↔ ModeIsKept mode qty short long := by
  unfold allowed ModeIsKept
  have cases_ : mode ≤ 4 ↔ mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by
    simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.reduceToNat]
    omega
  constructor
  · intro h
    have le : mode ≤ 4 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
        UInt64.reduceToNat] at h ⊢
      omega
    refine ⟨le, ?_⟩
    rcases cases_.mp le with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro ⟨le, h0, h1, h2, h3⟩
    rcases cases_.mp le with rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- If no contract is charged to either, both only close. -/
theorem nobody_charged {qty short long : UInt64} (h1 : (split qty short long).charged true = 0)
    (h2 : (split qty short long).charged false = 0) : (split qty short long).closes = qty := by
  obtain ⟨-, -, whole⟩ := split_ok qty short long
  have := qty.toNat_lt
  generalize split qty short long = s at *
  have none_ (h : s.opens + s.over = 0) (h' : s.opens = 0) : s.closes = qty := by
    have h := congrArg UInt64.toNat h
    have h' := congrArg UInt64.toNat h'
    rw [add_toNat (by omega)] at h
    have z : (0 : UInt64).toNat = 0 := rfl
    exact UInt64.toNat_inj.mp (by omega)
  unfold Split.charged at h1 h2
  cases e : s.buyerTakes <;> simp only [e, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    UInt64.add_zero] at h1 h2
  · exact none_ h2 h1
  · exact none_ h1 h2

/-- Everything that an accepted fill did, part by part. `z` is the money after the trade. -/
structure Filled (t : Terms) (youngA youngB : Bool) (o : Order) (m m' : Book) (a b a' b' : Trader) : Prop where
  /-- In contracts: what the buyer was short and the seller long. -/
  parts : ∃ heldShort heldLong : UInt64, ∃ pool x y z, ∃ sold bought covered shorted : UInt64,
    let price := pick o.price o.price t.mark
    let s := split o.qty heldShort heldLong
    heldShort.toNat = TradeSides.worth m.short.units.toNat m.short.contracts.toNat a.short.toNat ∧
    heldLong.toNat = TradeSides.worth m.long.units.toNat m.long.contracts.toNat b.long.toNat ∧
    -- 7
    0 < o.qty ∧ ModeIsKept o.mode o.qty heldShort heldLong ∧
    -- 6: unless both only close, the price is near the mark
    (s.closes = o.qty ∨ (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
      t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat) ∧
    -- 11: both flags contain the price of this market
    (s.opens = 0 ∨ t.active = true) ∧ (s.closes = o.qty ∨ youngA = true ∨ youngB = true) ∧
    -- the parts, each with its own theorem
    (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.free + a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩
      ⟨b.free + b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩).eval = .ok (pool, x, y) ∧ m'.pool = pool ∧
    (move m.long b.long heldLong (s.takenOff false) (s.charged true)).eval = .ok (m'.long, sold, bought) ∧
    (move m.short a.short heldShort (s.takenOff true) (s.charged false)).eval = .ok (m'.short, covered, shorted) ∧
    Paid t s o.qty price (Impl.Settle.greatest m'.long.contracts m'.short.contracts)
      ⟨x.cash, y.cash, m.fees, m.premium⟩ z ∧ m'.fees = z.fees ∧ m'.premium = z.premium ∧
    -- 10: the limits hold if somebody opened
    (s.opens = 0 ∨ (m'.long.contracts ≤ t.maxContracts ∧ m'.short.contracts ≤ t.maxContracts ∧
      m'.long.contracts ≤ MAX_OI ∧ m'.short.contracts ≤ MAX_OI ∧
      Settle.ceilDiv (max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat) POS_SCALE.toNat ≤
        MAX_MKT_NOTIONAL.toNat)) ∧
    -- both traders; 9, 9a and 11 are the last two arguments
    Closed t m' a a' z.buyer x.unpaid (a.long + bought) (a.short - covered)
      (s.charged true != 0 || z.buyer < x.cash) youngA ∧
    Closed t m' b b' z.seller y.unpaid (b.long - sold) (b.short + shorted)
      (s.charged false != 0 || z.seller < y.cash) youngB

theorem fill_ok {t : Terms} {youngA youngB : Bool} {o : Order} {m m' : Book} {a b a' b' : Trader}
    (h : (fill t youngA youngB o m a b).eval = .ok (m', a', b')) : Filled t youngA youngB o m m' a b a' b' := by
  simp only [fill, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨heldShort, h1, heldLong, h2, _, h3, maxGap, h4, _, h5, _, h6, cashA, h8, cashB, h9, ⟨pool, x, y⟩, h10,
    ⟨long, sold, bought⟩, h11, ⟨short, covered, shorted⟩, h12, value, h13, _, h14, z, h15, fewer, h16, openLegs, h17,
    a1, h18, b1, h19, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨-, rfl, -⟩ := checkedAdd_exact h8
  obtain ⟨-, rfl, -⟩ := checkedAdd_exact h9
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allowed_iff] at h3 h5 h6 h14
  have whole := (split_ok o.qty heldShort heldLong).2.2
  have c18 := close_ok h18
  have c19 := close_ok h19
  refine ⟨heldShort, heldLong, pool, x, y, z, sold, bought, covered, shorted, worth_ok h1, worth_ok h2, h3.1, h3.2,
    ?_, h6, ?_, h10, rfl, h11, h12, pay_ok whole h15, rfl, rfl, ?_,
    c18, c19⟩
  · refine h5.imp_right fun le => ?_
    rw [UInt64.le_iff_toNat_le, TradeStep.gap_eq, (bpsFloor_exact h4).2.1] at le
    exact le
  · -- if not both only close, somebody opens or takes over
    refine Classical.byCases .inl fun open_ => .inr ?_
    by_cases a0 : (split o.qty heldShort heldLong).charged true = 0
    · by_cases b0 : (split o.qty heldShort heldLong).charged false = 0
      · exact absurd (nobody_charged a0 b0) open_
      · exact .inr (c19.more (by simp [b0])).1
    · exact .inl (c18.more (by simp [a0])).1
  · refine h14.imp_right fun ⟨⟨l1, l2⟩, l3⟩ => ?_
    have e := (mulDivCeil_exact h13).2.2.1
    rw [greatest_toNat] at e
    rw [UInt64.le_iff_toNat_le, greatest_toNat] at l1 l2
    rw [UInt64.le_iff_toNat_le, e] at l3
    simp only [UInt64.le_iff_toNat_le]
    exact ⟨by omega, by omega, by omega, by omega, l3⟩

end Percolator.Core.Proofs.TradeFill
