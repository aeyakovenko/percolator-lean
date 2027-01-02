import Percolator.Core.Proofs.CreditSafe
import Percolator.Core.Proofs.TradePurse
import Percolator.Core.Proofs.TradeWorks
import Percolator.Core.Proofs.TradeSides

/-! # Two traders who reduce are never refused (trade sentence 23b)

`reduces`: a fill works if both hold the quantity and can pay their losses. At the mark price that is all,
whatever the margins are and however old the prices are. At any other price, the one who pays the difference must have
young prices and be able to afford it. -/
namespace Percolator.Core.Proofs.TradeReduces

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool settle excess setMargins contractsDown)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff pay Money)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeStep (gap gap_eq feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok pay_ok)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill

/-- Booking both works, if there is so much money. -/
theorem bookBoth_works {t : Terms} {kA kB : UInt64} {p : Pool} {a b : Impl.Settle.Trader}
    (bps : t.lendBps.toNat ≤ 10000) (owed : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat)
    (wa : Written a.qty a.factor) (wb : Written b.qty b.factor)
    (money : p.crossMarginBuffer.toNat + p.cash.toNat + a.cash.toNat + (lossOf kA p a - a.cash.toNat) + b.cash.toNat +
      (lossOf kB p b - b.cash.toNat) < 2 ^ 64) :
    ∃ p' a' b' debtA debtB, (bookBoth t.toTerms kA kB p a b).eval = .ok (p', a', b', debtA, debtB) ∧
      debtA.toNat = lossOf kA p a - a.cash.toNat ∧ debtB.toNat = lossOf kB p b - b.cash.toNat ∧
      p'.crossMarginBuffer.toNat + p'.cash.toNat + a'.cash.toNat + b'.cash.toNat =
          p.crossMarginBuffer.toNat + p.cash.toNat +
        a.cash.toNat + debtA.toNat + b.cash.toNat + debtB.toNat ∧
      a.cash.toNat ≤ a'.cash.toNat + lossOf kA p a ∧ b.cash.toNat ≤ b'.cash.toNat + lossOf kB p b := by
  obtain ⟨p1, a1, debtA, h1, dA, cA, e1, o1⟩ := book_works (k := kA) (p := p) (x := a) (by omega) wa (by omega)
  have same : lossOf kB p b = lossOf kB p1 b := loss_any kB p p1 b b.cash
  obtain ⟨p2, b1, debtB, h2, dB, cB, e2, o2⟩ := book_works (k := kB) (p := p1) (x := b) (by omega) wb
    (by rw [← same]; omega)
  rw [← same] at dB cB
  obtain ⟨⟨p', a', b'⟩, h3⟩ := payBoth_works (t := t.toTerms) (p := p2) (a := a1) (b := b1) bps (by omega) (by omega)
  obtain ⟨p3, h4, h5⟩ := TradeBook.payBoth_eq h3
  have e4 := (payGains_ok h4).1.money
  have e5 := (payGains_ok h5).1.money
  have a4 := (payGains_ok h4).1.worth
  have a5 := (payGains_ok h4).1.claims
  have b4 := (payGains_ok h5).1.worth
  have b5 := (payGains_ok h5).1.claims
  unfold Settle.worth at a4 b4
  refine ⟨p', a', b', debtA, debtB, ?_, dA, dB, by omega, by omega, by omega⟩
  simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, h1, _, h2, _, h3, rfl⟩

/-- If both hold the quantity, both only close. -/
theorem split_closes {qty short long : UInt64} (h1 : qty ≤ short) (h2 : qty ≤ long) :
    let s := split qty short long
    s.closes = qty ∧ s.opens = 0 ∧ s.over = 0 ∧ ∀ buyer, s.charged buyer = 0 ∧ s.takenOff buyer = qty := by
  obtain ⟨c, -, w⟩ := split_ok qty short long
  dsimp only at c w ⊢
  generalize split qty short long = s at *
  rw [UInt64.le_iff_toNat_le] at h1 h2
  have e1 : s.closes = qty := UInt64.toNat_inj.mp (by omega)
  have e2 : s.opens = 0 := UInt64.toNat_inj.mp (show s.opens.toNat = 0 by omega)
  have e3 : s.over = 0 := UInt64.toNat_inj.mp (show s.over.toNat = 0 by omega)
  refine ⟨e1, e2, e3, fun buyer => ⟨?_, ?_⟩⟩
  · unfold Split.charged
    split <;> simp [e2, e3]
  · unfold Split.takenOff
    split <;> simp [e1, e3]

/-- A trade in which nobody opens costs only the price difference, and its money part always works. -/
theorem pay_works {t : Terms} {s : Split} {qty price contracts fees premium : UInt64}
    (whole : s.closes.toNat + s.over.toNat + s.opens.toNat = qty.toNat)
    (free : s.charged true = 0 ∧ s.charged false = 0) (small : gap t qty price < 2 ^ 64) :
    ∃ z, (pay t s qty price contracts fees premium).eval = .ok z ∧ let d := priceDiff t qty price
      z.buyerPays.toNat = d.toNat ∧ z.buyerGets.toNat = (-d).toNat ∧ z.sellerPays.toNat = (-d).toNat ∧
      z.sellerGets.toNat = d.toNat := by
  have z : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨diff, h1⟩ := ceil_works (a := qty) (b := excess price t.mark + excess t.mark price) (d := POS_SCALE)
    (by decide) (by rw [gap_eq]; exact small)
  have e1 := (mulDivCeil_exact h1).2.2.1
  rw [gap_eq] at e1
  have eD : diff.toNat = gap t qty price := by rw [e1, gap, Proofs.Settle.ceilDiv_eq]
  have h2 : (Impl.Settle.shareOfValue t.mark 0 t.feeBps).eval = .ok 0 := by
    simp only [Impl.Settle.shareOfValue, Scalar.eval_ok_bind]
    refine ⟨0, (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩,
      (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩⟩ <;> rw [z, Nat.zero_mul] <;> decide
  have a0 (x : UInt64) (e : UInt64) : (checkedAdd x 0 e).eval = .ok x := by
    have := add_works (a := x) (b := 0) (by have := x.toNat_lt; omega) e
    rwa [UInt64.add_zero] at this
  suffices ∃ z, (pay t s qty price contracts fees premium).eval = .ok z ∧ (z.buyerGets.toNat = 0 ∨
      z.buyerPays.toNat = 0) ∧ (z.sellerGets.toNat = 0 ∨ z.sellerPays.toNat = 0) by
    obtain ⟨y, h, o1, o2⟩ := this
    have p := pay_ok whole h
    have f : feeOf t 0 = 0 := (shareOfValue_ok h2).symm
    have b := p.buyer
    have c := p.seller
    rw [free.1, f] at b
    rw [free.2, f] at c
    exact ⟨y, h, by omega, by omega, by omega, by omega⟩
  simp only [pay, free.1, free.2, Scalar.eval_ok_bind]
  by_cases up : t.mark ≤ price
  · simp only [up, ite_true, UInt64.sub_self]
    exact ⟨_, ⟨diff, h1, 0, h2, 0, h2, _, a0 _ _, _, a0 _ _, 0, a0 _ _, fees, a0 _ _, rfl⟩, .inl rfl, .inr rfl⟩
  · simp only [up, ite_false, UInt64.sub_zero]
    exact ⟨_, ⟨diff, h1, 0, h2, 0, h2, _, a0 _ _, _, a0 _ _, 0, a0 _ _, fees, a0 _ _, rfl⟩, .inr rfl, .inl rfl⟩

/-- The limits of the program for the numbers that a trade reads (`Limits`). -/
structure InLimits (t : Terms) (m : Book) : Prop where
  bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000 ∧ t.lendBps.toNat ≤ 10000
  order : t.mmBps ≤ t.imBps
  minimum : t.minMargin.toNat ≤ 10 ^ 17
  mark : t.mark.toNat ≤ 10 ^ 12
  long : m.long.contracts.toNat ≤ 10 ^ 13 ∧ m.long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23
  short : m.short.contracts.toNat ≤ 10 ^ 13 ∧ m.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23

/-- Setting the margins of a position always works. -/
theorem place_works {t : Terms} {m : Book} {lock money unpaid long short : UInt64}
    (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000) (minimum : t.minMargin.toNat ≤ 10 ^ 17)
    (side : (sideOf m long short).contracts.toNat ≤ 10 ^ 13 ∧
      (sideOf m long short).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      Written (long + short) (sideOf m long short).factor ∧
      contractsNat (sideOf m long short) (long + short) (sideOf m long short).factor ≤
        (sideOf m long short).contracts.toNat) :
    ∃ x freed, (place t m lock money unpaid long short).eval = .ok (x, freed) ∧
      Placed t m lock money unpaid long short x freed ∧ x.mm.toNat ≤ 2 ^ 57 ∧ x.im.toNat ≤ 2 ^ 57 := by
  obtain ⟨y, h1, b1, b2⟩ := setMargins_works (t := t.toTerms) (s := sideOf m long short)
    (x := ⟨0, long + short, (sideOf m long short).factor, 0, 0, 0, 0⟩) bps minimum side.1 side.2.1 side.2.2.1
    side.2.2.2
  have h : (place t m lock money unpaid long short).eval = .ok (⟨long, short, (sideOf m long short).factor,
      (sideOf m long short).k, unpaid, y.mm, y.im, Impl.Settle.least (Impl.Settle.least lock money) y.mm⟩,
      money - Impl.Settle.least (Impl.Settle.least lock money) y.mm) := by
    simp only [place, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨y, h1, rfl⟩
  exact ⟨_, _, h, place_ok h, b1, b2⟩

/-- What the purse of a trader needs to contain. -/
structure Contains (p : Purse) (x : Position) : Prop where
  parts : x.lock.toNat ≤ p.locked.toNat ∧ x.mm.toNat ≤ p.allMm.toNat ∧ x.im.toNat ≤ p.allIm.toNat
  sums : p.allMm.toNat ≤ 2 ^ 62 ∧ p.allIm.toNat ≤ 2 ^ 62
  fresh : p.sum = ⟨0, 0, 0, 0, false⟩

/-- A position as the booking reads it. -/
def asTrader (x : Position) : Impl.Settle.Trader := ⟨x.lock, x.long + x.short, x.factor, x.entryK, x.unpaid, 0, 0⟩

/-- After his loss and `cost`, the trader has the maintenance margins of all his positions as they are before the fill,
    and the initial margins too if the price is `wide` (outside the band). Gains do not count.
    `s` is the side of this position. -/
structure Affords (t : Terms) (wide : Bool) (s : Side) (m : Pool) (p : Purse) (x : Position) (cost : Nat) : Prop where
  /-- The locks of the other positions are full. -/
  others : p.allMm.toNat + x.lock.toNat = p.locked.toNat + x.mm.toNat
  mm : lossOf s.k m (asTrader x) + cost + marginNat t.toTerms s (x.long + x.short) x.factor t.mmBps ≤
    p.free.toNat + x.lock.toNat
  im : wide = true →
    lossOf s.k m (asTrader x) + cost + marginNat t.toTerms s (x.long + x.short) x.factor t.imBps + p.allIm.toNat ≤
      p.free.toNat + p.locked.toNat + x.im.toNat

/-- What a fill does to a trader who only reduces. `cost` is the price difference that he pays, or gets if it is
    negative. `s` is his side before the fill. -/
structure Reduced (t : Terms) (wide : Bool) (s : Side) (m : Pool) (x y : Position) (n : Tally) (cost : Int) : Prop where
  mm : y.mm.toNat ≤ marginNat t.toTerms s (x.long + x.short) x.factor t.mmBps ∧ y.mm.toNat ≤ 2 ^ 57
  im : y.im.toNat ≤ marginNat t.toTerms s (x.long + x.short) x.factor t.imBps ∧ y.im.toNat ≤ 2 ^ 57
  lock : y.lock.toNat ≤ x.lock.toNat ∧ y.lock.toNat ≤ y.mm.toNat
  debt : n.debt.toNat = lossOf s.k m (asTrader x) - x.lock.toNat
  freed : x.lock.toNat ≤ n.freed.toNat + y.lock.toNat + lossOf s.k m (asTrader x)
  money : n.gets.toNat = (-cost).toNat ∧ n.pays.toNat = cost.toNat
  need : n.needsInitial = (wide && decide (0 < cost))

/-- After such a fill the purse can be settled, and passes the check: always if it cost nothing, and otherwise if the
    trader's prices are young and he can afford it. -/
theorem purse_works {t : Terms} {wide : Bool} {s : Side} {m : Pool} {p : Purse} {x y : Position} {n : Tally}
    {cost : Int}
    {young : Bool} {credit : UInt64} (c : Contains p x) (r : Reduced t wide s m x y n cost)
    (can : lossOf s.k m (asTrader x) ≤ p.free.toNat + x.lock.toNat)
    (money : p.free.toNat + p.locked.toNat + n.freed.toNat + y.lock.toNat + n.gets.toNat <
      2 ^ 64 + n.debt.toNat + x.lock.toNat)
    (pays : 0 < cost → young = true ∧ Affords t wide s m p x cost.toNat) :
    ∃ p1 p2, (p.add x y n).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topUp p2 y).1.check young credit).eval = .ok () := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6⟩ := c
  obtain ⟨⟨m1, m2⟩, ⟨i1, i2⟩, ⟨l1, l2⟩, debt, freed, ⟨gets, paid⟩, need⟩ := r
  have z : (0 : UInt64).toNat = 0 := rfl
  have b1 := n.debt.toNat_lt
  have b2 := n.freed.toNat_lt
  have b3 := n.gets.toNat_lt
  have b4 := n.pays.toNat_lt
  have w : TradePurse.Within p [⟨x, y, n⟩] := by
    refine ⟨?_, ?_, ?_, fun x hx => List.mem_singleton.mp hx ▸ l1, ?_, ?_⟩ <;>
      simp only [TradePurse.total_cons, TradePurse.total_nil] <;> omega
  obtain ⟨p1, h1⟩ : ∃ p1, (p.add x y n).eval = .ok p1 := by
    have s1 := sub_toNat c1
    have s2 := sub_toNat c2
    have s3 := sub_toNat c3
    simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure, c6]
    exact ⟨_, _, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _,
      add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, _, add_works (by omega) _, rfl⟩
  obtain ⟨f, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (TradePurse.add_iff (x := ⟨x, y, n⟩) w).mp h1
  simp only [TradePurse.total_cons, TradePurse.total_nil, Nat.add_zero, List.mem_singleton, exists_eq_left, c6, z,
    Nat.zero_add, need, Bool.false_eq_true, false_or] at k1 k2 k3 k4 k5 k6 k7 k8
  have f' := congrArg UInt64.toNat f
  have enough : p1.sum.pays.toNat ≤ p1.free.toNat - p1.sum.debt.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    by_cases more : 0 < cost
    · have := (pays more).2.mm
      omega
    · omega
  obtain ⟨p2, h2, e2, h3⟩ : ∃ p2, p1.settled.eval = .ok p2 ∧ p2 = { p1 with free := p2.free } ∧
      p2.free.toNat + p1.sum.debt.toNat + p1.sum.pays.toNat =
        p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    have s1 := sub_toNat (a := p1.free) (b := p1.sum.debt) (by omega)
    have s2 := add_toNat (a := p1.free - p1.sum.debt) (b := p1.sum.freed) (by omega)
    have s3 := add_toNat (a := p1.free - p1.sum.debt + p1.sum.freed) (b := p1.sum.gets) (by omega)
    have s4 := sub_toNat (a := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets) (b := p1.sum.pays) (by omega)
    have e : ({ p1 with free := p1.free - p1.sum.debt + p1.sum.freed + p1.sum.gets - p1.sum.pays } : Purse).free.toNat +
        p1.sum.debt.toNat + p1.sum.pays.toNat = p1.free.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
      dsimp only
      omega
    exact ⟨_, TradePurse.settled_iff.mpr ⟨by omega, by omega, enough, rfl, e⟩, rfl, e⟩
  refine ⟨p1, p2, h1, h2, ?_⟩
  have q1 : p2.locked = p1.locked := by rw [e2]
  have q2 : p2.allMm = p1.allMm := by rw [e2]
  have q3 : p2.allIm = p1.allIm := by rw [e2]
  have q4 : p2.sum = p1.sum := by rw [e2]
  have o1 := sub_toNat l2
  have o2 := least_toNat (y.mm - y.lock) p2.free
  have o3 := sub_toNat (a := p2.free) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  have b5 := p1.locked.toNat_lt
  have o4 := add_toNat (a := p1.locked) (b := Impl.Settle.least (y.mm - y.lock) p2.free) (by omega)
  refine TradePurse.check_iff.mpr ⟨by dsimp only [topUp]; rw [q1]; omega, fun more => ?_⟩
  dsimp only [topUp] at more
  rw [q4] at more
  have both : p1.sum.needsInitial = true → wide = true ∧ 0 < cost := fun a => by
    have := k8.mp a
    rwa [Bool.and_eq_true, decide_eq_true_eq] at this
  have more : 0 < cost := by
    rcases more with a | a
    · exact (both a).2
    · omega
  obtain ⟨yes, ⟨a1, a2, a3⟩⟩ := pays more
  refine ⟨yes, ?_, fun needs => ?_⟩
  · dsimp only [topUp]
    rw [q1, q2]
    exact UInt64.toNat_inj.mp (by omega)
  · dsimp only [topUp] at needs
    rw [q4] at needs
    have a3 := a3 (both needs).1
    dsimp only [topUp]
    rw [q1, q3]
    omega

/-- A position that stands only on one side, and takes nothing on: what it keeps is within what the side keeps. -/
theorem left_le {s s' : Side} {q f held removes yq yf x y : UInt64} (fit : Within s q f)
    (m : TradeSides.Moved s s' q f held removes yq yf 0 x y) :
    x.toNat ≤ s'.contracts.toNat * PARTS.toNat ∧ (x ≠ 0 → 0 < s'.factor.toNat) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have cs := m.contracts
  rw [z] at cs
  have parts : TradeSides.partsNat s.factor q f ≤ s.contracts.toNat * PARTS.toNat ∧
      (0 < TradeSides.partsNat s.factor q f → 0 < s.factor.toNat) := by
    unfold TradeSides.partsNat
    refine ⟨?_, fun pos => Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero, Nat.zero_div] at pos; omega⟩
    rcases fit with rfl | ⟨pos, fit⟩
    · rw [z, Nat.zero_mul, Nat.zero_div]
      exact Nat.zero_le _
    · rw [show max f.toNat 1 = f.toNat by omega]
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_left_comm]
      exact fit
  by_cases all : removes = held
  · rw [m.all all, z]
    exact ⟨Nat.zero_le _, fun h => absurd rfl h⟩
  have r := m.rest all
  constructor
  · have e : s.contracts.toNat = s'.contracts.toNat + removes.toNat := by omega
    rw [e, Nat.add_mul] at parts
    omega
  · intro some_
    have : x.toNat ≠ 0 := fun h => some_ (UInt64.toNat_inj.mp h)
    rw [m.factor]
    exact parts.2 (by omega)

/-- The side of a position after such a fill: `side` is what `move` left of it. -/
theorem side_after {t : Terms} {side s : Side} {x : UInt64}
    (bounds : s.contracts.toNat ≤ 10 ^ 13 ∧ s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (few : x.toNat ≤ side.contracts.toNat * PARTS.toNat) (factor : x ≠ 0 → 0 < side.factor.toNat)
    (kept : x ≠ 0 → s.contracts = side.contracts ∧ s.factor = side.factor) :
    (s.contracts.toNat ≤ 10 ^ 13 ∧ s.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧ Written x s.factor ∧
      contractsNat s x s.factor ≤ s.contracts.toNat) ∧
    ∀ bps, marginNat t.toTerms s x s.factor bps = marginNat t.toTerms side x side.factor bps := by
  have z : (0 : UInt64).toNat = 0 := rfl
  by_cases none_ : x = 0
  · subst none_
    refine ⟨⟨bounds.1, bounds.2, .inl rfl, ?_⟩, fun _ => by simp only [marginNat, ite_true]⟩
    unfold contractsNat
    rw [z, Nat.zero_mul, Proofs.Settle.ceilDiv_eq, Nat.zero_add]
    rcases Nat.eq_zero_or_pos (s.factor.toNat * PARTS.toNat) with h | h
    · rw [h, Nat.div_zero]
      exact Nat.zero_le _
    · rw [Nat.div_eq_of_lt (by omega)]
      exact Nat.zero_le _
  obtain ⟨e, f⟩ := kept none_
  have pos := factor none_
  refine ⟨⟨bounds.1, bounds.2, .inr (by rw [f]; exact pos), ?_⟩, fun bps => ?_⟩
  · have hp : 0 < PARTS.toNat := by decide
    unfold contractsNat
    rw [f, e]
    refine Nat.le_trans (ceilDiv_le (b := x.toNat) (Nat.mul_pos pos hp) hp (Nat.le_of_eq (by grind))) ?_
    rw [Proofs.Settle.ceilDiv_eq]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr ?_)
    rw [Nat.succ_mul]
    omega
  · simp only [marginNat, contractsNat, f]

/-- The count of positions after two of them change, if no more are open than before. -/
theorem recount_works {n a b a' b' : UInt64} (few : (count a).toNat + (count b).toNat ≤ n.toNat)
    (less : (count a').toNat + (count b').toNat ≤ (count a).toNat + (count b).toNat) :
    ∃ r, (recount n a b a' b').eval = .ok r ∧
      r.toNat + (count a).toNat + (count b).toNat = n.toNat + (count a').toNat + (count b').toNat := by
  have one (u : UInt64) : (count u).toNat ≤ 1 := by unfold count; split <;> decide
  have := one a
  have := one b
  have := one a'
  have := one b'
  have two : (count a + count b).toNat = (count a).toNat + (count b).toNat := add_toNat (by omega)
  have two' : (count a' + count b').toNat = (count a').toNat + (count b').toNat := add_toNat (by omega)
  have h1 := sub_works (a := n) (b := count a + count b) (by omega)
  have s1 := sub_toNat (a := n) (b := count a + count b) (by omega)
  have bn := n.toNat_lt
  have h2 := add_works (a := n - (count a + count b)) (b := count a' + count b') (by omega)
  have s2 := add_toNat (a := n - (count a + count b)) (b := count a' + count b') (by omega)
  refine ⟨n - (count a + count b) + (count a' + count b'), ?_, by omega⟩
  simp only [recount, Scalar.eval_ok_bind]
  exact ⟨_, h1 _, h2 _⟩

/-- A fill in which both only close always works, whatever the traders have in other markets. -/
theorem fill_reduces {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (limits : InLimits t m)
    (some : 0 < o.qty) (high : o.price.toNat ≤ 10 ^ 12)
    (sides : a.long = 0 ∧ b.short = 0)
    (within : Within m.short a.short a.factor ∧ Within m.long b.long b.factor)
    (holdA : o.qty.toNat ≤ a.short.toNat * m.short.factor.toNat / (a.factor.toNat * PARTS.toNat))
    (holdB : o.qty.toNat ≤ b.long.toNat * m.long.factor.toNat / (b.factor.toNat * PARTS.toNat))
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat) (legs : 2 ≤ m.openLegs.toNat)
    (holders : 1 ≤ m.holdersLong.toNat ∧ 1 ≤ m.holdersShort.toNat)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + a.lock.toNat +
      (lossOf m.short.k m.pool (asTrader a) - a.lock.toNat) + b.lock.toNat +
      (lossOf m.long.k m.pool (asTrader b) - b.lock.toNat) < 2 ^ 64) :
    ∃ m' a' ta b' tb, (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
      Reduced t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.short m.pool a a' ta
        (priceDiff t o.qty (pick o.price o.price t.mark)) ∧
      Reduced t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.long m.pool b b' tb
        (-priceDiff t o.qty (pick o.price o.price t.mark)) ∧
      -- no money appears from nowhere
      ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.crossMarginBuffer.toNat +
        m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨bps, order, minimum, mark, ⟨l3, l4⟩, ⟨s3, s4⟩⟩ := limits
  obtain ⟨sideA, sideB⟩ := sides
  obtain ⟨withinA, withinB⟩ := within
  have z : (0 : UInt64).toNat = 0 := rfl
  have price : (pick o.price o.price t.mark).toNat ≤ 10 ^ 12 := by
    rw [pick_eq]
    split
    · exact mark
    · exact high
  generalize hP : pick o.price o.price t.mark = price' at *
  have q0 : 0 < o.qty.toNat := UInt64.lt_iff_toNat_lt.mp some
  -- a side without a position on it is within anything
  have noneA : Within m.long a.long a.factor := .inl sideA
  have noneB : Within m.short b.short b.factor := .inl sideB
  have posA : a.short ≠ 0 := fun h => by
    rw [h, z, Nat.zero_mul, Nat.zero_div] at holdA
    omega
  have posB : b.long ≠ 0 := fun h => by
    rw [h, z, Nat.zero_mul, Nat.zero_div] at holdB
    omega
  -- what both hold, in contracts
  have down {s : Side} {q f : UInt64} (fit : Within s q f) (oi : s.contracts.toNat ≤ 10 ^ 13) (some_ : q ≠ 0) :
      ∃ held, (contractsDown s.factor q f).eval = .ok held ∧
        held.toNat = q.toNat * s.factor.toNat / (f.toNat * PARTS.toNat) := by
    have pos : 0 < f.toNat := fit.written.resolve_left some_
    have g : (Impl.Settle.greatest f 1).toNat = f.toNat := by
      rw [greatest_toNat, show (1 : UInt64).toNat = 1 from rfl]
      omega
    have le : q.toNat * s.factor.toNat / f.toNat ≤ s.contracts.toNat * PARTS.toNat := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_left_comm]
      exact (fit.resolve_left some_).2
    have eP : PARTS.toNat = 1000000 := rfl
    obtain ⟨parts, h⟩ := floor_works (a := q) (b := s.factor) (d := Impl.Settle.greatest f 1) (by omega)
      (by rw [g]; rw [eP] at le; omega)
    have e : (contractsDown s.factor q f).eval = .ok (parts / PARTS) := by
      simp only [contractsDown, Impl.Settle.partsAt, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨parts, h, rfl⟩
    exact ⟨_, e, contractsDown_ok fit.written e⟩
  obtain ⟨heldShort, h1, eS⟩ := down withinA s3 posA
  obtain ⟨heldLong, h2, eL⟩ := down withinB l3 posB
  have geS : o.qty ≤ heldShort := UInt64.le_iff_toNat_le.mpr (by omega)
  have geL : o.qty ≤ heldLong := UInt64.le_iff_toNat_le.mpr (by omega)
  have fewS := move_few withinA h1
  have fewL := move_few withinB h2
  obtain ⟨closes, opens, over, both⟩ := split_closes geS geL
  -- booking
  have writtenA : Written (a.long + a.short) a.factor := by
    rw [sideA, UInt64.zero_add]
    exact withinA.written
  have writtenB : Written (b.long + b.short) b.factor := by
    rw [sideB, UInt64.add_zero]
    exact withinB.written
  obtain ⟨pool, x, y, debtA, debtB, h3, dA, dB, kept, lossA, lossB⟩ := bookBoth_works (t := t) (kA := m.short.k)
    (kB := m.long.k) (p := m.pool) (a := asTrader a) (b := asTrader b) bps.2.2 owed writtenA writtenB money
  dsimp only [asTrader] at kept dA dB lossA lossB
  -- the sides
  obtain ⟨long, sold, bought, h4⟩ := move_works l3 withinB noneA h2 geL
  obtain ⟨short, covered, shorted, h5⟩ := move_works s3 withinA noneB h1 geS
  have geL' := UInt64.le_iff_toNat_le.mp geL
  have geS' := UInt64.le_iff_toNat_le.mp geS
  have mL := TradeSides.move_ok (by omega) h4
  have mS := TradeSides.move_ok (by omega) h5
  have added (s : Side) (f : UInt64) : TradeSides.partsNat s.factor 0 f = 0 := by
    unfold TradeSides.partsNat
    rw [z, Nat.zero_mul, Nat.zero_div]
  have bought0 : bought = 0 := by
    have := mL.added
    rw [sideA, added, z, Nat.zero_mul] at this
    exact UInt64.toNat_inj.mp this
  have shorted0 : shorted = 0 := by
    have := mS.added
    rw [sideB, added, z, Nat.zero_mul] at this
    exact UInt64.toNat_inj.mp this
  subst bought0 shorted0
  have kL := mL.contracts
  have kS := mS.contracts
  have fitL := left_le withinB mL
  have fitS := left_le withinA mS
  have vL := Nat.mul_le_mul_right t.mark.toNat (show long.contracts.toNat ≤ m.long.contracts.toNat by omega)
  have vS := Nat.mul_le_mul_right t.mark.toNat (show short.contracts.toNat ≤ m.short.contracts.toNat by omega)
  have gC := greatest_toNat long.contracts short.contracts
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  obtain ⟨value, h6⟩ := ceil_works (a := Impl.Settle.greatest long.contracts short.contracts) (b := t.mark)
    (d := POS_SCALE) (by decide) (by
      have : max long.contracts.toNat short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
        rcases Nat.le_total long.contracts.toNat short.contracts.toNat with h | h
        · rw [Nat.max_eq_right h]; omega
        · rw [Nat.max_eq_left h]; omega
      rw [gC, e6]
      simp only [Proofs.Settle.ceilDiv_eq]
      omega)
  -- the money: at most the price difference is paid
  have small : gap t o.qty price' < 2 ^ 64 := by
    have q1 : o.qty.toNat ≤ 10 ^ 13 := by omega
    have := Nat.mul_le_mul q1 (show price'.toNat - t.mark.toNat + (t.mark.toNat - price'.toNat) ≤ 10 ^ 12 by omega)
    unfold gap
    simp only [Proofs.Settle.ceilDiv_eq]
    rw [e6]
    omega
  generalize hD : priceDiff t o.qty price' = d at *
  obtain ⟨money', h7, zA, zA', zB, zB'⟩ := pay_works (t := t) (s := split o.qty heldShort heldLong) (qty := o.qty)
    (price := price') (contracts := Impl.Settle.greatest long.contracts short.contracts) (fees := m.fees)
    (premium := Proofs.TradeFill.faded t slot m) (split_ok ..).2.2 ⟨(both true).1, (both false).1⟩ small
  rw [hD] at zA zA' zB zB'
  -- the three words of the premium
  let change : UInt64 := if (split o.qty heldShort heldLong).over + (split o.qty heldShort heldLong).opens != 0 &&
    t.feeBps != 0 then 1 else 0
  let premium : UInt64 := pick change money'.premium m.premium
  let since : UInt64 := pick change slot m.premiumSlot
  let owed' : UInt64 := pick change (pick (m.holdersLong ||| m.holdersShort)
    (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO) m.fundingOwed
  let stood' : UInt64 := pick change (pick (m.holdersLong ||| m.holdersShort) (m.premiumStood + pick (m.holdersLong |||
    m.holdersShort) (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO -
    m.fundingOwed) PREM_ZERO) m.premiumStood
  -- the counts
  have count0 : (count 0).toNat = 0 := rfl
  have count1 (u : UInt64) (h : u ≠ 0) : (count u).toNat = 1 := by
    unfold count
    rw [ite_eq_right h]
    rfl
  have countLe (u : UInt64) : (count u).toNat ≤ 1 := by unfold count; split <;> decide
  have totalA : a.long + a.short = a.short := by rw [sideA, UInt64.zero_add]
  have totalB : b.long + b.short = b.long := by rw [sideB, UInt64.add_zero]
  obtain ⟨nLong, h8, e8⟩ := recount_works (n := m.holdersLong) (a := a.long) (b := b.long) (a' := 0) (b' := sold)
    (by rw [sideA, count0, count1 _ posB]; omega)
    (by rw [sideA, count0, count1 _ posB]; have := countLe sold; omega)
  obtain ⟨nShort, h9, e9⟩ := recount_works (n := m.holdersShort) (a := a.short) (b := b.short) (a' := covered)
    (b' := 0) (by rw [sideB, count0, count1 _ posA]; omega)
    (by rw [sideB, count0, count1 _ posA]; have := countLe covered; omega)
  obtain ⟨openCount, h10, -⟩ := recount_works (n := m.openLegs) (a := a.long + a.short) (b := b.long + b.short)
    (a' := 0 + covered) (b' := sold + 0) (by rw [totalA, totalB, count1 _ posA, count1 _ posB]; omega)
    (by
      rw [totalA, totalB, count1 _ posA, count1 _ posB]
      have := countLe (0 + covered)
      have := countLe (sold + 0)
      omega)
  -- the sides after
  let long' : Side := ⟨long.k, pick (nLong ||| nShort) long.contracts 0, pick nLong long.factor FACTOR_ONE⟩
  let short' : Side := ⟨short.k, pick (nLong ||| nShort) short.contracts 0, pick nShort short.factor FACTOR_ONE⟩
  have keptSide (side : Side) (n u : UInt64) (some_ : u ≠ 0 → n ≠ 0) (any : n ≠ 0 → nLong ||| nShort ≠ 0)
      (h : u ≠ 0) : (⟨side.k, pick (nLong ||| nShort) side.contracts 0, pick n side.factor FACTOR_ONE⟩ : Side) =
        side := by
    rw [pick_eq, pick_eq, ite_eq_right (any (some_ h)), ite_eq_right (some_ h)]
  have keptLong : sold ≠ 0 → long' = long := keptSide long nLong sold
    (fun h e => by
      have := count1 _ h
      rw [e, sideA, count0, count1 _ posB, z] at e8
      omega)
    (fun h e => h (UInt64.or_eq_zero_iff.mp e).1)
  have keptShort : covered ≠ 0 → short' = short := keptSide short nShort covered
    (fun h e => by
      have := count1 _ h
      rw [e, sideB, count0, count1 _ posA, z] at e9
      omega)
    (fun h e => h (UInt64.or_eq_zero_iff.mp e).2)
  have leSide (side : Side) : (pick (nLong ||| nShort) side.contracts 0).toNat ≤ side.contracts.toNat := by
    rw [pick_eq]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  -- both traders
  let m' : Book := ⟨long', short', pool, nLong, nShort, openCount, money'.fees, premium, since, owed', stood'⟩
  have bounds (c : UInt64) (h : c.toNat ≤ short.contracts.toNat ∨ c.toNat ≤ long.contracts.toNat) :
      c.toNat ≤ 10 ^ 13 ∧ c.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    rcases h with h | h
    · have := Nat.mul_le_mul_right t.mark.toNat h
      omega
    · have := Nat.mul_le_mul_right t.mark.toNat h
      omega
  have sA := side_after (t := t) (side := short) (x := covered) (s := sideOf m' 0 covered)
    (bounds _ (.inl (by simp only [sideOf, pick_eq, ite_true]; exact leSide short))) fitS.1 fitS.2 (fun h => by
      simp only [sideOf, pick_eq, ite_true, ite_eq_right h]
      rw [show m'.short = short from keptShort h]
      exact ⟨rfl, rfl⟩)
  have sB := side_after (t := t) (side := long) (x := sold) (s := sideOf m' sold 0)
    (bounds _ (by
      by_cases h : sold = 0
      · refine .inl ?_
        simp only [sideOf, pick_eq, h, ite_true]
        exact leSide short
      · refine .inr ?_
        simp only [sideOf, pick_eq, ite_eq_right h]
        exact leSide long)) fitL.1 fitL.2 (fun h => by
      simp only [sideOf, pick_eq, ite_eq_right h]
      rw [show m'.long = long from keptLong h]
      exact ⟨rfl, rfl⟩)
  obtain ⟨a', freedA, h11, pA, mA, iA⟩ := place_works (t := t) (m := m') (lock := a.lock) (money := x.cash)
    (unpaid := x.unpaid) (long := 0) (short := covered) ⟨bps.1, bps.2.1⟩ minimum (by
      rw [UInt64.zero_add]
      exact sA.1)
  obtain ⟨b', freedB, h12, pB, mB, iB⟩ := place_works (t := t) (m := m') (lock := b.lock) (money := y.cash)
    (unpaid := y.unpaid) (long := sold) (short := 0) ⟨bps.1, bps.2.1⟩ minimum (by
      rw [UInt64.add_zero]
      exact sB.1)
  obtain ⟨maxGap, h13⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g := by
    refine floor_works (by decide) ?_
    rw [UInt64.le_iff_toNat_le] at order
    have := sub_toNat order
    have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
    rw [scale, show BPS_DEN.toNat = 10000 from rfl]
    omega
  have farIs : decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) =
      decide (Proofs.TradeFill.Far t (price')) := by
    refine decide_eq_decide.mpr ?_
    rw [UInt64.lt_iff_toNat_lt, Proofs.TradeStep.gap_eq, (bpsFloor_exact h13).2.1]
    rfl
  have needs (gets pays : UInt64) (c : Int) (g : gets.toNat = (-c).toNat) (q : pays.toNat = c.toNat) :
      (decide (maxGap < Impl.Settle.excess (price') t.mark +
        Impl.Settle.excess t.mark (price')) && decide (gets < pays)) =
      (decide (Proofs.TradeFill.Far t (price')) && decide (0 < c)) := by
    rw [farIs]
    exact congrArg _ (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, g, q]; omega))
  have redA : Reduced t (decide (Proofs.TradeFill.Far t (price'))) m.short m.pool a a'
      ⟨debtA, freedA, money'.buyerGets, money'.buyerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.buyerGets < money'.buyerPays))⟩ d := by
    have written := pA.factor
    have g1 := pA.mm (by rw [UInt64.zero_add]; exact sA.1.2.2.1)
    have g2 := pA.im (by rw [UInt64.zero_add]; exact sA.1.2.2.1)
    have g3 := pA.lock
    have g4 := pA.freed
    rw [UInt64.zero_add, sA.2] at g1 g2
    have g5 := margin_falls (t := t.toTerms) (bps := t.mmBps) withinA.written mS
    have g6 := margin_falls (t := t.toTerms) (bps := t.imBps) withinA.written mS
    refine ⟨⟨?_, mA⟩, ⟨?_, iA⟩, ⟨by omega, by omega⟩, dA, ?_, ⟨zA', zA⟩, needs _ _ _ zA' zA⟩
    · rw [totalA]
      omega
    · rw [totalA]
      omega
    · dsimp only [asTrader]
      omega
  have redB : Reduced t (decide (Proofs.TradeFill.Far t (price'))) m.long m.pool b b'
      ⟨debtB, freedB, money'.sellerGets, money'.sellerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.sellerGets < money'.sellerPays))⟩
      (-d) := by
    have g1 := pB.mm (by rw [UInt64.add_zero]; exact sB.1.2.2.1)
    have g2 := pB.im (by rw [UInt64.add_zero]; exact sB.1.2.2.1)
    have g3 := pB.lock
    have g4 := pB.freed
    rw [UInt64.add_zero, sB.2] at g1 g2
    have g5 := margin_falls (t := t.toTerms) (bps := t.mmBps) withinB.written mL
    have g6 := margin_falls (t := t.toTerms) (bps := t.imBps) withinB.written mL
    refine ⟨⟨?_, mB⟩, ⟨?_, iB⟩, ⟨by omega, by omega⟩, dB, ?_, ⟨by dsimp only; omega, zB⟩, needs _ _ _ (by omega) zB⟩
    · rw [totalB]
      omega
    · rw [totalB]
      omega
    · dsimp only [asTrader]
      omega
  have roomA := pA.freed
  have roomB := pB.freed
  -- everything in the form of `fill`
  have g3 : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.lock, a.long + a.short, a.factor, a.entryK, a.unpaid, 0, 0⟩
      ⟨b.lock, b.long + b.short, b.factor, b.entryK, b.unpaid, 0, 0⟩).eval =
      .ok (pool, x, y, debtA, debtB) := by
    rw [pick_eq, pick_eq, ite_eq_left sideA, ite_eq_right posB]
    exact h3
  have g4 : (Impl.TradeSides.move m.long b.long b.factor heldLong ((split o.qty heldShort heldLong).takenOff false)
      a.long a.factor ((split o.qty heldShort heldLong).charged true)).eval = .ok (long, sold, 0) := by
    rw [(both false).2, (both true).1]
    exact h4
  have g5 : (Impl.TradeSides.move m.short a.short a.factor heldShort ((split o.qty heldShort heldLong).takenOff true)
      b.short b.factor ((split o.qty heldShort heldLong).charged false)).eval = .ok (short, covered, 0) := by
    rw [(both true).2, (both false).1]
    exact h5
  have c1 : decide (0 < o.qty) = true := decide_eq_true some
  refine ⟨m', a', ⟨debtA, freedA, money'.buyerGets, money'.buyerPays,
      (decide (maxGap < Impl.Settle.excess (price') t.mark + Impl.Settle.excess t.mark (price')) &&
        decide (money'.buyerGets < money'.buyerPays))⟩, b',
    ⟨debtB, freedB, money'.sellerGets, money'.sellerPays, (decide (maxGap < Impl.Settle.excess (price') t.mark +
      Impl.Settle.excess t.mark (price')) && decide (money'.sellerGets < money'.sellerPays))⟩,
    ?_, redA, redB, by dsimp only; omega⟩
  simp only [fill, near_eq, dear_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  rw [hP]
  exact ⟨heldShort, h1, heldLong, h2, (), c1, maxGap, h13, (), by rw [decide_eq_true closes]; rfl,
    (), by rw [decide_eq_true opens]; rfl, (), by rw [decide_eq_true opens]; rfl, _, g3, _, g4, _, g5, value, h6, (),
    by rw [decide_eq_true opens]; rfl, money', h7, _, h8, _, h9, _, h10, _, h11, _, h12,
    by rw [(both true).1, (both false).1]; rfl⟩

/-- **Reducing works** (23b). At the mark always: the ages of the prices and the margins do not matter. At any other
    price if all prices of the one who pays are young and he can afford it: maintenance margins, and initial margins
    only outside the band. -/
theorem reduces {t : Terms} {youngA youngB : Bool} {otherA otherB : UInt64} {o : Order} {slot : UInt64} {m : Book}
    {a b : Position}
    {p q : Purse}
    (limits : InLimits t m) (some : 0 < o.qty) (high : o.price.toNat ≤ 10 ^ 12)
    -- both hold the quantity, on the right side
    (sides : a.long = 0 ∧ b.short = 0)
    (within : Within m.short a.short a.factor ∧ Within m.long b.long b.factor)
    (holdA : o.qty.toNat ≤ a.short.toNat * m.short.factor.toNat / (a.factor.toNat * PARTS.toNat))
    (holdB : o.qty.toNat ≤ b.long.toNat * m.long.factor.toNat / (b.factor.toNat * PARTS.toNat))
    (holders : 1 ≤ m.holdersLong.toNat ∧ 1 ≤ m.holdersShort.toNat)
    -- the sums of the market and of both portfolios contain these two positions, and all money is in one vault
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat) (legs : 2 ≤ m.openLegs.toNat)
    (partsA : Contains p a) (partsB : Contains q b)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64)
    -- both can pay their losses (2b)
    (canA : lossOf m.short.k m.pool (asTrader a) ≤ p.free.toNat + a.lock.toNat)
    (canB : lossOf m.long.k m.pool (asTrader b) ≤ q.free.toNat + b.lock.toNat)
    -- the one who pays a price difference
    (payA : let d := priceDiff t o.qty (pick o.price o.price t.mark)
      0 < d → youngA = true ∧
        Affords t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.short m.pool p a d.toNat)
    (payB : let d := priceDiff t o.qty (pick o.price o.price t.mark)
      0 < -d → youngB = true ∧
        Affords t (decide (Proofs.TradeFill.Far t (pick o.price o.price t.mark))) m.long m.pool q b (-d).toNat) :
    ∃ r, (single t youngA youngB otherA otherB o slot m a b p q).eval = .ok r := by
  have lA := partsA.parts.1
  have lB := partsB.parts.1
  dsimp only at payA payB
  -- whoever gets the price difference gets no more than the other one has after his loss
  have most : let d := priceDiff t o.qty (pick o.price o.price t.mark)
      lossOf m.short.k m.pool (asTrader a) + d.toNat ≤ p.free.toNat + a.lock.toNat ∧
      lossOf m.long.k m.pool (asTrader b) + (-d).toNat ≤ q.free.toNat + b.lock.toNat := by
    dsimp only
    constructor
    · by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
      · have := (payA h).2.mm
        omega
      · omega
    · by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
      · have := (payB h).2.mm
        omega
      · omega
  dsimp only at most
  obtain ⟨m', a', ta, b', tb, whole, redA, redB, room⟩ := fill_reduces (slot :=
      slot) limits some high sides within holdA holdB
    owed legs holders (by omega)
  have dA := redA.debt
  have dB := redB.debt
  have fA := redA.freed
  have fB := redB.freed
  have gA := redA.money.1
  have gB := redB.money.1
  -- the credit can be computed: the pool's money stays countable
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, book, -⟩ := (Proofs.TradeFill.fill_ok whole).parts
  have lockA := partsA.parts.1
  have lockB := partsB.parts.1
  have most' : ta.debt.toNat ≤ p.free.toNat ∧ tb.debt.toNat ≤ q.free.toNat := by omega
  have writtenA : Written (a.long + a.short) a.factor := by
    rw [sides.1, UInt64.zero_add]
    exact within.1.written
  have writtenB : Written (b.long + b.short) b.factor := by
    rw [sides.2, UInt64.add_zero]
    exact within.2.written
  have counted := CreditSafe.credit_after writtenA writtenB book (by dsimp only; omega)
  obtain ⟨ca, hca, -⟩ := counted a'.unpaid
  obtain ⟨cb, hcb, -⟩ := counted b'.unpaid
  obtain ⟨p1, p2, j1, j2, j3⟩ := purse_works (credit := Impl.Settle.plus otherA ca) partsA redA canA (by omega) payA
  obtain ⟨q1, q2, j4, j5, j6⟩ := purse_works (credit := Impl.Settle.plus otherB cb) partsB redB canB (by omega) payB
  simp only [single, Scalar.eval_ok_bind]
  exact ⟨_, _, whole, p1, j1, q1, j4, p2, j2, q2, j5, ca, hca, cb, hcb, (), j3, (), j6, rfl⟩

end Percolator.Core.Proofs.TradeReduces
