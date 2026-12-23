import Percolator.Core.Proofs.TradeWorks

/-! # Two traders who reduce are never refused (trade sentence 23b)

`reduces`: in mode 1 at the mark price a fill always works, whatever the margins are and however old the price is, if
both hold the quantity and can pay their losses. -/
namespace Percolator.Core.Proofs.TradeReduces

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool settle excess setMargins)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff pay Money)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeStep (gap gap_eq feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok pay_ok)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill

/-- Whether a trader is broke does not depend on what the market owes. -/
theorem can_any {k : UInt64} {p p' : Pool} {x : Impl.Settle.Trader}
    (h : 0 ≤ (x.unpaid.toNat : Int) + x.cash.toNat + booked k p x) :
    0 ≤ (x.unpaid.toNat : Int) + x.cash.toNat + booked k p' x := by
  have := p.owed.toNat_lt
  have := p'.owed.toNat_lt
  have := x.unpaid.toNat_lt
  unfold booked at *
  omega

/-- Booking both works if neither is broke. Together the pool and both traders keep their money. -/
theorem bookBoth_works {t : Terms} {kA kB : UInt64} {p : Pool} {a b : Impl.Settle.Trader}
    (bps : t.lendBps.toNat ≤ 10000) (owed : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat)
    (money : p.insurance.toNat + p.cash.toNat + a.cash.toNat + b.cash.toNat < 2 ^ 64)
    (canA : 0 ≤ (a.unpaid.toNat : Int) + a.cash.toNat + booked kA p a)
    (canB : 0 ≤ (b.unpaid.toNat : Int) + b.cash.toNat + booked kB p b) :
    ∃ p' a' b', (bookBoth t.toTerms kA kB p a b).eval = .ok (p', a', b') ∧
      p'.insurance.toNat + p'.cash.toNat + a'.cash.toNat + b'.cash.toNat =
        p.insurance.toNat + p.cash.toNat + a.cash.toNat + b.cash.toNat := by
  obtain ⟨p1, a1, h1⟩ := settle_works (by omega) (by omega) canA
  obtain ⟨m1, -, -⟩ := settle_ok t.lendBps h1
  have e1 := m1.money
  have o1 := m1.owed
  obtain ⟨p2, b1, h2⟩ := settle_works (k := kB) (p := p1) (x := b) (by omega) (by omega) (can_any canB)
  obtain ⟨m2, -, -⟩ := settle_ok t.lendBps h2
  have e2 := m2.money
  have o2 := m2.owed
  obtain ⟨⟨p', a', b'⟩, h3⟩ := payBoth_works (t := t.toTerms) (p := p2) (a := a1) (b := b1) bps (by omega) (by omega)
  have h : (bookBoth t.toTerms kA kB p a b).eval = .ok (p', a', b') := by
    simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_require]
    exact ⟨_, h1, _, h2, (), rfl, h3⟩
  refine ⟨p', a', b', h, ?_⟩
  obtain ⟨p3, h4, h5⟩ := TradeBook.payBoth_eq h3
  have e4 := (payGains_ok h4).1.money
  have e5 := (payGains_ok h5).1.money
  omega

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

/-- What a position is worth can always be computed. -/
theorem worth_works {s : Side} {units : UInt64} (hu : units.toNat ≤ s.units.toNat) :
    ∃ held, (Impl.TradeFill.worth s units).eval = .ok held := by
  unfold Impl.TradeFill.worth
  rw [Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · rename_i c
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
    refine floor_works (by omega) (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) s.contracts.toNat_lt)
    exact Nat.mul_le_mul_right _ hu

/-- A trade at the mark in which nobody opens costs nothing, so its money part always works. -/
theorem pay_works {t : Terms} {s : Split} {qty contracts : UInt64} {m : Money}
    (free : s.charged true = 0 ∧ s.charged false = 0) :
    ∃ z, (pay t s qty t.mark contracts m).eval = .ok z ∧ z.buyer = m.buyer ∧ z.seller = m.seller := by
  have g : excess t.mark t.mark + excess t.mark t.mark = 0 :=
    UInt64.toNat_inj.mp (by rw [gap_eq]; simp)
  have z : (0 : UInt64).toNat = 0 := rfl
  have h1 : (mulDivCeil qty 0 POS_SCALE).eval = .ok 0 :=
    (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, by rw [z, Nat.mul_zero]; decide, by rw [z, Nat.mul_zero]; decide,
      by rw [z, Nat.mul_zero]; decide⟩
  have h2 : (Impl.Settle.shareOfValue t.mark 0 t.feeBps).eval = .ok 0 := by
    simp only [Impl.Settle.shareOfValue, Scalar.eval_ok_bind]
    refine ⟨0, (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩,
      (mulDivCeil_eval_ok_iff ..).mpr ⟨by decide, ?_, ?_, ?_⟩⟩ <;> rw [z, Nat.zero_mul] <;> decide
  have a0 (x : UInt64) (e : UInt64) : (checkedAdd x 0 e).eval = .ok x := by
    have := add_works (a := x) (b := 0) (by have := x.toNat_lt; omega) e
    rwa [UInt64.add_zero] at this
  have s0 (x : UInt64) (e : UInt64) : (checkedSub x 0 e).eval = .ok x := by
    have := sub_works (a := x) (b := 0) (by omega) e
    rwa [UInt64.sub_zero] at this
  simp only [pay, free.1, free.2, Scalar.eval_ok_bind, g]
  have d : (if t.mark ≤ t.mark then (0 : UInt64) else 0) = 0 := by split <;> rfl
  refine ⟨_, ⟨0, h1, 0, h2, 0, h2, m.buyer, ?_, m.buyer, ?_, m.buyer, s0 _ _, m.seller, ?_, m.seller, ?_, m.seller,
    s0 _ _, 0, a0 _ _, m.fees, a0 _ _, rfl⟩, rfl, rfl⟩
  · rw [d]; exact a0 _ _
  · rw [d]; exact s0 _ _
  · rw [d]; exact a0 _ _
  · rw [d]; exact s0 _ _

/-- The limits of the program for the numbers that a trade reads (`Limits`). -/
structure InLimits (t : Terms) (m : Book) : Prop where
  bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000 ∧ t.lendBps.toNat ≤ 10000
  order : t.mmBps ≤ t.imBps
  minimum : t.minMargin.toNat ≤ 10 ^ 17
  mark : t.mark.toNat ≤ 10 ^ 12
  long : m.long.contracts.toNat ≤ m.long.units.toNat ∧ m.long.units ≤ MAX_RAW ∧ m.long.contracts.toNat ≤ 10 ^ 13 ∧
    m.long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23
  short : m.short.contracts.toNat ≤ m.short.units.toNat ∧ m.short.units ≤ MAX_RAW ∧
    m.short.contracts.toNat ≤ 10 ^ 13 ∧ m.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23

/-- Setting the margins and sums of a trader who need not have full margin always works. -/
theorem close_works {t : Terms} {m : Book} {x : Trader} {cash unpaid long short : UInt64}
    (bps : t.mmBps.toNat ≤ 10000 ∧ t.imBps.toNat ≤ 10000) (minimum : t.minMargin.toNat ≤ 10 ^ 17)
    (side : (sideOf m long short).contracts.toNat ≤ 10 ^ 13 ∧
      (sideOf m long short).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      (long + short).toNat ≤ (sideOf m long short).units.toNat)
    (parts : Contains x) (sums : x.allMm.toNat ≤ 2 ^ 62 ∧ x.allIm.toNat ≤ 2 ^ 62)
    (money : cash.toNat + x.locked.toNat < 2 ^ 64 + x.lock.toNat) :
    ∃ x', (close t m x cash unpaid long short false).eval = .ok x' := by
  obtain ⟨c1, c2, c3⟩ := parts
  rw [UInt64.le_iff_toNat_le] at c1 c2 c3
  obtain ⟨y, h1, b1, b2⟩ := setMargins_works (t := t.toTerms) (s := sideOf m long short)
    (x := ⟨0, long + short, 0, 0, 0, 0⟩) bps minimum side.1 side.2.1 side.2.2
  have s1 := sub_toNat c1
  have s2 := sub_toNat c2
  have s3 := sub_toNat c3
  have l := least_toNat cash y.mm
  have s4 := sub_toNat (a := cash) (b := Impl.Settle.least cash y.mm) (by omega)
  have b3 := x.locked.toNat_lt
  have e3 := add_toNat (a := x.locked - x.lock) (b := Impl.Settle.least cash y.mm) (by omega)
  have h2 := add_works (a := x.allMm - x.mm) (b := y.mm) (by omega)
  have h3 := add_works (a := x.allIm - x.im) (b := y.im) (by omega)
  have h4 := add_works (a := x.locked - x.lock) (b := Impl.Settle.least cash y.mm) (by omega)
  have h5 := add_works (a := cash - Impl.Settle.least cash y.mm)
    (b := x.locked - x.lock + Impl.Settle.least cash y.mm) (by omega)
  simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  exact ⟨_, y, h1, _, h2 _, _, h3 _, _, h4 _, _, h5 _, (), rfl, rfl⟩

/-- **Reducing at the mark always works** (23b). `young` and the margins do not matter. -/
theorem reduces {t : Terms} {young : Bool} {o : Order} {m : Book} {a b : Trader} (limits : InLimits t m)
    (mode : o.mode = 1) (some : 0 < o.qty) (atMark : o.price = 0 ∨ o.price = t.mark)
    -- both hold the quantity, on the right side
    (sides : a.long = 0 ∧ b.short = 0) (units : a.short ≤ m.short.units ∧ b.long ≤ m.long.units)
    (holdA : o.qty.toNat ≤ TradeSides.worth m.short.units.toNat m.short.contracts.toNat a.short.toNat)
    (holdB : o.qty.toNat ≤ TradeSides.worth m.long.units.toNat m.long.contracts.toNat b.long.toNat)
    -- the sums of the market and of both portfolios contain these two positions, and all money is in one vault
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat) (legs : 2 ≤ m.openLegs.toNat)
    (partsA : Contains a) (partsB : Contains b) (sumsA : a.allMm.toNat ≤ 2 ^ 62 ∧ a.allIm.toNat ≤ 2 ^ 62)
    (sumsB : b.allMm.toNat ≤ 2 ^ 62 ∧ b.allIm.toNat ≤ 2 ^ 62)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + a.free.toNat + a.locked.toNat + b.free.toNat +
      b.locked.toNat < 2 ^ 64)
    -- both can pay their losses (2b)
    (canA : 0 ≤ (a.unpaid.toNat : Int) + (a.free.toNat + a.lock.toNat : Nat) +
      booked m.short.k m.pool ⟨a.free + a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩)
    (canB : 0 ≤ (b.unpaid.toNat : Int) + (b.free.toNat + b.lock.toNat : Nat) +
      booked m.long.k m.pool ⟨b.free + b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩) :
    ∃ r, (fill t young o m a b).eval = .ok r := by
  obtain ⟨bps, order, minimum, mark, ⟨l1, l2, l3, l4⟩, ⟨s1, s2, s3, s4⟩⟩ := limits
  obtain ⟨sideA, sideB⟩ := sides
  obtain ⟨unitsA, unitsB⟩ := units
  rw [UInt64.le_iff_toNat_le] at unitsA unitsB
  have z : (0 : UInt64).toNat = 0 := rfl
  have price : pick o.price o.price t.mark = t.mark := by
    rw [pick_eq]
    rcases atMark with h | h <;> simp [h]
  have q0 : 0 < o.qty.toNat := UInt64.lt_iff_toNat_lt.mp some
  -- what both hold, in contracts
  obtain ⟨heldShort, h1⟩ := worth_works unitsA
  obtain ⟨heldLong, h2⟩ := worth_works unitsB
  have eS := worth_ok h1
  have eL := worth_ok h2
  have geS : o.qty ≤ heldShort := UInt64.le_iff_toNat_le.mpr (by omega)
  have geL : o.qty ≤ heldLong := UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨closes, opens, over, both⟩ := split_closes geS geL
  -- booking
  have lA := partsA.2.2
  have lB := partsB.2.2
  rw [UInt64.le_iff_toNat_le] at lA lB
  have cA := add_toNat (a := a.free) (b := a.lock) (by omega)
  have cB := add_toNat (a := b.free) (b := b.lock) (by omega)
  rw [← cA] at canA
  rw [← cB] at canB
  obtain ⟨pool, x, y, h3, kept⟩ := bookBoth_works (t := t) (kA := m.short.k) (kB := m.long.k) (p := m.pool)
    (a := ⟨a.free + a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩)
    (b := ⟨b.free + b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩) bps.2.2 owed (by dsimp only; omega)
    canA canB
  dsimp only at kept
  -- the sides
  obtain ⟨long, sold, h4⟩ := move_works l1 l2 unitsB eL geL
  obtain ⟨short, covered, h5⟩ := move_works s1 s2 unitsA eS geS
  have mL := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr l1) (UInt64.le_iff_toNat_le.mpr unitsB) eL geL h4
  have mS := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr s1) (UInt64.le_iff_toNat_le.mpr unitsA) eS geS h5
  have uL := mL.units
  have uS := mS.units
  have kL := mL.contracts
  have kS := mS.contracts
  have nL := mL.enough
  have nS := mS.enough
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
      unfold ceilDiv
      omega)
  -- the money: nothing is paid
  obtain ⟨money', h7, zA, zB⟩ := pay_works (t := t) (s := split o.qty heldShort heldLong) (qty := o.qty)
    (contracts := Impl.Settle.greatest long.contracts short.contracts) (m := ⟨x.cash, y.cash, m.fees, m.premium⟩)
    ⟨(both true).1, (both false).1⟩
  have rA := sub_toNat nS
  have rB := sub_toNat nL
  -- the count of positions
  have count (u : UInt64) : (if u = 0 then (0 : UInt64) else 1).toNat ≤ 1 := by split <;> decide
  have two (u v : UInt64) : ((if u = 0 then (0 : UInt64) else 1) + if v = 0 then 0 else 1).toNat ≤ 2 := by
    have := count u
    have := count v
    rw [add_toNat (by omega)]
    omega
  have posA : a.long + a.short ≠ 0 := fun h => by
    rw [sideA, UInt64.zero_add] at h
    rw [h] at holdA
    simp only [z, TradeSides.worth, Nat.zero_mul, Nat.zero_div, ite_self] at holdA
    omega
  have posB : b.long + b.short ≠ 0 := fun h => by
    rw [sideB, UInt64.add_zero] at h
    rw [h] at holdB
    simp only [z, TradeSides.worth, Nat.zero_mul, Nat.zero_div, ite_self] at holdB
    omega
  have h8 := sub_works (a := m.openLegs) (b := (1 : UInt64) + 1) legs
  have fewer := sub_toNat (a := m.openLegs) (b := (1 : UInt64) + 1) legs
  have b8 := m.openLegs.toNat_lt
  have h9 := add_works (a := m.openLegs - (1 + 1)) (b := (if a.long + 0 + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + 0) = 0 then 0 else 1) (by
    have := two (a.long + 0 + (a.short - covered)) (b.long - sold + (b.short + 0))
    have : ((1 : UInt64) + 1).toNat = 2 := rfl
    omega)
  -- both traders
  generalize hN : m.openLegs - (1 + 1) + ((if a.long + 0 + (a.short - covered) = 0 then 0 else 1) +
      if b.long - sold + (b.short + 0) = 0 then 0 else 1) = openCount at h9
  obtain ⟨a', h10⟩ := close_works (t := t) (m := ⟨long, short, pool, openCount, money'.fees, money'.premium⟩) (x := a)
    (cash := money'.buyer) (unpaid := x.unpaid) (long := a.long + 0) (short := a.short - covered)
    ⟨bps.1, bps.2.1⟩ minimum (by
      rw [sideA, UInt64.add_zero]
      simp only [sideOf, pick_eq, ite_true, UInt64.zero_add, rA]
      omega) partsA sumsA (by rw [zA]; dsimp only; omega)
  obtain ⟨b', h11⟩ := close_works (t := t) (m := ⟨long, short, pool, openCount, money'.fees, money'.premium⟩) (x := b)
    (cash := money'.seller) (unpaid := y.unpaid) (long := b.long - sold) (short := b.short + 0)
    ⟨bps.1, bps.2.1⟩ minimum (by
      rw [sideB, UInt64.add_zero]
      simp only [sideOf, pick_eq, UInt64.add_zero]
      split
      · rename_i h
        rw [h, z]
        omega
      · rw [rB]
        omega) partsB sumsB (by rw [zB]; dsimp only; omega)
  have gap0 : excess t.mark t.mark + excess t.mark t.mark = 0 := UInt64.toNat_inj.mp (by rw [gap_eq]; simp)
  obtain ⟨maxGap, h12⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g := by
    refine floor_works (by decide) ?_
    rw [UInt64.le_iff_toNat_le] at order
    have := sub_toNat order
    have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
    rw [scale, show BPS_DEN.toNat = 10000 from rfl]
    omega
  -- everything in the form of `fill`
  have longB : b.long ≠ 0 := fun h => posB (by rw [h, sideB]; rfl)
  have g3 : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.free + a.lock, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩
      ⟨b.free + b.lock, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩).eval = .ok (pool, x, y) := by
    rw [pick_eq, pick_eq, ite_eq_left sideA, ite_eq_right longB]
    exact h3
  have g4 : (Impl.TradeSides.move m.long b.long heldLong ((split o.qty heldShort heldLong).takenOff false)
      ((split o.qty heldShort heldLong).charged true)).eval = .ok (long, sold, 0) := by
    rw [(both false).2, (both true).1]
    exact h4
  have g5 : (Impl.TradeSides.move m.short a.short heldShort ((split o.qty heldShort heldLong).takenOff true)
      ((split o.qty heldShort heldLong).charged false)).eval = .ok (short, covered, 0) := by
    rw [(both true).2, (both false).1]
    exact h5
  rw [← price] at h7
  have g8 (e : UInt64) : (checkedSub m.openLegs ((if a.long + a.short = 0 then 0 else 1) +
      if b.long + b.short = 0 then 0 else 1) e).eval = .ok (m.openLegs - (1 + 1)) := by
    rw [ite_eq_right posA, ite_eq_right posB]
    exact h8 e
  have g10 : (close t ⟨long, short, pool, openCount, money'.fees, money'.premium⟩ a money'.buyer x.unpaid (a.long + 0)
      (a.short - covered) ((split o.qty heldShort heldLong).charged true != 0 || money'.buyer < x.cash)).eval =
      .ok a' := by
    rw [(both true).1, zA, show ((0 : UInt64) != 0 || decide (x.cash < x.cash)) = false by
      simp [UInt64.lt_irrefl], ← zA]
    exact h10
  have g11 : (close t ⟨long, short, pool, openCount, money'.fees, money'.premium⟩ b money'.seller y.unpaid
      (b.long - sold) (b.short + 0)
      ((split o.qty heldShort heldLong).charged false != 0 || money'.seller < y.cash)).eval =
      .ok b' := by
    rw [(both false).1, zB, show ((0 : UInt64) != 0 || decide (y.cash < y.cash)) = false by
      simp [UInt64.lt_irrefl], ← zB]
    exact h11
  have c1 : (decide (0 < o.qty) && allowed o.mode o.qty heldShort heldLong) = true := by
    rw [mode, decide_eq_true some, Bool.true_and, allowed_iff]
    exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨geS, geL⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  simp only [fill, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  exact ⟨_, heldShort, h1, heldLong, h2, (), c1, maxGap, h12, (), by rw [decide_eq_true closes]; rfl,
    (), by rw [decide_eq_true opens]; rfl, (), by rw [decide_eq_true closes]; rfl, _, add_works (by omega) _, _,
    add_works (by omega) _, _, g3, _, g4, _, g5, value, h6, (), by rw [decide_eq_true opens]; rfl, money', h7, _, g8 _,
    _, h9 _, a', g10, b', g11, rfl⟩

end Percolator.Core.Proofs.TradeReduces
