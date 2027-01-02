import Percolator.Core.Proofs.TradeAffordsFill

/-! # A trade that both can afford is never refused (trade sentence 17, on the calculation)

`single_works`: the fill and both money checks succeed for every order that the market allows and that both traders can
afford. A liquidation may have cut the market: then the margins are asked with a little to spare (`TradeSize`). Unpaid
gains count towards initial margins in the share that the market had money for BEFORE the trade, which is at most what
the program counts after it. What is assumed is what the
promise's `CanTrade` and `Sane` say, as numbers; nothing about the program that calls the calculation is said here. -/
namespace Percolator.Core.Proofs.TradeAffords

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle (Side Pool excess least)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff pay Money)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.TradeBook (bookBoth)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeStep (gap gap_eq feeOf priceDiff)
open Percolator.Core.Proofs.TradeMoney (split_ok takenOff_ok pay_ok)
open Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill Percolator.Core.Proofs.TradeReduces
open Percolator.Core.Proofs.CreditSafe (shareNat fundsNat)
open Percolator.Core.Proofs.TradeCredit (gainOf fill_credit)
open Percolator.Core.Proofs.TradeEffects (heldOf position Sound)
open Percolator.Core.Proofs.TradeSides (Moved partsNat)
open Percolator.Core.Proofs.TradeSize (askedMargin move_runs fill_margins sizeA sizeB)

/-! ## The money checks -/

/-- After his loss, `cost` and no gain, the trader has the maintenance margins of all his positions, the traded one
    with `mm` and `im`, and the initial margins too if `initial` (`Affords` of the promise). -/
structure Pays (k : UInt64) (m : Pool) (p : Purse) (x : Position) (mm im : Nat) (cost : Int) (credit : Nat)
    (initial : Prop) : Prop where
  /-- The locks of the other positions are full. -/
  others : p.allMm.toNat + x.lock.toNat = p.locked.toNat + x.mm.toNat
  mm : (lossOf k m (asTrader x) : Int) + cost + mm ≤ p.free.toNat + x.lock.toNat
  im : initial → (lossOf k m (asTrader x) : Int) + cost + im + p.allIm.toNat ≤
    p.free.toNat + p.locked.toNat + x.im.toNat + credit

/-- The gains that the buyer and the seller have booked in this market. The seller is booked second. -/
def buyerGain (m : Book) (a : Position) : Nat := gainOf (pick a.long m.long.k m.short.k) m.pool (asTrader a)
def sellerGain (m : Book) (a b : Position) : Nat := gainOf (pick b.long m.long.k m.short.k)
  { m.pool with owed := UInt64.ofNat (m.pool.owed.toNat - a.unpaid.toNat + buyerGain m a) } (asTrader b)

/-- What a booked gain counts towards the initial margins, told before the fill: the share by the money that the market
    has now, of what it will owe after the booking. -/
def creditBefore (t : Terms) (m : Book) (a b : Position) (gain : Nat) : Nat :=
  if t.active then shareNat (fundsNat t.toTerms m.pool) gain
    (m.pool.owed.toNat - a.unpaid.toNat - b.unpaid.toNat + buyerGain m a + sellerGain m a b)
  else 0

/-- After such a fill the purse can be settled and passes the check. -/
theorem purse_pays {k : UInt64} {m : Pool} {p : Purse} {x y : Position} {n : Tally} {mm im : Nat} {cost : Int}
    {needs young : Bool} {credit : UInt64} {bonus : Nat} (c : Contains p x) (r : After k m x y n mm im cost needs)
    -- what the check is given, is worth: at least `bonus` on top of what stays of this position's money
    (worth : x.lock.toNat + n.debt.toNat + bonus ≤ n.freed.toNat + y.lock.toNat + lossOf k m (asTrader x) +
      credit.toNat ∨ credit = Impl.Settle.most)
    (can : lossOf k m (asTrader x) ≤ p.free.toNat + x.lock.toNat)
    (money : p.free.toNat + p.locked.toNat + n.freed.toNat + y.lock.toNat + n.gets.toNat <
      2 ^ 64 + n.debt.toNat + x.lock.toNat)
    (pays : needs = true ∨ 0 < cost → young = true ∧ Pays k m p x mm im cost bonus (needs = true)) :
    ∃ p1 p2, (p.add x y n).eval = .ok p1 ∧ p1.settled.eval = .ok p2 ∧
      ((topUp p2 y).1.check young credit).eval = .ok () := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6⟩ := c
  obtain ⟨⟨m1, m2⟩, ⟨i1, i2⟩, ⟨l1, l2⟩, debt, kept, paid, hneeds⟩ := r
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
    Nat.zero_add, Bool.false_eq_true, false_or] at k1 k2 k3 k4 k5 k6 k7 k8
  rw [hneeds] at k8
  have f' := congrArg UInt64.toNat f
  have enough : p1.sum.pays.toNat ≤ p1.free.toNat - p1.sum.debt.toNat + p1.sum.freed.toNat + p1.sum.gets.toNat := by
    by_cases more : 0 < cost
    · have := (pays (.inr more)).2.mm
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
  have more : needs = true ∨ 0 < cost := by
    rcases more with a | a
    · exact .inl (k8.mp a)
    · exact .inr (by omega)
  obtain ⟨yes, ⟨a1, a2, a3⟩⟩ := pays more
  refine ⟨yes, ?_, fun needs => ?_⟩
  · dsimp only [topUp]
    rw [q1, q2]
    exact UInt64.toNat_inj.mp (by omega)
  · dsimp only [topUp] at needs
    rw [q4] at needs
    have a3 := a3 (k8.mp needs)
    dsimp only [topUp]
    rw [q1, q3]
    have := p1.allIm.toNat_lt
    have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
    rcases worth with w | w
    · omega
    · rw [w, top]
      omega

/-- **Every order that the market allows and both can afford works** (17): the fill and both checks succeed. Whoever
    takes on no contracts and pays nothing needs nothing but the money for their loss; who only reduces and pays inside
    the band needs maintenance margins, not initial ones. -/
theorem single_works {t : Terms} {youngA youngB : Bool} {otherA otherB : UInt64} {o : Order} {slot : UInt64} {m : Book}
    {a b : Position} {p q : Purse} (limits : InLimits t m) (ok : Allowed t o m a b) (sums : Sums t o m a b)
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat)
    -- the sums of both portfolios contain these positions, and all money is in one vault
    (partsA : Contains p a) (partsB : Contains q b)
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64)
    -- both can pay their losses (`Ready`)
    (canA : lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) ≤ p.free.toNat + a.lock.toNat)
    (canB : lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) ≤ q.free.toNat + b.lock.toNat)
    -- who opens, takes over or pays has young prices and can afford it (`Affords`)
    (payA : (splitOf o m a b).charged true ≠ 0 ∨ 0 < costA t o m a b →
      youngA = true ∧ Pays (pick a.long m.long.k m.short.k) m.pool p a
        (askedMargin t (sizeA o m a) t.mmBps) (askedMargin t (sizeA o m a) t.imBps) (costA t o m a b)
        (otherA.toNat + creditBefore t m a b (buyerGain m a))
        ((splitOf o m a b).charged true ≠ 0 ∨
          Far t (pick o.price o.price t.mark) ∧ 0 < costA t o m a b))
    (payB : (splitOf o m a b).charged false ≠ 0 ∨ 0 < costB t o m a b →
      youngB = true ∧ Pays (pick b.long m.long.k m.short.k) m.pool q b
        (askedMargin t (sizeB o m b) t.mmBps) (askedMargin t (sizeB o m b) t.imBps) (costB t o m a b)
        (otherB.toNat + creditBefore t m a b (sellerGain m a b))
        ((splitOf o m a b).charged false ≠ 0 ∨
          Far t (pick o.price o.price t.mark) ∧ 0 < costB t o m a b)) :
    ∃ r, (single t youngA youngB otherA otherB o slot m a b p q).eval = .ok r := by
  have lA := partsA.parts.1
  have lB := partsB.parts.1
  -- whoever gets the price difference gets no more than the other one has after his loss
  have payerA : 0 < priceDiff t o.qty (pick o.price o.price t.mark) →
      lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) + (costA t o m a b).toNat ≤
        p.free.toNat + a.lock.toNat := by
    intro h
    have := (payA (.inr (by unfold costA; omega))).2.mm
    omega
  have payerB : 0 < -priceDiff t o.qty (pick o.price o.price t.mark) →
      lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) + (costB t o m a b).toNat ≤
        q.free.toNat + b.lock.toNat := by
    intro h
    have := (payB (.inr (by unfold costB; omega))).2.mm
    omega
  have small : gap t o.qty (pick o.price o.price t.mark) < 2 ^ 64 := by
    have cases_ : priceDiff t o.qty (pick o.price o.price t.mark) = gap t o.qty (pick o.price o.price t.mark) ∨
        priceDiff t o.qty (pick o.price o.price t.mark) = -(gap t o.qty (pick o.price o.price t.mark) : Int) := by
      unfold priceDiff
      split <;> simp
    rcases cases_ with e | e
    · by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
      · have := payerA h
        unfold costA at this
        omega
      · omega
    · by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
      · have := payerB h
        unfold costB at this
        omega
      · omega
  have feeSmall (x : Int) (fee : Nat) (hf : fee < 2 ^ 63) (h : x ≤ 0) : (x + fee).toNat < 2 ^ 64 := by omega
  have feeA : feeOf t ((splitOf o m a b).charged true) < 2 ^ 63 ∨
      feeOf t ((splitOf o m a b).charged true) < 2 ^ 64 := .inr (by have := sums.fees; omega)
  have buyer : (costA t o m a b).toNat < 2 ^ 64 := by
    by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerA h
      have := p.free.toNat_lt
      omega
    · unfold costA
      have := sums.fees
      omega
  have seller : (costB t o m a b).toNat < 2 ^ 64 := by
    by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerB h
      omega
    · unfold costB
      have := sums.fees
      omega
  obtain ⟨m', a', ta, b', tb, whole, redA, redB, eA, eB, room⟩ := fill_works limits ok sums _ _ rfl rfl (by omega) buyer
    seller small
  have dA := redA.debt
  have dB := redB.debt
  have kA := redA.kept
  have kB := redB.kept
  have debtA : ta.debt.toNat ≤ p.free.toNat := by omega
  have debtB : tb.debt.toNat ≤ q.free.toNat := by omega
  have partA := partsA.parts.1
  have partB := partsB.parts.1
  obtain ⟨wa, wb⟩ := ok.sound.written
  obtain ⟨gainA, gainB, ca, cb, eA', eB', hca, hcb, cA, cB⟩ := fill_credit wa wb whole owed (by omega)
  have sameA : gainA = buyerGain m a := eA'
  have sameB : gainB = sellerGain m a b := by rw [eB', sameA]; rfl
  subst sameA sameB
  have added (x y : UInt64) : (Impl.Settle.plus x y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := by
    have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
    have := x.toNat_lt
    have s := sub_toNat (a := Impl.Settle.most) (b := x) (by omega)
    have l := least_toNat y (Impl.Settle.most - x)
    unfold Impl.Settle.plus
    rw [add_toNat (by omega)]
    omega
  have worthA : a.lock.toNat + ta.debt.toNat + (otherA.toNat + creditBefore t m a b (buyerGain m a)) ≤
      ta.freed.toNat + a'.lock.toNat + lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) +
        (Impl.Settle.plus otherA ca).toNat ∨ Impl.Settle.plus otherA ca = Impl.Settle.most := by
    have e := added otherA ca
    have c : creditBefore t m a b (buyerGain m a) + a.lock.toNat + ta.debt.toNat ≤ ta.freed.toNat + a'.lock.toNat +
        lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a) + ca.toNat := cA
    refine (Nat.lt_or_ge (otherA.toNat + ca.toNat) (2 ^ 64 - 1)).imp (fun h => by omega) fun h => ?_
    refine UInt64.toNat_inj.mp ?_
    rw [e]
    show _ = 2 ^ 64 - 1
    omega
  have worthB : b.lock.toNat + tb.debt.toNat + (otherB.toNat + creditBefore t m a b (sellerGain m a b)) ≤
      tb.freed.toNat + b'.lock.toNat + lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) +
        (Impl.Settle.plus otherB cb).toNat ∨ Impl.Settle.plus otherB cb = Impl.Settle.most := by
    have e := added otherB cb
    have c : creditBefore t m a b (sellerGain m a b) + b.lock.toNat + tb.debt.toNat ≤ tb.freed.toNat + b'.lock.toNat +
        lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b) + cb.toNat := cB
    refine (Nat.lt_or_ge (otherB.toNat + cb.toNat) (2 ^ 64 - 1)).imp (fun h => by omega) fun h => ?_
    refine UInt64.toNat_inj.mp ?_
    rw [e]
    show _ = 2 ^ 64 - 1
    omega
  have needs (taken : UInt64) (cost : Int) :
      (taken != 0 || (decide (Far t (pick o.price o.price t.mark)) && decide (0 < cost))) = true ↔
        taken ≠ 0 ∨ Far t (pick o.price o.price t.mark) ∧ 0 < cost := by
    simp
  obtain ⟨p1, p2, j1, j2, j3⟩ := purse_pays (credit := Impl.Settle.plus otherA ca) partsA redA worthA canA (by
    by_cases h : 0 < -priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerB h
      unfold costB at this
      omega
    · omega) (fun more => by
      obtain ⟨yes, others, mm, im⟩ := payA (more.elim (fun h => ((needs _ _).mp h).imp_right (·.2)) .inr)
      exact ⟨yes, others, mm, fun h => im ((needs _ _).mp h)⟩)
  obtain ⟨q1, q2, j4, j5, j6⟩ := purse_pays (credit := Impl.Settle.plus otherB cb) partsB redB worthB canB (by
    by_cases h : 0 < priceDiff t o.qty (pick o.price o.price t.mark)
    · have := payerA h
      unfold costA at this
      omega
    · omega) (fun more => by
      obtain ⟨yes, others, mm, im⟩ := payB (more.elim (fun h => ((needs _ _).mp h).imp_right (·.2)) .inr)
      exact ⟨yes, others, mm, fun h => im ((needs _ _).mp h)⟩)
  simp only [single, Scalar.eval_ok_bind]
  exact ⟨_, _, whole, p1, j1, q1, j4, p2, j2, q2, j5, ca, hca, cb, hcb, (), j3, (), j6, rfl⟩

/-! ## The band

A trader who only reduces and pays inside the band is asked for maintenance margins, not for initial ones. This is why
that is enough. -/

/-- The margin of a position of `size` contracts in a market that was not cut. -/
def newMargin (t : Terms) (size bps : UInt64) : Nat :=
  if size = 0 then 0
  else max t.minMargin.toNat (ceilDiv (ceilDiv (size.toNat * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat)

/-- **Closing inside the band never makes the portfolio shorter of initial margin**: what it costs is at most the
    initial margin that it frees, if the closed part is worth a maintenance margin of at least two millionths of a unit
    of money. For a smaller close the rounding can cost up to two millionths more than it frees.

    One exception is a premise: a position whose rest stays at the minimum margin `minMargin` frees less, at most once
    (opening it again needs full initial margin). Sides that a liquidation has cut are not covered. -/
theorem close_in_band {t : Terms} {size qty price : UInt64} (part : qty ≤ size)
    (order : t.mmBps ≤ t.imBps) (bps : t.imBps.toNat ≤ 10000) (inside : ¬ Far t price)
    (rest : size - qty = 0 ∨ t.minMargin.toNat ≤
      ceilDiv (ceilDiv ((size - qty).toNat * t.mark.toNat) 1000000 * t.imBps.toNat) 10000) :
    gap t qty price + newMargin t (size - qty) t.imBps ≤ newMargin t size t.imBps + 2 ∧
    (20000 ≤ qty.toNat * t.mark.toNat / 1000000 * t.mmBps.toNat →
      gap t qty price + newMargin t (size - qty) t.imBps ≤ newMargin t size t.imBps) := by
  have le := UInt64.le_iff_toNat_le.mp part
  have left := sub_toNat le
  have mi := UInt64.le_iff_toNat_le.mp order
  have im := sub_toNat mi
  have near : (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
      t.mark.toNat * (t.imBps.toNat - t.mmBps.toNat) / 10000 := by
    have h := Nat.not_lt.mp inside
    rwa [im] at h
  have scale : POS_SCALE.toNat = 1000000 := rfl
  have bscale : BPS_DEN.toNat = 10000 := rfl
  unfold gap newMargin
  rw [scale, bscale]
  by_cases some : size = 0
  · have zero : qty.toNat = 0 := by rw [some] at le; simpa using le
    have z : size - qty = 0 := UInt64.toNat_inj.mp (by rw [left, some, zero]; rfl)
    rw [z, some, zero]
    simp [Proofs.Settle.ceilDiv_eq]
  rw [ite_eq_right some]
  generalize hF : qty.toNat * t.mark.toNat / 1000000 = F
  -- the value of the rest is at least `F` below the value of everything
  have value : ceilDiv ((size - qty).toNat * t.mark.toNat) 1000000 + F ≤
      ceilDiv (size.toNat * t.mark.toNat) 1000000 := by
    have split : size.toNat * t.mark.toNat = (size - qty).toNat * t.mark.toNat + qty.toNat * t.mark.toNat := by
      rw [← Nat.add_mul, left, Nat.sub_add_cancel le]
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  -- what the price costs, is at most the initial margin of `F`
  have price_ : ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) 1000000 ≤
      F * t.imBps.toNat / 10000 + 2 ∧ (20000 ≤ F * t.mmBps.toNat →
      ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) 1000000 ≤
        F * t.imBps.toNat / 10000) := by
    have a : (price.toNat - t.mark.toNat + (t.mark.toNat - price.toNat)) * 10000 ≤
        t.mark.toNat * (t.imBps.toNat - t.mmBps.toNat) :=
      (Nat.le_div_iff_mul_le (by decide)).mp near
    have b := Nat.mul_le_mul_left qty.toNat a
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at b
    have c : qty.toNat * t.mark.toNat ≤ F * 1000000 + 999999 := by omega
    have d := Nat.mul_le_mul_right (t.imBps.toNat - t.mmBps.toNat) c
    have e : F * t.mmBps.toNat ≤ F * t.imBps.toNat := Nat.mul_le_mul_left F mi
    rw [Nat.add_mul, Nat.mul_right_comm F 1000000, Nat.mul_sub F] at d
    simp only [Proofs.Settle.ceilDiv_eq]
    exact ⟨by omega, fun _ => by omega⟩
  generalize ceilDiv (qty.toNat * ((price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat))) 1000000 = cost
    at price_ ⊢
  have after : ceilDiv (ceilDiv ((size - qty).toNat * t.mark.toNat) 1000000 * t.imBps.toNat) 10000 +
      F * t.imBps.toNat / 10000 ≤ ceilDiv (ceilDiv (size.toNat * t.mark.toNat) 1000000 * t.imBps.toNat) 10000 := by
    have h := Nat.mul_le_mul_right t.imBps.toNat value
    rw [Nat.add_mul] at h
    simp only [Proofs.Settle.ceilDiv_eq] at h ⊢
    omega
  split
  · rename_i gone
    rw [gone] at after
    simp only [UInt64.toNat_zero, Nat.zero_mul] at after
    exact ⟨by omega, fun dust => by have := price_.2 dust; omega⟩
  · rename_i stays
    rcases rest with gone | above
    · exact absurd gone stays
    · rw [Nat.max_eq_right above]
      exact ⟨by omega, fun dust => by have := price_.2 dust; omega⟩

end Percolator.Core.Proofs.TradeAffords
