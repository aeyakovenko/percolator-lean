import Percolator.Core.Proofs.PortfolioAmounts
import Percolator.Core.Proofs.TradeBatch
import Percolator.Core.Proofs.TradeCredit
import Percolator.Core.Proofs.TradePositions

/-!
# What an accepted fill did to the money, and what it proves of the order (on the calculation)

The positions and the open interest are in `TradePositions`. Each theorem starts from `fill` succeeding and speaks of its
results only. Whoever relates the program to the calculation supplies that the accounts after the call hold these
results, and gets the sentences.
-/
namespace Percolator.Core.Proofs.TradeEffects

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff Money)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeBook (bookBoth_ok payGains_iff pays)
open Percolator.Core.Proofs.TradeStep (feeOf priceDiff)
open Percolator.Core.Proofs.TradeFill (Filled Placed fill_ok)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeWorks (lossOf)
open Percolator.Core.Proofs.TradePurse
open Percolator.Core.Proofs.TradeBatch (Fits)
open Percolator.Core.Proofs.Portfolio (collect_flows payGains_exact)
open Percolator.Core.Proofs.TradeCredit (gainOf book_trader booked_owed)
open Percolator.Core.Proofs.CreditSafe

/-! ### The money (3) -/

/-- The position of a trader as `book` sees it: the value index of the side on which they stand. -/
def indexOf (m : Book) (a : Position) : UInt64 := pick a.long m.long.k m.short.k

/-- What one fill did to the money of one trader, who stood at `a` and stands at `a'`: what the price did is `gain` or
    `loss`, and everything is in the position, in the tally as freed money, or was a debt. -/
def Kept (a a' : Position) (n : Tally) (gain loss : Nat) : Prop :=
  n.freed.toNat + a'.lock.toNat + a'.unpaid.toNat + loss = a.lock.toNat + n.debt.toNat + gain

/-- **A fill makes and loses no money** (3): for each trader it books what the price did since the last settling, and
    the buyer first. -/
theorem fill_money {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ (p1 : Pool) (x : Trader) (debt : UInt64),
      (TradeBook.book (indexOf m a) m.pool (asTrader a)).eval = .ok (p1, x, debt) ∧
      Kept a a' ta (gainOf (indexOf m a) m.pool (asTrader a)) (lossOf (indexOf m a) m.pool (asTrader a)) ∧
      Kept b b' tb (gainOf (indexOf m b) p1 (asTrader b)) (lossOf (indexOf m b) p1 (asTrader b)) := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, _, -, -, -, -, -, -, h10, -, -, -, -, -, -, pa, pb, -⟩ := (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨wa, wb⟩ := sound.written
  obtain ⟨p1, p2, a1, b1, h1, h2, paid⟩ := bookBoth_credit wa wb h10
  have ka := book_trader wa h1
  have kb := book_trader wb h2
  have both : x.cash.toNat + x.unpaid.toNat = a1.cash.toNat + a1.unpaid.toNat ∧
      y.cash.toNat + y.unpaid.toNat = b1.cash.toNat + b1.unpaid.toNat := by
    rcases paid with ⟨u, v, c, d⟩ | ⟨rfl, rfl, -⟩
    · rw [u, v]
      exact ⟨by simpa using c, by simpa using d⟩
    · exact ⟨rfl, rfl⟩
  have fa := pa.freed
  have fb := pb.freed
  have ua := pa.unpaid
  have ub := pb.unpaid
  have ca : (asTrader a).cash = a.lock := rfl
  have cb : (asTrader b).cash = b.lock := rfl
  rw [ca] at ka
  rw [cb] at kb
  refine ⟨p1, a1, ta.debt, h1, ?_, ?_⟩ <;> unfold Kept
  · rw [ua]
    omega
  · rw [ub]
    omega

private theorem held_split {m : Book} {a b : Position} (sound : Sound m a b) {short long : UInt64}
    (hs : (contractsDown m.short.factor a.short a.factor).eval = .ok short)
    (hl : (contractsDown m.long.factor b.long b.factor).eval = .ok long) :
    (heldOf m.short a.short a.factor).toUInt64 = short ∧ (heldOf m.long b.long b.factor).toUInt64 = long := by
  rw [← heldOf_ok sound.within.2.1.written hs, ← heldOf_ok sound.within.2.2.1.written hl]
  exact ⟨UInt64.ofNat_toNat, UInt64.ofNat_toNat⟩

/-- **What a fill costs** (3): each side the price difference and its own fee; the fees go to the market. -/
theorem fill_cost {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ s : Split, s = split o.qty (heldOf m.short a.short a.factor).toUInt64
        (heldOf m.long b.long b.factor).toUInt64 ∧
      let price := pick o.price o.price t.mark
      (ta.pays.toNat : Int) - ta.gets.toNat = priceDiff t o.qty price + feeOf t (s.charged true) ∧
      (tb.pays.toNat : Int) - tb.gets.toNat = -priceDiff t o.qty price + feeOf t (s.charged false) ∧
      m'.fees.toNat = m.fees.toNat + feeOf t (s.charged true) + feeOf t (s.charged false) := by
  obtain ⟨heldShort, heldLong, _, _, z, _, _, _, _, _, _, hs, hl, -, -, -, -, -, -, -, paid, fees, -, -, -, -, gb, pb, -,
    gs, ps, -⟩ := (fill_ok h).parts
  have es := held_split sound hs hl
  refine ⟨_, by rw [es.1, es.2], ?_⟩
  intro price
  rw [gb, pb, gs, ps, fees]
  exact ⟨paid.buyer, paid.seller, paid.fees⟩

/-- After all fills, the free money is settled and fills up locks: nothing is lost on the way. -/
theorem purse_money {p p1 p2 : Purse} {l : List TradePurse.Fill} (w : Fits p l) (start : p.sum = ⟨0, 0, 0, 0, false⟩)
    (h1 : (addAll p l).eval = .ok p1) (h2 : p1.settled.eval = .ok p2) :
    let r := (topAll p2 (l.map (·.new))).1
    r.free.toNat + r.locked.toNat + total l (·.tally.pays) + total l (·.tally.debt) + total l (·.old.lock) =
      p.free.toNat + p.locked.toNat + total l (·.tally.freed) + total l (·.tally.gets) + total l (·.new.lock) := by
  intro r
  have s := (addAll_iff w.within).mp h1
  obtain ⟨-, -, -, e, money⟩ := settled_iff.mp h2
  have locked : p2.locked = p1.locked := by rw [e]
  have f := congrArg UInt64.toNat s.free
  have d := s.debt
  have fr := s.freed
  have g := s.gets
  have pa := s.pays
  have lo := s.locked
  rw [start] at d fr g pa
  simp only [UInt64.toNat_zero, Nat.zero_add] at d fr g pa
  have room := w.money
  have short : ∀ x ∈ l.map (·.new), x.lock ≤ x.mm := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact w.short y hy
  have l2 := congrArg UInt64.toNat locked
  have top := (topAll_ok (p := p2) short (by omega)).2.2.1
  change r.free.toNat + r.locked.toNat = _ at top
  omega

/-- **What a trade does to a trader's money** (3): cash and unpaid gains change by what the price did and by what the
    trade cost, over all markets together. Cash is free and locked money. -/
theorem trade_money {p p1 p2 : Purse} {l : List (TradePurse.Fill × Nat × Nat)} (w : Fits p (l.map (·.1)))
    (start : p.sum = ⟨0, 0, 0, 0, false⟩) (h1 : (addAll p (l.map (·.1))).eval = .ok p1)
    (h2 : p1.settled.eval = .ok p2) (kept : ∀ x ∈ l, Kept x.1.old x.1.new x.1.tally x.2.1 x.2.2) :
    let r := (topAll p2 (l.map (·.1.new))).1
    r.free.toNat + r.locked.toNat + total (l.map (·.1)) (·.new.unpaid) + total (l.map (·.1)) (·.tally.pays) +
        (l.map (·.2.2)).sum =
      p.free.toNat + p.locked.toNat + total (l.map (·.1)) (·.tally.gets) + (l.map (·.2.1)).sum := by
  intro r
  have e : r = (topAll p2 ((l.map (·.1)).map (·.new))).1 := by
    simp only [r, List.map_map, Function.comp_def]
  have m := purse_money w start h1 h2
  dsimp only at m
  rw [← e] at m
  have sum : total (l.map (·.1)) (·.tally.freed) + total (l.map (·.1)) (·.new.lock) +
        total (l.map (·.1)) (·.new.unpaid) + (l.map (·.2.2)).sum =
      total (l.map (·.1)) (·.old.lock) + total (l.map (·.1)) (·.tally.debt) + (l.map (·.2.1)).sum := by
    clear m w h1 e r
    induction l with
    | nil => rfl
    | cons x l ih =>
      have head : Kept x.1.old x.1.new x.1.tally x.2.1 x.2.2 := kept x List.mem_cons_self
      have rest := ih fun y hy => kept y (List.mem_cons_of_mem _ hy)
      unfold Kept at head
      simp only [List.map_cons, total_cons, List.sum_cons]
      omega
  omega

/-! ### Only what fits (1), and more needs all (4) -/

/-- **What an accepted fill proves of the order and the market** (1): something is traded, opening
    needs an active market and no side that is put out, the price is near the mark unless both only close, and who opens
    stays within the limits. -/
theorem fill_fits {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ short long : UInt64, short.toNat = heldOf m.short a.short a.factor ∧
      long.toNat = heldOf m.long b.long b.factor ∧
      let s := split o.qty short long
      let price := pick o.price o.price t.mark
      0 < o.qty ∧
      (s.closes = o.qty ∨ (price.toNat - t.mark.toNat) + (t.mark.toNat - price.toNat) ≤
        t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat) ∧
      (s.opens = 0 ∨ t.active = true) ∧
      (s.opens = 0 ∨ (m.long.factor ≠ 0 ∧ m.short.factor ≠ 0)) ∧
      (s.opens = 0 ∨ (m'.long.contracts ≤ t.maxContracts ∧ m'.short.contracts ≤ t.maxContracts ∧
        m'.long.contracts ≤ MAX_OI ∧ m'.short.contracts ≤ MAX_OI ∧
        Settle.ceilDiv (max m'.long.contracts.toNat m'.short.contracts.toNat * t.mark.toNat) POS_SCALE.toNat ≤
          MAX_MKT_NOTIONAL.toNat)) := by
  obtain ⟨heldShort, heldLong, _, _, _, _, _, _, _, long, short, hs, hl, qty, near, active, -, -, -, -, -, -, -, limits,
    -, -, -, -, -, -, -, -, live, -, -, -, mL, mS⟩ := (fill_ok h).parts
  refine ⟨heldShort, heldLong, heldOf_ok sound.within.2.1.written hs, heldOf_ok sound.within.2.2.1.written hl, qty,
    near.imp_right Nat.not_lt.mp, active, live, limits.imp_right fun l => ?_⟩
  have less (side : Side) (x y : UInt64) : (TradeFill.closed side x y).contracts.toNat ≤ side.contracts.toNat := by
    change (if x = 0 ∧ y = 0 then 0 else side.contracts : UInt64).toNat ≤ _
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have eL : m'.long.contracts.toNat ≤ long.contracts.toNat := mL ▸ less _ _ _
  have eS : m'.short.contracts.toNat ≤ short.contracts.toNat := mS ▸ less _ _ _
  obtain ⟨l1, l2, l3, l4, l5⟩ := l
  rw [UInt64.le_iff_toNat_le] at l1 l2 l3 l4
  refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega),
    UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega), Nat.le_trans ?_ l5⟩
  have mono {x y d : Nat} (h : x ≤ y) : Settle.ceilDiv x d ≤ Settle.ceilDiv y d := by
    unfold Settle.ceilDiv
    split
    · exact Nat.zero_le _
    · rw [ite_eq_right (by omega)]
      exact Nat.div_le_div_right (by omega)
  have := Nat.mul_le_mul_right t.mark.toNat (show max m'.long.contracts.toNat m'.short.contracts.toNat ≤
    max long.contracts.toNat short.contracts.toNat by omega)
  exact mono this

/-! ### Settled, gains both or none, and each market pays only its own winners (5, 6, 9) -/

/-- One booking: what is owed beyond the cash is the debt, and the market's money grows by what the trader's cash
    shrinks, and by the debt, which the trader pays from free money. -/
theorem book_pool {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (written : Written x.qty x.factor) (h : (TradeBook.book k p x).eval = .ok (p', x', debt)) :
    debt.toNat = lossOf k p x - x.cash.toNat ∧
    x'.cash.toNat + p'.cash.toNat + p'.crossMarginBuffer.toNat =
        x.cash.toNat + p.cash.toNat + p.crossMarginBuffer.toNat + debt.toNat
    := by
  have kept := (book_trader written h).2
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, f1, f2, h3, h4, rfl, rfl⟩ := settle_split written h1
  have a1 := add_toNat (a := x.unpaid) (b := got) f2
  have m1 := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := lost) (b := least lost (x.unpaid + got)) (by omega)
  have m2 := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  have s2 := sub_toNat (a := lost - least lost (x.unpaid + got))
    (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  have s3 := sub_toNat (a := x.cash) (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  obtain ⟨c1, -⟩ := collect_flows h4
  obtain ⟨c2, -⟩ := collect_flows h2
  have q1 := c1.cash
  have q2 := c1.crossMarginBuffer
  have q3 := c2.cash
  have q4 := c2.crossMarginBuffer
  dsimp only at q1 q2 q3 q4 kept ⊢
  refine ⟨by omega, by omega⟩

private theorem pay_pool {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} (h : (payGains inPart t p x).eval = .ok (p', x')) :
    x'.cash.toNat + p'.cash.toNat + p'.crossMarginBuffer.toNat =
        x.cash.toNat + p.cash.toNat + p.crossMarginBuffer.toNat ∧
    p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  have m := (Proofs.Settle.payGains_ok h).1
  have money := m.money
  exact ⟨by omega, m.owed⟩

/-- One booking and both payments, for both traders. -/
private theorem book_both {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (wa : Written a.qty a.factor) (wb : Written b.qty b.factor)
    (h : (Impl.TradeBook.bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) :
    a'.cash.toNat + b'.cash.toNat + p'.cash.toNat + p'.crossMarginBuffer.toNat =
      a.cash.toNat + b.cash.toNat + p.cash.toNat + p.crossMarginBuffer.toNat + debtA.toNat + debtB.toNat ∧
    p'.owed.toNat + a.unpaid.toNat + b.unpaid.toNat = p.owed.toNat + a'.unpaid.toNat + b'.unpaid.toNat := by
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := bookBoth_ok h
  have m1 := (book_pool wa h1).2
  have m2 := (book_pool wb h2).2
  have m3 := pay_pool h3
  have m4 := pay_pool h4
  have o1 := book_owed wa h1
  have o2 := book_owed wb h2
  exact ⟨by omega, by omega⟩

/-- Cross-margin buffer stays with the market, only lent: cross-margin buffer and lent cross-margin buffer keep their
    sum, the pool and lent cross-margin buffer are never both nonzero, and no more is lent than `bps` of the sum (as far
    as a field holds it), unless it was lent before. -/
structure Lent (bps new : Nat) (p p' : Pool) : Prop where
  total : p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat
  one : p.cash = 0 ∨ p.lent = 0 → p'.cash = 0 ∨ p'.lent = 0
  most : p'.lent.toNat ≤ max p.lent.toNat ((min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) - new) * bps / 10000)

theorem Lent.refl (bps new : Nat) (p : Pool) : Lent bps new p p := ⟨rfl, id, Nat.le_max_left _ _⟩

theorem Lent.trans {bps new : Nat} {p q r : Pool} (a : Lent bps new p q) (b : Lent bps new q r) : Lent bps new p r := by
  refine ⟨b.total.trans a.total, fun h => b.one (a.one h), Nat.le_trans b.most ?_⟩
  rw [a.total]
  exact Nat.max_le.mpr ⟨a.most, Nat.le_max_right _ _⟩

private theorem zero_iff (u : UInt64) : u = 0 ↔ u.toNat = 0 :=
  ⟨fun h => h ▸ rfl, fun h => UInt64.toNat_inj.mp h⟩

private theorem collect_lent {bps new : Nat} {p p' : Pool} {money : UInt64} (h : (collect p money).eval = .ok p') :
    Lent bps new p p' := by
  have f := (collect_flows h).1
  have c := f.cash
  have i := f.crossMarginBuffer
  have l := f.lent
  refine ⟨by omega, fun one => ?_, Nat.le_trans (by omega) (Nat.le_max_left _ _)⟩
  simp only [zero_iff] at one ⊢
  omega

private theorem pay_lent {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} (h : (payGains inPart t p x).eval = .ok (p', x')) :
    Lent t.lendBps.toNat t.newMoney.toNat p p' := by
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, -, l7⟩ :=
    (Percolator.Core.Proofs.TradeBook.payGains_iff ..).mp h
  simp only [Prod.mk.injEq] at l7
  obtain ⟨rfl, -⟩ := l7
  have cap := ((bpsFloor_eval_ok_iff ..).mp l1).2.2
  have back := Percolator.Core.Proofs.TradeBook.backing_toNat p
  have m := least_toNat paid p.cash
  have lend := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
  have cash := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
  have ins := sub_toNat (a := p.crossMarginBuffer) (b := paid - least paid p.cash) (by omega)
  have f := funds.toNat_lt
  have c0 := p.cash.toNat_lt
  have only : paid.toNat ≤ funds.toNat := by
    have pays := Proofs.Settle.payable_toNat inPart t.active p funds x.unpaid
    rw [← l3] at pays
    split at pays
    · rename_i can
      omega
    split at pays <;> omega
  have scaled : limit.toNat ≤ (min (p.crossMarginBuffer.toNat + p.lent.toNat) (2 ^ 64 - 1) - t.newMoney.toNat) * t.lendBps.toNat / 10000 :=
      by
    rw [cap]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by rw [excess_toNat]; omega))
  have grown := add_toNat (a := p.lent) (b := paid - least paid p.cash) (by
    have := limit.toNat_lt
    have := p.lent.toNat_lt
    omega)
  refine ⟨?_, fun one => ?_, ?_⟩
  · change (p.crossMarginBuffer - (paid - least paid p.cash)).toNat + (p.lent + (paid - least paid p.cash)).toNat = _
    omega
  · change p.cash - least paid p.cash = 0 ∨ p.lent + (paid - least paid p.cash) = 0
    simp only [zero_iff] at one ⊢
    omega
  · change (p.lent + (paid - least paid p.cash)).toNat ≤ _
    omega

private theorem book_lent {bps new : Nat} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (written : Written x.qty x.factor) (h : (Impl.TradeBook.book k p x).eval = .ok (p', x', debt)) :
    Lent bps new p p' := by
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, -, -, -, h4, -, -⟩ := settle_split written h1
  have first : Lent bps new p p1 := by
    have c := collect_lent (bps := bps) (new := new) h4
    exact ⟨c.total, c.one, c.most⟩
  exact first.trans (collect_lent h2)

/-- A fill only lends cross-margin buffer, within the market's limit. -/
theorem fill_lent {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    Lent t.lendBps.toNat t.newMoney.toNat m.pool m'.pool := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, _, -, -, -, -, -, -, h10, -⟩ := (fill_ok h).parts
  obtain ⟨wa, wb⟩ := sound.written
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := Percolator.Core.Proofs.TradeBook.bookBoth_ok h10
  exact (book_lent wa h1).trans ((book_lent wb h2).trans ((pay_lent h3).trans (pay_lent h4)))

/-- What the market owes changes by what the two traders' unpaid gains in it change. -/
theorem fill_owed {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    m'.pool.owed.toNat + a.unpaid.toNat + b.unpaid.toNat =
      m.pool.owed.toNat + a'.unpaid.toNat + b'.unpaid.toNat := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, _, -, -, -, -, -, -, h10, -, -, -, -, -, -, pa, pb, -⟩ := (fill_ok h).parts
  obtain ⟨wa, wb⟩ := sound.written
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  have owed := (book_both wa wb h10).2
  have ua := pa.unpaid
  have ub := pb.unpaid
  have ca : (asTrader a).unpaid = a.unpaid := rfl
  have cb : (asTrader b).unpaid = b.unpaid := rfl
  rw [ca, cb] at owed
  rw [ua, ub]
  omega

/-- **Gains: both or none** (6). After the booking the market has paid both traders' gains in it in full, or neither;
    what it owes is what its traders have not been paid. -/
theorem fill_gains {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ (p1 : Pool) (x : Trader) (debt : UInt64),
      (TradeBook.book (indexOf m a) m.pool (asTrader a)).eval = .ok (p1, x, debt) ∧
      ((a'.unpaid = 0 ∧ b'.unpaid = 0) ∨
        (a'.unpaid.toNat = gainOf (indexOf m a) m.pool (asTrader a) ∧
          b'.unpaid.toNat = gainOf (indexOf m b) p1 (asTrader b))) ∧
      m'.pool.owed.toNat + a.unpaid.toNat + b.unpaid.toNat =
        m.pool.owed.toNat + a'.unpaid.toNat + b'.unpaid.toNat := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, _, -, -, -, -, -, -, h10, -, -, -, -, -, -, pa, pb, -⟩ := (fill_ok h).parts
  obtain ⟨wa, wb⟩ := sound.written
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  have owed := (book_both wa wb h10).2
  obtain ⟨p1, p2, a1, b1, h1, h2, paid⟩ := bookBoth_credit wa wb h10
  refine ⟨p1, a1, ta.debt, h1, ?_, ?_⟩
  · rw [pa.unpaid, pb.unpaid]
    rcases paid with ⟨u, v, -⟩ | ⟨rfl, rfl, -⟩
    · exact .inl ⟨u, v⟩
    · exact .inr ⟨(book_trader wa h1).1, (book_trader wb h2).1⟩
  · rw [pa.unpaid, pb.unpaid]
    exact owed

/-- **No trade with a hidden loss** (5): the debt that the purse has to pay from free money is the loss that the
    position's own lock does not cover, and the position comes out settled: at the side's value index, with margins at
    the mark, and locked no more than the maintenance margin. -/
theorem fill_settled {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ (p1 : Pool) (x : Trader) (debt : UInt64),
      (TradeBook.book (indexOf m a) m.pool (asTrader a)).eval = .ok (p1, x, debt) ∧
      ta.debt.toNat = lossOf (indexOf m a) m.pool (asTrader a) - a.lock.toNat ∧
      tb.debt.toNat = lossOf (indexOf m b) p1 (asTrader b) - b.lock.toNat ∧
      a'.entryK = (Percolator.Core.Proofs.TradeFill.sideOf m' a'.long a'.short).k ∧
      b'.entryK = (Percolator.Core.Proofs.TradeFill.sideOf m' b'.long b'.short).k ∧
      a'.lock.toNat ≤ a'.mm.toNat ∧ b'.lock.toNat ≤ b'.mm.toNat := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, _, -, -, -, -, -, -, h10, -, -, -, -, -, -, pa, pb, -⟩ := (fill_ok h).parts
  obtain ⟨wa, wb⟩ := sound.written
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  obtain ⟨p1, p2, a1, b1, h1, h2, -⟩ := bookBoth_credit wa wb h10
  refine ⟨p1, a1, ta.debt, h1, (book_pool wa h1).1, (book_pool wb h2).1, ?_, ?_, ?_, ?_⟩
  · rw [pa.size.1, pa.size.2]
    exact pa.entryK
  · rw [pb.size.1, pb.size.2]
    exact pb.entryK
  · have := pa.lock
    omega
  · have := pb.lock
    omega

/-- A fill locks no more than the maintenance margin of the position that it leaves (9). -/
theorem fill_locks {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) :
    a'.lock.toNat ≤ a'.mm.toNat ∧ b'.lock.toNat ≤ b'.mm.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, pa, pb, -⟩ := (fill_ok h).parts
  have := pa.lock
  have := pb.lock
  omega

/-- The money in a fill: the market's two pots and its fees, and what the two traders have locked, freed, gained and
    owed. -/
def Conserved (m m' : Book) (a b a' b' : Position) (ta tb : Tally) : Prop :=
  m'.pool.cash.toNat + m'.pool.crossMarginBuffer.toNat + m'.fees.toNat +
      a'.lock.toNat + ta.freed.toNat + ta.gets.toNat + b'.lock.toNat + tb.freed.toNat + tb.gets.toNat =
    m.pool.cash.toNat + m.pool.crossMarginBuffer.toNat + m.fees.toNat +
      a.lock.toNat + ta.debt.toNat + ta.pays.toNat + b.lock.toNat + tb.debt.toNat + tb.pays.toNat

/-- **The money is there** (9): a fill moves money between the two traders and the market and makes none. -/
theorem fill_conserves {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)))
    (wa : Written (a.long + a.short) a.factor) (wb : Written (b.long + b.short) b.factor) :
    Conserved m m' a b a' b' ta tb := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, _, -, -, -, -, -, -, h10, -, -, paid, fees, -, -, pa, pb, gb, ps, -, gs, ss,
    -⟩ := (fill_ok h).parts
  change (Impl.TradeBook.bookBoth t.toTerms (indexOf m a) (indexOf m b) m.pool (asTrader a) (asTrader b)).eval =
    .ok (m'.pool, x, y, ta.debt, tb.debt) at h10
  have money := (book_both wa wb h10).1
  have ca : (asTrader a).cash = a.lock := rfl
  have cb : (asTrader b).cash = b.lock := rfl
  rw [ca, cb] at money
  have fa := pa.freed
  have fb := pb.freed
  have made := Percolator.Core.Proofs.TradeMoney.nothing_made paid
  unfold Conserved
  rw [fees, gb, ps, gs, ss]
  omega

/-- Over a whole trade, with any number of markets: what the two traders' free and locked money and the markets' pots
    and fees hold together stays the same. -/
theorem trade_conserves {l : List (Book × Book × (Position × Position × Tally) × (Position × Position × Tally))}
    {p q ra rb : Nat}
    (mine : ra + (l.map fun f => f.2.2.1.2.2.pays.toNat + f.2.2.1.2.2.debt.toNat + f.2.2.1.1.lock.toNat).sum =
      p + (l.map fun f => f.2.2.1.2.2.freed.toNat + f.2.2.1.2.2.gets.toNat + f.2.2.1.2.1.lock.toNat).sum)
    (other : rb + (l.map fun f => f.2.2.2.2.2.pays.toNat + f.2.2.2.2.2.debt.toNat + f.2.2.2.1.lock.toNat).sum =
      q + (l.map fun f => f.2.2.2.2.2.freed.toNat + f.2.2.2.2.2.gets.toNat + f.2.2.2.2.1.lock.toNat).sum)
    (each : ∀ f ∈ l, Conserved f.1 f.2.1 f.2.2.1.1 f.2.2.2.1 f.2.2.1.2.1 f.2.2.2.2.1 f.2.2.1.2.2 f.2.2.2.2.2) :
    ra + rb + (l.map fun f => f.2.1.pool.cash.toNat + f.2.1.pool.crossMarginBuffer.toNat + f.2.1.fees.toNat).sum =
      p + q + (l.map fun f => f.1.pool.cash.toNat + f.1.pool.crossMarginBuffer.toNat + f.1.fees.toNat).sum := by
  induction l generalizing p q ra rb with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at mine other ⊢
    omega
  | cons f l ih =>
    have head := each f List.mem_cons_self
    unfold Conserved at head
    simp only [List.map_cons, List.sum_cons] at mine other ⊢
    have := ih (p := p + (f.2.2.1.2.2.freed.toNat + f.2.2.1.2.2.gets.toNat + f.2.2.1.2.1.lock.toNat))
      (q := q + (f.2.2.2.2.2.freed.toNat + f.2.2.2.2.2.gets.toNat + f.2.2.2.2.1.lock.toNat))
      (ra := ra + (f.2.2.1.2.2.pays.toNat + f.2.2.1.2.2.debt.toNat + f.2.2.1.1.lock.toNat))
      (rb := rb + (f.2.2.2.2.2.pays.toNat + f.2.2.2.2.2.debt.toNat + f.2.2.2.1.lock.toNat))
      (by omega) (by omega) fun g hg => each g (List.mem_cons_of_mem _ hg)
    omega
/-- What a fill does to the premium's three words. -/
theorem fill_premium {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally} (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ s : Split, s = split o.qty (heldOf m.short a.short a.factor).toUInt64
        (heldOf m.long b.long b.factor).toUInt64 ∧
      (¬Proofs.TradeFill.Moves t s →
        m'.premium = m.premium ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed ∧
          m'.premiumStood = m.premiumStood) ∧
      (Proofs.TradeFill.Moves t s → m'.premiumSlot = slot ∧ m'.fundingOwed = Proofs.TradeFill.owedNow t slot m ∧
        m'.premiumStood = Proofs.TradeFill.stoodNow t slot m ∧
        (t.premTop.toNat ≤ 1000000000000 → (pick o.price o.price t.mark).toNat ≤ 10 ^ 12 → t.mark.toNat ≤ 10 ^ 12 →
          s.over.toNat + s.opens.toNat ≤ 10 ^ 13 →
          (PREM_ZERO.toNat ≤ (Proofs.TradeFill.faded t slot m).toNat + PREM_FULL.toNat ∧
            (Proofs.TradeFill.faded t slot m).toNat ≤ PREM_ZERO.toNat + PREM_FULL.toNat) →
          s.over.toNat + s.opens.toNat ≠ 0 →
          Percolator.Core.Proofs.TradeStep.Pulled t (s.over + s.opens)
            (Impl.Settle.greatest m'.long.contracts m'.short.contracts) (pick o.price o.price t.mark)
            (Proofs.TradeFill.faded t slot m) m'.premium)) := by
  obtain ⟨heldShort, heldLong, _, _, z, _, _, _, _, long, short, hs, hl, -, -, -, -, -, -, -, paid, -, prem, -,
    -, -, -, -, -, -, -, -, -, -, -, -, mL, mS⟩ := (fill_ok h).parts
  have es := held_split sound hs hl
  refine ⟨_, by rw [es.1, es.2], fun still => ?_, fun moves => ?_⟩
  · have a := prem.premium
    have b := prem.since
    have c := prem.owed
    have d := prem.stood
    rw [ite_eq_right still] at a b c d
    exact ⟨a, b, c, d⟩
  · have a := prem.premium
    have b := prem.since
    have c := prem.owed
    have d := prem.stood
    rw [ite_eq_left moves] at a b c d
    refine ⟨b, c, d, fun a1 a2 a3 a4 a5 a6 => ?_⟩
    have kept : m'.long.contracts = long.contracts ∧ m'.short.contracts = short.contracts := by
      have some := holders_left h sound hs hl (by
        have e : ∀ buyer, buyer = (split o.qty heldShort heldLong).buyerTakes →
            ((split o.qty heldShort heldLong).charged buyer).toNat ≠ 0 := fun buyer is => by
          obtain ⟨-, -, sum⟩ := Proofs.TradeMoney.split_ok o.qty heldShort heldLong
          have q := o.qty.toNat_lt
          unfold Split.charged
          rw [ite_eq_left is, add_toNat (by omega)]
          omega
        rcases is : (split o.qty heldShort heldLong).buyerTakes with _ | _
        · exact .inr (e false is.symm)
        · exact .inl (e true is.symm))
      rw [mL, mS]
      exact ⟨ite_eq_right some, ite_eq_right fun c => some c.symm⟩
    rw [a, kept.1, kept.2]
    exact paid.moves a1 a2 a3 a4 a5 a6

/-- Who needs initial margin: who pays a fee, and who pays for a price outside the band. -/
theorem fill_needs {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    ∃ s : Split, s = split o.qty (heldOf m.short a.short a.factor).toUInt64
        (heldOf m.long b.long b.factor).toUInt64 ∧
      let price := pick o.price o.price t.mark
      ta.needsInitial = (s.charged true != 0 ||
        (decide (Percolator.Core.Proofs.TradeFill.Far t price) && decide (ta.gets < ta.pays))) ∧
      tb.needsInitial = (s.charged false != 0 ||
        (decide (Percolator.Core.Proofs.TradeFill.Far t price) && decide (tb.gets < tb.pays))) := by
  obtain ⟨heldShort, heldLong, _, _, z, _, _, _, _, _, _, hs, hl, -, -, -, -, -, -, -, -, -, -, -, -, -, ga, pa, na,
    gb, pb, nb, -⟩ := (fill_ok h).parts
  have es := held_split sound hs hl
  refine ⟨_, by rw [es.1, es.2], ?_⟩
  intro price
  rw [ga, pa, na, gb, pb, nb]
  exact ⟨rfl, rfl⟩

/-- Each position comes out with its side's value index and factor, and with margins at the mark. -/
theorem fill_placed {t : Impl.TradeStep.Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position}
    {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) : ∀ y ∈ [a', b'],
    let side := Percolator.Core.Proofs.TradeFill.sideOf m' y.long y.short
    y.entryK = side.k ∧ y.factor = side.factor ∧ Written (y.long + y.short) y.factor ∧
    y.mm.toNat = marginNat t.toTerms side (y.long + y.short) y.factor t.mmBps ∧
    y.im.toNat = marginNat t.toTerms side (y.long + y.short) y.factor t.imBps := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, pa, pb, -⟩ := (fill_ok h).parts
  obtain ⟨wa, wb⟩ := written_after h sound
  have each {y : Position} {lock money unpaid long short freed : UInt64}
      (p : Placed t m' lock money unpaid long short y freed) (w : Written (y.long + y.short) y.factor) :
      let side := Percolator.Core.Proofs.TradeFill.sideOf m' y.long y.short
      y.entryK = side.k ∧ y.factor = side.factor ∧ Written (y.long + y.short) y.factor ∧
      y.mm.toNat = marginNat t.toTerms side (y.long + y.short) y.factor t.mmBps ∧
      y.im.toNat = marginNat t.toTerms side (y.long + y.short) y.factor t.imBps := by
    obtain ⟨rfl, rfl⟩ := p.size
    have f := p.factor
    intro side
    have w' : Written (y.long + y.short) side.factor := f ▸ w
    refine ⟨p.entryK, f, w, ?_, ?_⟩
    · rw [f]
      exact p.mm w'
    · rw [f]
      exact p.im w'
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact each pa wa
  · rw [List.mem_singleton.mp hy]
    exact each pb wb

end Percolator.Core.Proofs.TradeEffects
