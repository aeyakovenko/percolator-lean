import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.FundingArith
import Percolator.Core.Proofs.TradeSentences

/-!
# After a fill, the market keeps its limits (for sentence 11 of the trade and for `Sane`)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool Settle.Trader TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)

/-! ### The market's money -/

/-- What a booking leaves of the lent cross-margin buffer: nothing is made or lost between cross-margin buffer and loan,
    a loan exists only while the pool is empty, and the loan does not grow. -/
structure Kept11 (p p' : Impl.Settle.Pool) : Prop where
  total : p'.crossMarginBuffer.toNat + p'.lent.toNat = p.crossMarginBuffer.toNat + p.lent.toNat
  empty : (p.cash = 0 ∨ p.lent = 0) → (p'.cash = 0 ∨ p'.lent = 0)

theorem Kept11.trans {p q r : Impl.Settle.Pool} (a : Kept11 p q) (b : Kept11 q r) : Kept11 p r :=
  ⟨b.total.trans a.total, fun h => b.empty (a.empty h)⟩

private theorem zero_of {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h

theorem collect_kept {p p' : Impl.Settle.Pool} {money : UInt64} (h : (Impl.Settle.collect p money).eval = .ok p') :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.Settle.collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨crossMarginBuffer, h1, cash, h2, rfl⟩ := h
  have e1 := (checkedAdd_exact h1).2.2
  have e2 := (checkedAdd_exact h2).2.2
  have least_ := Proofs.Settle.least_toNat money p.lent
  have s1 := Proofs.Settle.sub_toNat (a := p.lent) (b := Impl.Settle.least money p.lent) (by omega)
  have s2 := Proofs.Settle.sub_toNat (a := money) (b := Impl.Settle.least money p.lent) (by omega)
  refine ⟨⟨by dsimp only; omega, fun empty => ?_⟩, by dsimp only; omega⟩
  dsimp only
  by_cases all : money.toNat ≤ p.lent.toNat
  · rcases empty with z | z
    · refine .inl (zero_of ?_)
      have : p.cash.toNat = 0 := by rw [z]; rfl
      omega
    · refine .inr (zero_of ?_)
      have : p.lent.toNat = 0 := by rw [z]; rfl
      omega
  · exact .inr (zero_of (by omega))

theorem book_kept {k : UInt64} {p p' : Impl.Settle.Pool} {x x' : Impl.Settle.Trader} {debt : UInt64}
    (h : (Impl.TradeBook.book k p x).eval = .ok (p', x', debt)) :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  simp only [Impl.Settle.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h1
  obtain ⟨_, -, _, -, _, -, _, -, owed, -, q, h3, h1⟩ := h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, -, -⟩ := h1
  have a := collect_kept h3
  have b := collect_kept h2
  have a' : Kept11 p q := ⟨a.1.total, a.1.empty⟩
  exact ⟨a'.trans b.1, Nat.le_trans b.2 a.2⟩

/-- Paying gains: cross-margin buffer may be lent, up to the market's share of all cross-margin buffer. -/
theorem payGains_kept {t : Impl.Settle.Terms} {p : Impl.Settle.Pool} {x : Impl.Settle.Trader}
    {r : Impl.Settle.Pool × Impl.Settle.Trader} (h : (Impl.Settle.payGains false t p x).eval = .ok r) :
    Kept11 p r.1 ∧ r.1.lent.toNat ≤
      max p.lent.toNat ((p.crossMarginBuffer.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, -, l7⟩ := (Proofs.TradeBook.payGains_iff ..).mp h
  subst l7
  rw [Proofs.Settle.payable_full] at l3
  have share := (bpsFloor_exact l1).2.1
  have back := Proofs.TradeBook.backing_toNat p
  have most : limit.toNat ≤ (p.crossMarginBuffer.toNat + p.lent.toNat) * t.lendBps.toNat / 10000 := by
    rw [share]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by rw [Proofs.Settle.excess_toNat]; omega))
  have covered : paid.toNat ≤ funds.toNat := by
    by_cases can : (t.active && decide (p.owed ≤ funds)) = true
    · have c := can
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at c
      omega
    · rw [ite_eq_right can] at l3
      rw [l3]
      exact Nat.zero_le _
  have least_ := Proofs.Settle.least_toNat paid p.cash
  have s1 := Proofs.Settle.sub_toNat (a := paid) (b := Impl.Settle.least paid p.cash) (by omega)
  have s2 := Proofs.Settle.sub_toNat (a := p.cash) (b := Impl.Settle.least paid p.cash) (by omega)
  have s3 := Proofs.Settle.sub_toNat (a := p.crossMarginBuffer) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  have bound := p.crossMarginBuffer.toNat_lt
  have bound2 := p.lent.toNat_lt
  have lim := limit.toNat_lt
  have s4 := Proofs.Settle.add_toNat (a := p.lent) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  unfold Proofs.TradeBook.pays
  refine ⟨⟨by dsimp only; omega, fun empty => ?_⟩, by dsimp only; omega⟩
  dsimp only
  by_cases all : paid.toNat ≤ p.cash.toNat
  · rcases empty with z | z
    · refine .inl (zero_of ?_)
      have : p.cash.toNat = 0 := by rw [z]; rfl
      omega
    · refine .inr (zero_of ?_)
      have : p.lent.toNat = 0 := by rw [z]; rfl
      omega
  · exact .inl (zero_of (by omega))

theorem bookBoth_kept {t : Impl.Settle.Terms} {kA kB : UInt64} {p p' : Impl.Settle.Pool}
    {a b a' b' : Impl.Settle.Trader} {dA dB : UInt64}
    (h : (Impl.TradeBook.bookBoth t kA kB p a b).eval = .ok (p', a', b', dA, dB)) :
    Kept11 p p' ∧ p'.lent.toNat ≤
      max p.lent.toNat ((p.crossMarginBuffer.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  simp only [Impl.TradeBook.bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, d1⟩, h1, ⟨p2, b1, d2⟩, h2, ⟨p3, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have x := book_kept h1
  have y := book_kept h2
  simp only [Impl.TradeBook.payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
  obtain ⟨gains, -, ⟨q, z⟩, h4, _, -, _, -, h3⟩ := h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, -⟩ := h3
  have c := payGains_kept h4
  have before := x.1.trans y.1
  refine ⟨before.trans c.1, ?_⟩
  have total := before.total
  have le := c.2
  dsimp only at le
  rw [total] at le
  have l1 := x.2
  have l2 := y.2
  have l0 : p2.lent.toNat ≤ p.lent.toNat := Nat.le_trans l2 l1
  exact Nat.le_trans le (Nat.max_le.mpr ⟨Nat.le_trans l0 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

/-! ### The market after one fill -/

/-- A fill keeps the limits of its market. -/
theorem limits_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {m' : Book} {a' b' : Position} {ta tb : Tally}
    (run : (fill (termsOf (f.m d.before)) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ d.before.slot
      (bookOf (f.m d.before)) (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval =
          .ok (m', (a', ta), (b', tb))) :
    (Limits (marketWith (f.m d.before) m') ∧ m'.premiumSlot.toNat ≤ d.before.slot.toNat) ∧
    (marketWith (f.m d.before) m').crossMarginBuffer.toNat + (marketWith (f.m d.before) m').crossMarginLent.toNat =
      (f.m d.before).crossMarginBuffer.toNat + (f.m d.before).crossMarginLent.toNat ∧
    (marketWith (f.m d.before) m').crossMarginLent.toNat ≤ max (f.m d.before).crossMarginLent.toNat
      (((f.m d.before).crossMarginBuffer.toNat + (f.m d.before).crossMarginLent.toNat) * (f.m
          d.before).maxFrontBps.toNat /
        BPS_DEN.toNat) := by
  have so := sound done sane mem
  have header := done.header f mem
  have isM := (done.markets f mem).1
  have limits := sane.limits f.market isM
  have market : marketAt d.before f.market = f.m d.before := rfl
  have past := sane.premiumPast f.market isM
  rw [market] at limits past
  obtain ⟨balanced, oiL, oiS, fL, fS, remL, remS, -, -, -, notional, mmim, imb, fee, front, minm, move_, price_,
    premiumTop, owedTop, stoodTop, -, -, factorsKept, auth, numbered, lend1, lend2, ratio⟩ := limits
  have filled := Proofs.TradeFill.fill_ok run
  obtain ⟨heldShort, heldLong, _, _, _, _, _, _, _, _, _, hs, hl, -, -, -, -, book, -, -, paid, -, prem, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := filled.parts
  obtain ⟨closes, opens, -, isCloses, isOpens, interest, -⟩ := Proofs.TradeEffects.moves run so
  obtain ⟨fits_short, fits_long, fs, fl, -, -, -, -, limits'⟩ := Proofs.TradeEffects.fill_fits run so
  have esh : fits_short = heldShort := UInt64.toNat_inj.mp (by
    rw [fs, Proofs.TradeEffects.heldOf_ok so.within.2.1.written hs])
  have elo : fits_long = heldLong := UInt64.toNat_inj.mp (by
    rw [fl, Proofs.TradeEffects.heldOf_ok so.within.2.2.1.written hl])
  subst esh elo
  dsimp only at limits'
  have eS := Proofs.TradeEffects.heldOf_ok so.within.2.1.written hs
  have eL := Proofs.TradeEffects.heldOf_ok so.within.2.2.1.written hl
  rw [← eS, ← eL] at isCloses isOpens
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  obtain ⟨sc, so_, whole⟩ := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) fits_short fits_long
  dsimp only at sc so_ whole isCloses isOpens limits' paid
  have opensIs : (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).opens.toNat = opens := by
    rw [qty] at sc so_ whole isCloses isOpens
    omega
  obtain ⟨_, _, _, _, ⟨long, short, _, _, _, _, movedL, movedS, -, -, mL, mS, -⟩, -, -⟩ :=
    Proofs.TradeEffects.sides_moved run so
  have factorL : m'.long.factor = Percolator.FACTOR_ONE ∨ m'.long.factor = (bookOf (f.m d.before)).long.factor := by
    rw [mL]
    change (if m'.holdersLong = 0 then Percolator.FACTOR_ONE else long.factor) = _ ∨
      (if m'.holdersLong = 0 then Percolator.FACTOR_ONE else long.factor) = _
    split
    · exact .inl rfl
    · exact .inr movedL.factor
  have factorS : m'.short.factor = Percolator.FACTOR_ONE ∨ m'.short.factor = (bookOf (f.m d.before)).short.factor := by
    rw [mS]
    change (if m'.holdersShort = 0 then Percolator.FACTOR_ONE else short.factor) = _ ∨
      (if m'.holdersShort = 0 then Percolator.FACTOR_ONE else short.factor) = _
    split
    · exact .inl rfl
    · exact .inr movedS.factor
  have emptyL : m'.holdersLong = 0 → m'.long.factor = Percolator.FACTOR_ONE := fun z => by
    rw [mL]
    exact ite_eq_left z
  have emptyS : m'.holdersShort = 0 → m'.short.factor = Percolator.FACTOR_ONE := fun z => by
    rw [mS]
    exact ite_eq_left z
  have emptyBoth : m'.holdersLong = 0 ∧ m'.holdersShort = 0 → m'.long.contracts = 0 ∧ m'.short.contracts = 0 :=
    fun z => by rwa [ite_eq_left z] at interest
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have oiL' := UInt64.le_iff_toNat_le.mp oiL
  have oiS' := UInt64.le_iff_toNat_le.mp oiS
  have after : m'.long.contracts.toNat ≤ 10 ^ 13 ∧ m'.short.contracts.toNat ≤ 10 ^ 13 ∧
      max m'.long.contracts.toNat m'.short.contracts.toNat * (f.m d.before).markPrice.toNat ≤
        MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
    by_cases empty : m'.holdersLong = 0 ∧ m'.holdersShort = 0
    · obtain ⟨a, b⟩ := emptyBoth empty
      have z : (0 : UInt64).toNat = 0 := rfl
      rw [a, b, z, Nat.max_self, Nat.zero_mul]
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    rw [ite_eq_right empty] at interest
    have longs : m'.long.contracts.toNat + closes = (f.m d.before).oiLong.toNat + opens := interest.1
    have shorts : m'.short.contracts.toNat + closes = (f.m d.before).oiShort.toNat + opens := interest.2
    rcases limits' with none | ⟨-, -, c1, c2, value⟩
    · have z0 : opens = 0 := by
        rw [← opensIs, none]
        rfl
      refine ⟨by omega, by omega, Nat.le_trans (Nat.mul_le_mul_right _ ?_) notional⟩
      omega
    · have c1' := UInt64.le_iff_toNat_le.mp c1
      have c2' := UInt64.le_iff_toNat_le.mp c2
      refine ⟨by omega, by omega, ?_⟩
      have e : (termsOf (f.m d.before)).mark = (f.m d.before).markPrice := rfl
      rw [e] at value
      generalize max m'.long.contracts.toNat m'.short.contracts.toNat * (f.m d.before).markPrice.toNat = v at value ⊢
      simp only [Proofs.Settle.ceilDiv_eq] at value
      rw [pos] at value ⊢
      omega
  have notZero : (f.m d.before).markPrice ≠ 0 := fun z => by
    have h0 := header.market.1
    change 0 < (marketAt d.before f.market).markPrice at h0
    change (marketAt d.before f.market).markPrice = 0 at z
    rw [z] at h0
    exact absurd h0 (by decide)
  have within : FundingArith.Bounded (marketWith (f.m d.before) m') ∧
      FundingArith.StoodBounded (marketWith (f.m d.before) m') ∧ m'.premiumSlot.toNat ≤ d.before.slot.toNat := by
    by_cases still : ¬ Proofs.TradeFill.Moves (termsOf (f.m d.before))
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long)
    · have a1 := prem.premium
      have a2 := prem.since
      have a3 := prem.owed
      have a4 := prem.stood
      rw [ite_eq_right still] at a1 a2 a3 a4
      have kept : marketWith (f.m d.before) m' = { marketWith (f.m d.before) m' with
          premiumEwma := (f.m d.before).premiumEwma, premiumSlot := (f.m d.before).premiumSlot
          fundingOwed := (f.m d.before).fundingOwed, premiumStood := (f.m d.before).premiumStood } := by
        change _ = { marketWith (f.m d.before) m' with
          premiumEwma := (bookOf (f.m d.before)).premium, premiumSlot := (bookOf (f.m d.before)).premiumSlot
          fundingOwed := (bookOf (f.m d.before)).fundingOwed, premiumStood := (bookOf (f.m d.before)).premiumStood }
        rw [← a1, ← a2, ← a3, ← a4]
        rfl
      refine ⟨?_, ?_, by rw [a2]; exact past⟩
      · rw [kept]
        exact ⟨premiumTop, owedTop⟩
      · rw [kept]
        exact stoodTop
    have moves := Decidable.not_not.mp still
    have maxPrice : MAX_PRICE.toNat = 10 ^ 12 := by decide
    have mv : (f.m d.before).maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp move_
    have largest := FundingArith.top_le (f.m d.before) mv
    have topIs : (termsOf (f.m d.before)).premTop.toNat = Funding.top (f.m d.before) := FundingArith.top_toNat ..
    have mk : (termsOf (f.m d.before)).mark.toNat ≤ 10 ^ 12 := by
      have := UInt64.le_iff_toNat_le.mp price_
      rw [maxPrice] at this
      exact this
    have pr : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark).toNat ≤ 10 ^ 12 := by
      rw [Proofs.TradeFill.pick_eq]
      split
      · exact mk
      · have := header.sizes.2
        rw [maxPrice] at this
        rw [UInt64.toNat_ofNat']
        exact Nat.le_trans (Nat.mod_le _ _) this
    have some : (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).over.toNat +
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).opens.toNat ≠ 0 := fun none =>
      moves.1 (UInt64.toNat_inj.mp (by
        have := (UInt64.ofNat f.qty).toNat_lt
        rw [Settle.add_toNat (by omega), none]
        rfl))
    have faded := FundingArith.stored_int (f.m d.before) d.before.slot
    have small := Nat.le_trans (FundingArith.premiumAt_abs (f.m d.before) d.before.slot.toNat) premiumTop
    change ((Proofs.TradeFill.faded (termsOf (f.m d.before)) d.before.slot (bookOf (f.m d.before))).toNat : Int) -
      PREM_ZERO.toNat = _ at faded
    have zero : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have full : PREM_FULL.toNat = 1000000000000 := rfl
    -- what is handed over or opened is at most the contracts of one side afterwards
    have few : (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).over.toNat +
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).opens.toNat ≤ 10 ^ 13 := by
      have heldLe {s : Impl.Settle.Side} {q g : UInt64} (w : Proofs.TradeWorks.Within s q g) :
          Proofs.TradeEffects.heldOf s q g ≤ s.contracts.toNat := by
        unfold Proofs.TradeEffects.heldOf
        rcases w with z | ⟨-, w⟩
        · have z' : q.toNat = 0 := by rw [z]; rfl
          rw [z', Nat.zero_mul, Nat.zero_div]
          exact Nat.zero_le _
        · exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm (g.toNat * _)])
      have shortLe : fits_short.toNat ≤ (f.m d.before).oiShort.toNat := by
        rw [eS]
        exact heldLe so.within.2.1
      have longLe : fits_long.toNat ≤ (f.m d.before).oiLong.toNat := by
        rw [eL]
        exact heldLe so.within.2.2.1
      have small := (UInt64.ofNat f.qty).toNat_lt
      have sum := Settle.add_toNat (a := (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).opens)
        (b := (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).over) (by omega)
      have left : ¬(m'.holdersLong = 0 ∧ m'.holdersShort = 0) := by
        refine Proofs.TradeEffects.holders_left run so hs hl ?_
        have charged : ((Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).charged
            (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).buyerTakes).toNat ≠ 0 := by
          unfold Impl.TradeMoney.Split.charged
          rw [ite_eq_left rfl, sum]
          intro z
          exact some (by omega)
        cases h : (Impl.TradeMoney.split (UInt64.ofNat f.qty) fits_short fits_long).buyerTakes <;> rw [h] at charged
        · exact .inr charged
        · exact .inl charged
      rw [ite_eq_right left] at interest
      have longs : m'.long.contracts.toNat + closes = (f.m d.before).oiLong.toNat + opens := interest.1
      have shorts : m'.short.contracts.toNat + closes = (f.m d.before).oiShort.toNat + opens := interest.2
      omega
    have moved := paid.moves (by omega) pr mk few (by omega) some
    have between := moved.between
    have near : Proofs.TradeStep.distance (termsOf (f.m d.before))
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) ≤
        Funding.top (f.m d.before) := by
      have cut : (termsOf (f.m d.before)).premTop.toNat / 1000000 * 1000000 ≤
          (termsOf (f.m d.before)).premTop.toNat := Nat.div_mul_le_self _ _
      unfold Proofs.TradeStep.distance
      exact Nat.le_trans (Nat.mul_le_mul_right 1000000 (Nat.min_le_right _ _)) (by omega)
    unfold Proofs.TradeStep.target at between
    have a1 := prem.premium
    have a2 := prem.since
    have a3 := prem.owed
    rw [ite_eq_left moves] at a1 a2 a3
    refine ⟨⟨?_, ?_⟩, ?_, by rw [a2]; exact Nat.le_refl _⟩
    · change ((m'.premium.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ Funding.top (f.m d.before)
      rw [a1]
      split at between <;> omega
    · change ((m'.fundingOwed.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ Funding.top (f.m d.before) *
        (SLOTS_PER_8H.toNat * 10 + min (SLOTS_PER_8H.toNat * 10)
          (m'.premiumSlot.toNat - (f.m d.before).lastOracleSlot.toNat))
      rw [a3, a2]
      unfold Proofs.TradeFill.owedNow
      split
      · rw [Int.sub_self]
        exact Nat.zero_le _
      have last := FundingArith.owedAt_int (f.m d.before) d.before.slot mv ⟨premiumTop, owedTop⟩
      change (((Impl.Funding.owedAt (termsOf (f.m d.before)).premSpeed (bookOf (f.m d.before)).premium
        (bookOf (f.m d.before)).premiumSlot (bookOf (f.m d.before)).fundingOwed (termsOf (f.m d.before)).lastSlot
        d.before.slot).toNat : Int) - PREM_ZERO.toNat) = _ at last
      rw [last]
      exact FundingArith.owedAt_bound (f.m d.before) _ ⟨premiumTop, owedTop⟩ past
    · have a4 := prem.stood
      rw [ite_eq_left moves] at a4
      change ((m'.premiumStood.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ Funding.top (f.m d.before) *
        min (SLOTS_PER_8H.toNat * 10) (m'.premiumSlot.toNat - (f.m d.before).lastOracleSlot.toNat)
      rw [a4, a2]
      unfold Proofs.TradeFill.stoodNow
      split
      · rw [Int.sub_self]
        exact Nat.zero_le _
      rename_i held
      have last := FundingArith.owedAt_int (f.m d.before) d.before.slot mv ⟨premiumTop, owedTop⟩
      have now : ((Proofs.TradeFill.owedNow (termsOf (f.m d.before)) d.before.slot (bookOf (f.m d.before))).toNat :
          Int) - PREM_ZERO.toNat = Audit.Funding.owedAt (f.m d.before) d.before.slot.toNat := by
        unfold Proofs.TradeFill.owedNow
        rw [ite_eq_right held]
        exact last
      have sum := FundingArith.stood_int (f.m d.before) d.before.slot _ mv ⟨premiumTop, owedTop⟩ stoodTop past now
      change (((bookOf (f.m d.before)).premiumStood + _ - (bookOf (f.m d.before)).fundingOwed).toNat : Int) -
        PREM_ZERO.toNat = _ at sum
      rw [sum]
      exact FundingArith.stoodAt_bound (f.m d.before) _ ⟨premiumTop, owedTop⟩ stoodTop past
  have kept := bookBoth_kept book
  have lendBps : (termsOf (f.m d.before)).toTerms.lendBps.toNat = (f.m d.before).maxFrontBps.toNat :=
    UInt16.toNat_toUInt64 _
  have total : m'.pool.crossMarginBuffer.toNat + m'.pool.lent.toNat =
      (f.m d.before).crossMarginBuffer.toNat + (f.m d.before).crossMarginLent.toNat := kept.1.total
  have most : m'.pool.lent.toNat ≤ max (f.m d.before).crossMarginLent.toNat
      (((f.m d.before).crossMarginBuffer.toNat + (f.m d.before).crossMarginLent.toNat) * (f.m
          d.before).maxFrontBps.toNat /
        BPS_DEN.toNat) := by
    have := kept.2
    rw [lendBps] at this
    exact this
  have lendingAfter : Lending (marketWith (f.m d.before) m') := by
    refine ⟨kept.1.empty lend1, fun none => ?_, ratio⟩
    have l0 := lend2 none
    have b0 : (f.m d.before).maxFrontBps.toNat = 0 := by
      change (f.m d.before).maxFrontBps = 0 at none
      rw [none]
      rfl
    have l1 : (f.m d.before).crossMarginLent.toNat = 0 := by rw [l0]; rfl
    rw [l1, b0, Nat.mul_zero, Nat.zero_div] at most
    exact UInt64.toNat_inj.mp (show m'.pool.lent.toNat = 0 by omega)
  have one : Percolator.FACTOR_ONE.toNat = Audit.FACTOR_ONE := rfl
  have small (x old : UInt64) (h : x = Percolator.FACTOR_ONE ∨ x = old) (le : old.toNat ≤ Audit.FACTOR_ONE) :
      x.toNat ≤ Audit.FACTOR_ONE := by
    rcases h with h | h
    · rw [h, one]
      exact Nat.le_refl _
    · rw [h]
      exact le
  have keptFactor (x old : UInt64) (h : x = Percolator.FACTOR_ONE ∨ x = old) (k : FactorKept old.toNat) :
      FactorKept x.toNat := by
    rcases h with h | h
    · rw [h, one]
      refine .inr ?_
      have : 1 ≤ FACTOR_FLOOR := by decide
      calc Audit.FACTOR_ONE = 1 * Audit.FACTOR_ONE := (Nat.one_mul _).symm
        _ ≤ FACTOR_FLOOR * Audit.FACTOR_ONE := Nat.mul_le_mul_right _ this
    · rw [h]
      exact k
  have countL : m'.long.contracts.toNat ≤ MAX_OI.toNat := by omega
  have countS : m'.short.contracts.toNat ≤ MAX_OI.toNat := by omega
  refine ⟨⟨⟨fun active => ?_, UInt64.le_iff_toNat_le.mpr countL, UInt64.le_iff_toNat_le.mpr countS,
    small _ _ factorL fL, small _ _ factorS fS, remL, remS,
    fun z => (congrArg UInt64.toNat (emptyL z)).trans one, fun z => (congrArg UInt64.toNat (emptyS z)).trans one,
    emptyBoth, after.2.2, mmim, imb, fee, front, minm, move_, price_, within.1.1, within.1.2,
    within.2.1, fun z0 => absurd z0 notZero, fun resolved => ?_,
    fun active => ⟨keptFactor _ _ factorL (factorsKept active).1, keptFactor _ _ factorS (factorsKept active).2⟩,
    auth, numbered, lendingAfter⟩, within.2.2⟩, total, most⟩
  · have e := balanced active
    change m'.long.contracts = m'.short.contracts
    by_cases empty : m'.holdersLong = 0 ∧ m'.holdersShort = 0
    · obtain ⟨a, b⟩ := emptyBoth empty
      rw [a, b]
    rw [ite_eq_right empty] at interest
    have longs : m'.long.contracts.toNat + closes = (f.m d.before).oiLong.toNat + opens := interest.1
    have shorts : m'.short.contracts.toNat + closes = (f.m d.before).oiShort.toNat + opens := interest.2
    have := congrArg UInt64.toNat e
    refine UInt64.toNat_inj.mp ?_
    omega
  · have r : (f.m d.before).status = STATUS_RESOLVED := resolved
    rcases header.market.2 with a | a
    · change (f.m d.before).status = STATUS_ACTIVE at a
      rw [a] at r
      exact absurd r (by decide)
    · change (f.m d.before).status = STATUS_WINDDOWN at a
      rw [a] at r
      exact absurd r (by decide)

end Percolator.Core.Proofs.TradeDone
