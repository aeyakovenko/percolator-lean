import Percolator.Core.Proofs.TradeSentence11

/-!
# Sentence 8 of the trade, from `Done`: the premium average
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill

/-- 8, for one fill. -/
theorem premiumMoves {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) :
    let m := f.m d.before; let old : Int := m.premiumEwma.toNat
    let new : Int := (f.m d.after).premiumEwma.toNat
    let far : Int := min (f.far d.before * 1000000 / f.mark d.before) (m.maxMoveBps.toNat * 100)
    let own : Int := PREM_ZERO.toNat + (if f.price = 0 then 0 else if f.mark d.before ≤ f.price then far else -far)
    (m.tradeFeeBps = 0 ∨ f.bothClose d.before = f.qty → new = old) ∧
    min old own ≤ new ∧ new ≤ max old own ∧ 4 * (new - old).natAbs ≤ (own - old).natAbs ∧
    (new - old).natAbs * max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat ≤
      (own - old).natAbs * (f.handedOver d.before + f.bothOpen d.before) := by
  intro m old new far own
  have header := done.header f mem
  have so := sound done sane mem
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
  have newIs : new = (m'.premium.toNat : Int) := by
    show ((f.m d.after).premiumEwma.toNat : Int) = _
    rw [now]
    rfl
  have longIs : (f.m d.after).oiLong = m'.long.contracts := by rw [now]; rfl
  have shortIs : (f.m d.after).oiShort = m'.short.contracts := by rw [now]; rfl
  rw [newIs, longIs, shortIs]
  have maxPrice : MAX_PRICE.toNat = 10 ^ 12 := by decide
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have limits := sane.2.2.1 f.market (done.markets f mem).1
  change Limits (f.m d.before) at limits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, move_, price_, prem1, prem2, -⟩ := limits
  obtain ⟨heldShort, heldLong, -, -, z, -, -, -, -, hs, hl, -, -, -, -, -, -, -, -, paid, -, prem, -⟩ :=
    (Proofs.TradeFill.fill_ok fd.run).parts
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have price : (UInt64.ofNat f.price).toNat = f.price := by
    rw [UInt64.toNat_ofNat']
    refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt header.sizes.2 (by rw [maxPrice]; decide))
  have market : marketAt d.before f.market = f.m d.before := rfl
  have buyerShort : (-position d.before f.buyer f.market).toNat = heldShort.toNat := by
    have e : heldShort.toNat =
        Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short := hs
    rw [e, position_before sane isB.1, market]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat = heldLong.toNat := by
    have e : heldLong.toNat =
        Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long := hl
    rw [e, position_before sane isB.2, market]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sp := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) heldShort heldLong
  dsimp only at sp paid prem
  have closes : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).closes.toNat =
      f.bothClose d.before := by
    unfold Fill.bothClose
    rw [sp.1, qty, buyerShort, sellerLong]
  have over : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over.toNat = f.handedOver d.before := by
    unfold Fill.handedOver
    rw [← closes, buyerShort, sellerLong, sp.2.1, qty]
  have opens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat = f.bothOpen d.before := by
    unfold Fill.bothOpen
    rw [← closes, ← over]
    have := sp.2.2
    omega
  rw [← over, ← opens]
  have whole := sp.2.2
  rw [qty] at whole
  have mOld : (bookOf (f.m d.before)).premium = m.premiumEwma := rfl
  by_cases none : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over.toNat +
      (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat = 0
  · have same : (m'.premium.toNat : Int) = old := by
      rw [prem, paid.closing none, mOld]
    rw [same, none, Int.sub_self]
    exact ⟨fun _ => rfl, Int.min_le_left _ _, Int.le_max_left _ _, Nat.zero_le _,
      by rw [Int.natAbs_zero, Nat.zero_mul]; exact Nat.zero_le _⟩
  have mv : (termsOf (f.m d.before)).maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp move_
  have mk : (termsOf (f.m d.before)).mark.toNat ≤ 10 ^ 12 := by
    have := UInt64.le_iff_toNat_le.mp price_
    rw [maxPrice] at this
    exact this
  have pr : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark).toNat ≤ 10 ^ 12 := by
    rw [Proofs.TradeFill.pick_eq]
    split
    · exact mk
    · rw [price]
      exact maxPrice ▸ header.sizes.2
  have few : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over.toNat +
      (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat ≤ 10 ^ 13 := by
    have lim := (limits_after done sane mem fd.run).1
    change Limits (marketWith (f.m d.before) m') at lim
    have oiL : m'.long.contracts.toNat ≤ 10 ^ 13 := UInt64.le_iff_toNat_le.mp lim.2.1
    have oiS : m'.short.contracts.toNat ≤ 10 ^ 13 := UInt64.le_iff_toNat_le.mp lim.2.2.1
    obtain ⟨c, o, -, isC, isO, longs, shorts, -⟩ := Proofs.TradeEffects.moves fd.run so
    have eS : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short =
        heldShort.toNat := hs.symm
    have eL : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long =
        heldLong.toNat := hl.symm
    rw [eS, eL] at isC isO
    dsimp only at isC isO longs shorts
    have leS : heldShort.toNat ≤ (f.m d.before).oiShort.toNat := by
      rw [hs]
      exact held_le_contracts (UInt64.le_iff_toNat_le.mp so.cut.2) (by have := so.within.2; omega)
    have leL : heldLong.toNat ≤ (f.m d.before).oiLong.toNat := by
      rw [hl]
      exact held_le_contracts (UInt64.le_iff_toNat_le.mp so.cut.1) (by have := so.within.1; omega)
    have longs' : m'.long.contracts.toNat + c = (f.m d.before).oiLong.toNat + o := longs
    have shorts' : m'.short.contracts.toNat + c = (f.m d.before).oiShort.toNat + o := shorts
    omega
  have moved := paid.moves (by omega) pr mk few ⟨prem1, prem2⟩ none
  have after : (m'.premium.toNat : Int) = (z.premium.toNat : Int) := by rw [prem]
  rw [after]
  have max_ : (Impl.Settle.greatest m'.long.contracts m'.short.contracts).toNat =
      max m'.long.contracts.toNat m'.short.contracts.toNat := Proofs.Settle.greatest_toNat _ _
  have sum : ((Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over +
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens).toNat =
      (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over.toNat +
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat := Settle.add_toNat (by omega)
  have ownIs : own = (Proofs.TradeStep.target (termsOf (f.m d.before))
      (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) : Int) := by
    have zero : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have markIs : f.mark d.before = (termsOf (f.m d.before)).mark.toNat := rfl
    have moveIs : m.maxMoveBps.toNat = (termsOf (f.m d.before)).maxMoveBps.toNat := rfl
    have markPos : 0 < (termsOf (f.m d.before)).mark.toNat := UInt64.lt_iff_toNat_lt.mp header.market.1
    have priced : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark).toNat =
        if f.price = 0 then (termsOf (f.m d.before)).mark.toNat else f.price := by
      rw [Proofs.TradeFill.pick_eq]
      have e : UInt64.ofNat f.price = 0 ↔ f.price = 0 := by
        rw [← UInt64.toNat_inj, price]
        rfl
      by_cases z : f.price = 0
      · rw [ite_eq_left (e.mpr z), ite_eq_left z]
      · rw [ite_eq_right (mt e.mp z), ite_eq_right z, price]
    have farIs : far = (Proofs.TradeStep.distance (termsOf (f.m d.before)) (UInt64.ofNat f.price) : Int) := by
      show Min.min ((f.far d.before : Int) * 1000000 / (f.mark d.before : Int)) ((m.maxMoveBps.toNat : Int) * 100) = _
      unfold Proofs.TradeStep.distance Fill.far
      rw [price, moveIs, markIs]
      have both (a b : Nat) : (Nat.min a b : Int) = Min.min (a : Int) (b : Int) := by
        change ((Min.min a b : Nat) : Int) = _
        omega
      rw [both]
      simp only [Int.natCast_ediv, Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
    show (PREM_ZERO.toNat : Int) + (if f.price = 0 then 0 else if f.mark d.before ≤ f.price then far else -far) = _
    unfold Proofs.TradeStep.target
    simp only [UInt64.le_iff_toNat_le, priced, ← markIs]
    by_cases z : f.price = 0
    · have d0 : Proofs.TradeStep.distance (termsOf (f.m d.before))
          (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) = 0 := by
        unfold Proofs.TradeStep.distance
        rw [priced, ite_eq_left z, Nat.sub_self, Nat.add_zero, Nat.zero_mul, Nat.zero_div]
        exact Nat.zero_min _
      rw [ite_eq_left z, ite_eq_left z, d0, markIs, ite_eq_left (Nat.le_refl _), Int.add_zero, Nat.add_zero]
    have same : pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark =
        UInt64.ofNat f.price := by
      refine UInt64.toNat_inj.mp ?_
      rw [priced, ite_eq_right z, price]
    rw [ite_eq_right z, ite_eq_right z, same, farIs]
    have near : Proofs.TradeStep.distance (termsOf (f.m d.before)) (UInt64.ofNat f.price) ≤ PREM_ZERO.toNat :=
      Nat.le_trans (Nat.min_le_right _ _) (by omega)
    split
    · rw [Int.natCast_add]
    · rw [Int.ofNat_sub near, Int.sub_eq_add_neg]
  have oldIs : old = ((bookOf (f.m d.before)).premium.toNat : Int) := rfl
  rw [ownIs, oldIs]
  have between := moved.between
  have quarter := moved.quarter
  have share := moved.share
  rw [max_, sum] at share
  refine ⟨fun h => ?_, by omega, by omega, quarter, share⟩
  rcases h with fee | all
  · rw [moved.free (.inl fee)]
  · have h1 : f.handedOver d.before = 0 := by unfold Fill.handedOver; rw [all, Nat.sub_self, Nat.zero_min]
    have h2 : f.bothOpen d.before = 0 := by unfold Fill.bothOpen; rw [all, Nat.sub_self, Nat.zero_sub]
    exact absurd (by rw [over, opens, h1, h2]) none

end Percolator.Core.Proofs.TradeDone
