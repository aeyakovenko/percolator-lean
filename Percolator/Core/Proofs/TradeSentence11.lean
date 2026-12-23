import Percolator.Core.Proofs.TradeSentences

/-!
# Sentence 11 of the trade, from `Done`: nothing else changes, and `Sane` is true again
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl (Settle.Side Settle.Pool Settle.Trader TradeStep.Terms)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)
open Percolator.Core.Proofs.TradeEffects (hasUnits)

/-! ### The market's money -/

/-- What a booking leaves of the lent insurance: nothing is made or lost between insurance and loan, a loan exists only
    while the pool is empty, and the loan does not grow. -/
structure Kept11 (p p' : Impl.Settle.Pool) : Prop where
  total : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat
  empty : (p.cash = 0 ∨ p.lent = 0) → (p'.cash = 0 ∨ p'.lent = 0)

theorem Kept11.trans {p q r : Impl.Settle.Pool} (a : Kept11 p q) (b : Kept11 q r) : Kept11 p r :=
  ⟨b.total.trans a.total, fun h => b.empty (a.empty h)⟩

private theorem zero_of {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h

theorem collect_kept {p p' : Impl.Settle.Pool} {money : UInt64} (h : (Impl.Settle.collect p money).eval = .ok p') :
    Kept11 p p' ∧ p'.lent.toNat ≤ p.lent.toNat := by
  simp only [Impl.Settle.collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨insurance, h1, cash, h2, rfl⟩ := h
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
  obtain ⟨_, -, _, -, owed, -, q, h3, h1⟩ := h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, -, -⟩ := h1
  have a := collect_kept h3
  have b := collect_kept h2
  have a' : Kept11 p q := ⟨a.1.total, a.1.empty⟩
  exact ⟨a'.trans b.1, Nat.le_trans b.2 a.2⟩

/-- Paying gains: insurance may be lent, up to the market's share of all insurance. -/
theorem payGains_kept {t : Impl.Settle.Terms} {p : Impl.Settle.Pool} {x : Impl.Settle.Trader}
    {r : Impl.Settle.Pool × Impl.Settle.Trader} (h : (Impl.Settle.payGains t p x).eval = .ok r) :
    Kept11 p r.1 ∧ r.1.lent.toNat ≤
      max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
  obtain ⟨limit, funds, paid, l1, l2, l3, l4, l5, -, l7⟩ := (Proofs.TradeBook.payGains_iff ..).mp h
  subst l7
  have share := (bpsFloor_exact l1).2.1
  have back := Proofs.TradeBook.backing_toNat p
  have most : limit.toNat ≤ (p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000 := by
    rw [share]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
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
  have s3 := Proofs.Settle.sub_toNat (a := p.insurance) (b := paid - Impl.Settle.least paid p.cash) (by omega)
  have bound := p.insurance.toNat_lt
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
      max p.lent.toNat ((p.insurance.toNat + p.lent.toNat) * t.lendBps.toNat / 10000) := by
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

/-! ### The contracts of the two sides -/

/-- A move never splits a contract into more units than before. -/
theorem move_share {s s' : Impl.Settle.Side} {had held removes adds taken added : UInt64}
    (cut : s.contracts ≤ s.units) (hadLe : had ≤ s.units)
    (heldIs : held.toNat = Proofs.TradeSides.worth s.units.toNat s.contracts.toNat had.toNat)
    (le : removes ≤ held) (h : (Impl.TradeSides.move s had held removes adds).eval = .ok (s', taken, added))
    (kept : ShareKept s.contracts.toNat s.units.toNat) : ShareKept s'.contracts.toNat s'.units.toNat := by
  have moved := Proofs.TradeSides.move_ok cut hadLe heldIs le h
  have cs := moved.contracts
  have us := moved.units
  have en := moved.enough
  have c' := UInt64.le_iff_toNat_le.mp cut
  have r' := UInt64.le_iff_toNat_le.mp le
  have h' := UInt64.le_iff_toNat_le.mp hadLe
  unfold ShareKept UNITS_PER_CONTRACT at kept ⊢
  by_cases full : s.contracts = s.units
  · have u := (moved.uncut full).1
    have := congrArg UInt64.toNat u
    omega
  have lt : s.contracts.toNat < s.units.toNat :=
    Nat.lt_of_le_of_ne c' fun e => full (UInt64.toNat_inj.mp e)
  have heldC : held.toNat ≤ s.contracts.toNat := by
    rw [heldIs, Proofs.TradeSides.worth, ite_eq_right (by omega)]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h')
  simp only [Impl.TradeSides.move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    Scalar.eval_ite] at h
  obtain ⟨a, ha, t, ht, contracts, -, units, -, -, -, h⟩ := h
  have pair := Prod.mk.inj (Prod.mk.inj h).2
  rw [pair.2] at ha
  rw [pair.1] at ht
  by_cases zero : s.contracts.toNat = 0
  · have none : adds.toNat = 0 := by
      refine Classical.byContradiction fun no => ?_
      have d : decide (adds = 0 ∨ s.units = s.contracts) = false :=
        decide_eq_false fun x => x.elim (fun e => no (by rw [e]; rfl)) fun e => full e.symm
      rw [d] at ha
      have := (mulDivFloor_exact ha).1
      omega
    exact .inl (by omega)
  have floor : added.toNat * s.contracts.toNat ≤ adds.toNat * s.units.toNat := by
    by_cases d : adds = 0 ∨ s.units = s.contracts
    · rw [decide_eq_true d] at ha
      have e : adds = added := Except.ok.inj ha
      rcases d with d | d
      · have z : added.toNat = 0 := by rw [← e, d]; rfl
        rw [z, Nat.zero_mul]
        exact Nat.zero_le _
      · exact absurd d.symm full
    · rw [decide_eq_false d] at ha
      obtain ⟨-, -, -, q, -⟩ := mulDivFloor_exact ha
      exact q
  have ceil : removes.toNat * s.units.toNat ≤ taken.toNat * s.contracts.toNat := by
    by_cases d : removes = held
    · rw [decide_eq_true d] at ht
      have e : had = taken := Except.ok.inj ht
      have q : removes.toNat = had.toNat * s.contracts.toNat / s.units.toNat := by
        rw [d, heldIs, Proofs.TradeSides.worth, ite_eq_right (by omega)]
      rw [q, ← e]
      exact Nat.div_mul_le_self _ _
    · rw [decide_eq_false d] at ht
      obtain ⟨-, -, -, q, -⟩ := mulDivCeil_exact ht
      exact q
  have key : s'.units.toNat * s.contracts.toNat ≤ s.units.toNat * s'.contracts.toNat := by
    have m1 := congrArg (· * s.contracts.toNat) us
    have m2 := congrArg (s.units.toNat * ·) cs
    rw [Nat.add_mul, Nat.add_mul] at m1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm s.units.toNat removes.toNat,
      Nat.mul_comm s.units.toNat adds.toNat] at m2
    omega
  refine .inr (Nat.le_of_mul_le_mul_right (c := s.contracts.toNat) ?_ (by omega))
  have := Nat.mul_le_mul_right s'.contracts.toNat (kept.resolve_left zero)
  calc s'.units.toNat * s.contracts.toNat ≤ s.units.toNat * s'.contracts.toNat := key
    _ ≤ 1000 * s.contracts.toNat * s'.contracts.toNat := this
    _ = 1000 * s'.contracts.toNat * s.contracts.toNat := by grind

/-! ### The market after one fill -/

private theorem held_le_contracts {U C u : Nat} (cut : C ≤ U) (le : u ≤ U) : Proofs.TradeSides.worth U C u ≤ C := by
  unfold Proofs.TradeSides.worth
  split
  · omega
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)

/-- A fill keeps the limits of its market. -/
theorem limits_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {m' : Book} {a' b' : Position} {ta tb : Tally}
    (run : (fill (termsOf (f.m d.before)) ⟨4, UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ (bookOf (f.m d.before))
      (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval = .ok (m', (a', ta), (b', tb))) :
    Limits (marketWith (f.m d.before) m') ∧
    (marketWith (f.m d.before) m').insurance.toNat + (marketWith (f.m d.before) m').insFronted.toNat =
      (f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat ∧
    (marketWith (f.m d.before) m').insFronted.toNat ≤ max (f.m d.before).insFronted.toNat
      (((f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat) * (f.m d.before).maxFrontBps.toNat /
        BPS_DEN.toNat) := by
  have so := sound done sane mem
  have header := done.header f mem
  have isM := (done.markets f mem).1
  have limits := sane.2.2.1 f.market isM
  have market : marketAt d.before f.market = f.m d.before := rfl
  rw [market] at limits
  obtain ⟨balanced, oiL, oiS, cutL, cutS, -, -, notional, mmim, imb, fee, front, minm, move_, price_, prem1, prem2,
    -, -, share, auth, lend1, lend2, ratio⟩ := limits
  have filled := Proofs.TradeFill.fill_ok run
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, book, mvL, mvS,
    paid, -, prem, cap, -, -, -, -, -, -, -, -⟩ := filled.parts
  obtain ⟨closes, opens, -, isCloses, isOpens, longs, shorts, -⟩ := Proofs.TradeEffects.moves run so
  have so1 := so.cut.1
  have so2 := so.cut.2
  have cut1 := UInt64.le_iff_toNat_le.mp so1
  have cut2 := UInt64.le_iff_toNat_le.mp so2
  have within1 := so.within.1
  have within2 := so.within.2
  have movedL := Proofs.TradeSides.move_ok so1 (UInt64.le_iff_toNat_le.mpr (by omega)) hl
    (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong false).2.1 mvL
  have movedS := Proofs.TradeSides.move_ok so2 (UInt64.le_iff_toNat_le.mpr (by omega)) hs
    (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong true).2.1 mvS
  have heldS : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.seller f.market).short ≥ 0 :=
    Nat.zero_le _
  clear heldS
  have eS : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short =
      heldShort.toNat := hs.symm
  have eL : Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long =
      heldLong.toNat := hl.symm
  rw [eS, eL] at isCloses isOpens
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  obtain ⟨sc, so_, whole⟩ := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) heldShort heldLong
  dsimp only at sc so_ whole isCloses isOpens longs shorts cap paid
  have opensIs : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat = opens := by omega
  have longs' : m'.long.contracts.toNat + closes = (f.m d.before).oiLong.toNat + opens := longs
  have shorts' : m'.short.contracts.toNat + closes = (f.m d.before).oiShort.toNat + opens := shorts
  have heldSle : heldShort.toNat ≤ (f.m d.before).oiShort.toNat := by
    rw [hs]
    exact held_le_contracts cut2 (by omega)
  have heldLle : heldLong.toNat ≤ (f.m d.before).oiLong.toNat := by
    rw [hl]
    exact held_le_contracts cut1 (by omega)
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have oiL' := UInt64.le_iff_toNat_le.mp oiL
  have oiS' := UInt64.le_iff_toNat_le.mp oiS
  have after : m'.long.contracts.toNat ≤ 10 ^ 13 ∧ m'.short.contracts.toNat ≤ 10 ^ 13 ∧
      max m'.long.contracts.toNat m'.short.contracts.toNat * (f.m d.before).markPrice.toNat ≤
        MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
    rcases cap with none | ⟨-, -, c1, c2, value⟩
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
      unfold Proofs.Settle.ceilDiv at value
      rw [pos] at value ⊢
      omega
  have notZero : (f.m d.before).markPrice ≠ 0 := fun z => by
    have h0 := header.market.1
    change 0 < (marketAt d.before f.market).markPrice at h0
    change (marketAt d.before f.market).markPrice = 0 at z
    rw [z] at h0
    exact absurd h0 (by decide)
  have premium : PREM_ZERO.toNat ≤ m'.premium.toNat + 10 ^ 6 ∧ m'.premium.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 := by
    rw [prem]
    by_cases none : (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).over.toNat +
        (Impl.TradeMoney.split (UInt64.ofNat f.qty) heldShort heldLong).opens.toNat = 0
    · rw [paid.closing none]
      exact ⟨prem1, prem2⟩
    have maxPrice : MAX_PRICE.toNat = 10 ^ 12 := by decide
    have mv : (termsOf (f.m d.before)).maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp move_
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
    have moved := paid.moves (by omega) pr mk (by omega) ⟨prem1, prem2⟩ none
    have between := moved.between
    have near : Proofs.TradeStep.distance (termsOf (f.m d.before))
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) ≤ 150000 :=
      Nat.le_trans (Nat.min_le_right _ _) (by omega)
    have zero : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have old : (bookOf (f.m d.before)).premium = (f.m d.before).premiumEwma := rfl
    unfold Proofs.TradeStep.target at between
    rw [old] at between
    split at between <;> omega
  have shareAfter : (f.m d.before).status = STATUS_ACTIVE →
      ShareKept m'.long.contracts.toNat m'.long.units.toNat ∧
        ShareKept m'.short.contracts.toNat m'.short.units.toNat := fun active =>
    ⟨move_share so1 (UInt64.le_iff_toNat_le.mpr (by omega)) hl
        (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong false).2.1 mvL (share active).1,
      move_share so2 (UInt64.le_iff_toNat_le.mpr (by omega)) hs
        (Proofs.TradeMoney.takenOff_ok (UInt64.ofNat f.qty) heldShort heldLong true).2.1 mvS (share active).2⟩
  have kept := bookBoth_kept book
  have lendBps : (termsOf (f.m d.before)).toTerms.lendBps.toNat = (f.m d.before).maxFrontBps.toNat :=
    UInt16.toNat_toUInt64 _
  have total : m'.pool.insurance.toNat + m'.pool.lent.toNat =
      (f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat := kept.1.total
  have most : m'.pool.lent.toNat ≤ max (f.m d.before).insFronted.toNat
      (((f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat) * (f.m d.before).maxFrontBps.toNat /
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
    have l1 : (f.m d.before).insFronted.toNat = 0 := by rw [l0]; rfl
    rw [l1, b0, Nat.mul_zero, Nat.zero_div] at most
    exact UInt64.toNat_inj.mp (show m'.pool.lent.toNat = 0 by omega)
  refine ⟨⟨fun active => ?_, UInt64.le_iff_toNat_le.mpr (show m'.long.contracts.toNat ≤ MAX_OI.toNat by omega),
    UInt64.le_iff_toNat_le.mpr (show m'.short.contracts.toNat ≤ MAX_OI.toNat by omega), movedL.less, movedS.less,
    movedL.small, movedS.small, after.2.2, mmim, imb, fee, front, minm, move_, price_, premium.1, premium.2,
    fun z0 => absurd z0 notZero, fun resolved => ?_, shareAfter, auth, lendingAfter⟩, total, most⟩
  · have e := balanced active
    refine UInt64.toNat_inj.mp (show m'.long.contracts.toNat = m'.short.contracts.toNat from ?_)
    have := congrArg UInt64.toNat e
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
