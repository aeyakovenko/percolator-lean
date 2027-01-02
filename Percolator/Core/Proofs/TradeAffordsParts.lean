import Percolator.Core.Proofs.TradeCredit
import Percolator.Core.Proofs.TradeSize

/-! # The parts of a fill that both can afford

What the market and the order must allow (`Allowed`, `Sums`), and that each part of the fill succeeds then. -/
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

/-! ## The parts -/

/-- A share of a value that fits can always be computed. -/
theorem fee_works {mark n bps : UInt64} (value : n.toNat * mark.toNat ≤ 10 ^ 23) (hb : bps.toNat ≤ 10000) :
    ∃ r, (Impl.Settle.shareOfValue mark n bps).eval = .ok r ∧ r.toNat ≤ 10 ^ 17 := by
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have e4 : BPS_DEN.toNat = 10000 := rfl
  have v : ceilDiv (n.toNat * mark.toNat) 1000000 ≤ 10 ^ 17 := by
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  have sh : ceilDiv (ceilDiv (n.toNat * mark.toNat) 1000000 * bps.toNat) 10000 ≤ 10 ^ 17 := by
    have := Nat.mul_le_mul v hb
    generalize ceilDiv (n.toNat * mark.toNat) 1000000 * bps.toNat = w at *
    simp only [Proofs.Settle.ceilDiv_eq]
    omega
  obtain ⟨w, h1⟩ := ceil_works (a := n) (b := mark) (d := POS_SCALE) (by decide) (by rw [e6]; omega)
  have ew := (mulDivCeil_exact h1).2.2.1
  rw [e6] at ew
  obtain ⟨r, h2⟩ := ceil_works (a := w) (b := bps) (d := LeanSVM.Verify.BPS_SCALE) (by decide) (by
    rw [scale, e4, ew, ← Proofs.Settle.ceilDiv_eq]
    exact Nat.lt_of_le_of_lt sh (by decide))
  have h3 : (Impl.Settle.shareOfValue mark n bps).eval = .ok r := by
    simp only [Impl.Settle.shareOfValue, Scalar.eval_ok_bind]
    exact ⟨w, h1, h2⟩
  have er := shareOfValue_ok h3
  rw [e6, e4] at er
  exact ⟨r, h3, by omega⟩

/-- The money part of a fill works if the one who pays the price difference can hold it with his fee. -/
theorem pay_all_works {t : Terms} {s : Split} {qty price contracts fees premium : UInt64}
    (feeBps : t.feeBps.toNat ≤ 10000)
    (valueB : (s.charged true).toNat * t.mark.toNat ≤ 10 ^ 23)
    (valueS : (s.charged false).toNat * t.mark.toNat ≤ 10 ^ 23)
    (buyer : (priceDiff t qty price).toNat + feeOf t (s.charged true) < 2 ^ 64)
    (seller : (-priceDiff t qty price).toNat + feeOf t (s.charged false) < 2 ^ 64)
    (small : gap t qty price < 2 ^ 64)
    (market : fees.toNat + feeOf t (s.charged true) + feeOf t (s.charged false) < 2 ^ 64) :
    ∃ z, (pay t s qty price contracts fees premium).eval = .ok z ∧
      z.buyerGets.toNat = (-priceDiff t qty price).toNat ∧ z.sellerGets.toNat = (priceDiff t qty price).toNat := by
  obtain ⟨diff, h1⟩ := ceil_works (a := qty) (b := excess price t.mark + excess t.mark price) (d := POS_SCALE)
    (by decide) (by rw [gap_eq]; exact small)
  have e1 := (mulDivCeil_exact h1).2.2.1
  rw [gap_eq] at e1
  have eD : diff.toNat = gap t qty price := by rw [e1, gap, Proofs.Settle.ceilDiv_eq]
  obtain ⟨bf, h2, -⟩ := fee_works valueB feeBps
  obtain ⟨sf, h3, -⟩ := fee_works valueS feeBps
  have eB : bf.toNat = feeOf t (s.charged true) := shareOfValue_ok h2
  have eS : sf.toNat = feeOf t (s.charged false) := shareOfValue_ok h3
  have two := add_works (a := bf) (b := sf) (by omega)
  have twoN := add_toNat (a := bf) (b := sf) (by omega)
  have all := add_works (a := fees) (b := bf + sf) (by omega)
  have z : (0 : UInt64).toNat = 0 := rfl
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  by_cases up : t.mark ≤ price
  · simp only [up, ite_true, UInt64.sub_self]
    have d : priceDiff t qty price = (gap t qty price : Int) := by rw [priceDiff, ite_eq_left up]
    have a := add_works (a := diff) (b := bf) (by omega)
    have b := add_works (a := 0) (b := sf) (by have := sf.toNat_lt; omega)
    refine ⟨_, ⟨diff, h1, bf, h2, sf, h3, _, a _, _, b _, _, two _, _, all _, rfl⟩, ?_, ?_⟩ <;> dsimp only <;> omega
  · simp only [up, ite_false, UInt64.sub_zero]
    have d : priceDiff t qty price = -(gap t qty price : Int) := by rw [priceDiff, ite_eq_right up]
    have a := add_works (a := 0) (b := bf) (by have := bf.toNat_lt; omega)
    have b := add_works (a := diff) (b := sf) (by omega)
    refine ⟨_, ⟨diff, h1, bf, h2, sf, h3, _, a _, _, b _, _, two _, _, all _, rfl⟩, ?_, ?_⟩ <;> dsimp only <;> omega

/-- A payer's cost covers both parts of what `pay` adds up. -/
theorem parts_fit {x : Int} {f : Nat} (h : (x + f).toNat < 2 ^ 64) (hf : f < 2 ^ 64) : x.toNat + f < 2 ^ 64 := by
  omega

/-! ## The whole fill -/

/-- The parts of an order: what the two hold on the sides where they take off, in contracts. -/
def splitOf (o : Order) (m : Book) (a b : Position) : Split :=
  split o.qty (.ofNat (heldOf m.short a.short a.factor)) (.ofNat (heldOf m.long b.long b.factor))

/-- What the market and the order must allow (`Fits` of the promise). -/
structure Allowed (t : Terms) (o : Order) (m : Book) (a b : Position) : Prop where
  some : 0 < o.qty
  high : o.price.toNat ≤ 10 ^ 12
  /-- One side of a position at most, and nobody holds more than their side has. -/
  sound : Sound m a b
  /-- Together the two hold at most what a side has. -/
  longs : partsNat m.long.factor a.long a.factor + partsNat m.long.factor b.long b.factor ≤
    m.long.contracts.toNat * PARTS.toNat
  shorts : partsNat m.short.factor a.short a.factor + partsNat m.short.factor b.short b.factor ≤
    m.short.contracts.toNat * PARTS.toNat
  /-- Nothing is opened while a side is put out. -/
  live : (splitOf o m a b).opens = 0 ∨ m.long.factor ≠ 0 ∧ m.short.factor ≠ 0
  near : (splitOf o m a b).closes = o.qty ∨
    ((pick o.price o.price t.mark).toNat - t.mark.toNat) + (t.mark.toNat - (pick o.price o.price t.mark).toNat) ≤
      t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat
  active : (splitOf o m a b).opens = 0 ∨ t.active = true
  room : (splitOf o m a b).opens = 0 ∨ ∀ oi ∈ [m.long.contracts.toNat, m.short.contracts.toNat],
    let n := oi + (splitOf o m a b).opens.toNat - (splitOf o m a b).closes.toNat
    n ≤ t.maxContracts.toNat ∧ n ≤ MAX_OI.toNat ∧ ceilDiv (n * t.mark.toNat) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat

/-- What `Sane` says of the market beyond `InLimits`, and that all money fits into one vault. -/
structure Sums (t : Terms) (o : Order) (m : Book) (a b : Position) : Prop where
  feeBps : t.feeBps.toNat ≤ 10000
  owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat
  /-- The market counts at least the positions of these two. -/
  longs : (count a.long).toNat + (count b.long).toNat ≤ m.holdersLong.toNat ∧ m.holdersLong.toNat ≤ 2 ^ 62
  shorts : (count a.short).toNat + (count b.short).toNat ≤ m.holdersShort.toNat ∧ m.holdersShort.toNat ≤ 2 ^ 62
  legs : (count (a.long + a.short)).toNat + (count (b.long + b.short)).toNat ≤ m.openLegs.toNat ∧
    m.openLegs.toNat ≤ 2 ^ 62
  /-- The reward account can take both fees. -/
  fees : m.fees.toNat + feeOf t ((splitOf o m a b).charged true) +
    feeOf t ((splitOf o m a b).charged false) < 2 ^ 64

/-- What a fill did to one trader. `k` is the counter of the side on which he stood, `mm` and `im` are what the margins
    of the new position are at most. -/
structure After (k : UInt64) (p : Pool) (x y : Position) (n : Tally) (mm im : Nat) (cost : Int) (needs : Bool) :
    Prop where
  mm : y.mm.toNat ≤ mm ∧ y.mm.toNat ≤ 2 ^ 57
  im : y.im.toNat ≤ im ∧ y.im.toNat ≤ 2 ^ 57
  lock : y.lock.toNat ≤ x.lock.toNat ∧ y.lock.toNat ≤ y.mm.toNat
  debt : n.debt.toNat = lossOf k p (asTrader x) - x.lock.toNat
  kept : x.lock.toNat + n.debt.toNat ≤ n.freed.toNat + y.lock.toNat + lossOf k p (asTrader x)
  money : (n.pays.toNat : Int) - n.gets.toNat = cost
  needs : n.needsInitial = needs

/-- What the buyer and the seller of this order pay: the price difference and the fee. -/
def costA (t : Terms) (o : Order) (m : Book) (a b : Position) : Int :=
  priceDiff t o.qty (pick o.price o.price t.mark) + feeOf t ((splitOf o m a b).charged true)
def costB (t : Terms) (o : Order) (m : Book) (a b : Position) : Int :=
  -priceDiff t o.qty (pick o.price o.price t.mark) + feeOf t ((splitOf o m a b).charged false)

/-- What is on a side after the fill, if the market has room for what is opened. -/
theorem room_after {t : Terms} {oi opens closes : UInt64} (small : oi.toNat ≤ 10 ^ 13)
    (value : oi.toNat * t.mark.toNat ≤ 10 ^ 23) (cl : closes.toNat ≤ oi.toNat)
    (room : opens = 0 ∨ let n := oi.toNat + opens.toNat - closes.toNat
      n ≤ t.maxContracts.toNat ∧ n ≤ MAX_OI.toNat ∧
        ceilDiv (n * t.mark.toNat) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat) :
    let n := oi.toNat + opens.toNat - closes.toNat
    n ≤ 10 ^ 13 ∧ n * t.mark.toNat ≤ 10 ^ 23 ∧
      (opens ≠ 0 → n ≤ t.maxContracts.toNat ∧ ceilDiv (n * t.mark.toNat) 1000000 ≤ 10 ^ 17) := by
  dsimp only at room ⊢
  rcases room with none_ | ⟨r1, r2, r3⟩
  · have : opens.toNat = 0 := by rw [none_]; rfl
    have le : oi.toNat + opens.toNat - closes.toNat ≤ oi.toNat := by omega
    exact ⟨Nat.le_trans le small, Nat.le_trans (Nat.mul_le_mul_right _ le) value, fun h => absurd none_ h⟩
  · have e6 : POS_SCALE.toNat = 1000000 := rfl
    have eOI : MAX_OI.toNat = 10 ^ 13 := rfl
    have eN : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
    rw [eOI] at r2
    rw [e6, eN] at r3
    refine ⟨r2, ?_, fun _ => ⟨r1, r3⟩⟩
    generalize (oi.toNat + opens.toNat - closes.toNat) * t.mark.toNat = w at r3 ⊢
    simp only [Proofs.Settle.ceilDiv_eq] at r3
    omega

/-- The check of the program's limits on the open contracts passes. -/
theorem limits_pass {t : Terms} {opens long' short' value : UInt64} {nl ns : Nat} (hl : long'.toNat = nl)
    (hs : short'.toNat = ns)
    (rl : opens ≠ 0 → nl ≤ t.maxContracts.toNat ∧ ceilDiv (nl * t.mark.toNat) 1000000 ≤ 10 ^ 17)
    (rs : opens ≠ 0 → ns ≤ t.maxContracts.toNat ∧ ceilDiv (ns * t.mark.toNat) 1000000 ≤ 10 ^ 17)
    (bl : nl ≤ 10 ^ 13) (bs : ns ≤ 10 ^ 13)
    (hv : (mulDivCeil (Impl.Settle.greatest long' short') t.mark POS_SCALE).eval = .ok value) :
    (decide (opens = 0) || (decide (Impl.Settle.greatest long' short' ≤ t.maxContracts) &&
      decide (Impl.Settle.greatest long' short' ≤ MAX_OI) && decide (value ≤ MAX_MKT_NOTIONAL))) = true := by
  by_cases none_ : opens = 0
  · rw [decide_eq_true none_, Bool.true_or]
  obtain ⟨r1, r2⟩ := rl none_
  obtain ⟨q1, q2⟩ := rs none_
  rw [Proofs.Settle.ceilDiv_eq] at r2 q2
  have gC := greatest_toNat long' short'
  rw [hl, hs] at gC
  have eOI : MAX_OI.toNat = 10 ^ 13 := rfl
  have eN : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := rfl
  have ev := (mulDivCeil_exact hv).2.2.1
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  rw [gC, e6] at ev
  have most : value.toNat ≤ 10 ^ 17 := by
    rcases Nat.le_total nl ns with h | h
    · rw [Nat.max_eq_right h] at ev
      exact ev ▸ q2
    · rw [Nat.max_eq_left h] at ev
      exact ev ▸ r2
  have c1 : Impl.Settle.greatest long' short' ≤ t.maxContracts := by
    rw [UInt64.le_iff_toNat_le, gC]; exact Nat.max_le.mpr ⟨r1, q1⟩
  have c2 : Impl.Settle.greatest long' short' ≤ MAX_OI := by
    rw [UInt64.le_iff_toNat_le, gC, eOI]; exact Nat.max_le.mpr ⟨bl, bs⟩
  have c3 : value ≤ MAX_MKT_NOTIONAL := by rw [UInt64.le_iff_toNat_le, eN]; exact most
  rw [decide_eq_true c1, decide_eq_true c2, decide_eq_true c3]
  exact Bool.or_true _

/-- What a side has after a fill: the two have at most all of it, and who has something finds the factor not 0. -/
theorem after_move {s s' : Side} {xQty xFactor held removes yQty yFactor adds x y : UInt64}
    (mv : Moved s s' xQty xFactor held removes yQty yFactor adds x y)
    (isHeld : held.toNat = partsNat s.factor xQty xFactor / PARTS.toNat) (hr : removes ≤ held)
    (pair : partsNat s.factor xQty xFactor + partsNat s.factor yQty yFactor ≤ s.contracts.toNat * PARTS.toNat)
    (live : adds.toNat ≠ 0 → removes.toNat = 0 → s.factor ≠ 0) :
    x.toNat + y.toNat ≤ s'.contracts.toNat * PARTS.toNat ∧ (x ≠ 0 → 0 < s'.factor.toNat) ∧
      (y ≠ 0 → 0 < s'.factor.toNat) := by
  rw [UInt64.le_iff_toNat_le] at hr
  have pos (q f : UInt64) (h : partsNat s.factor q f ≠ 0) : 0 < s.factor.toNat := by
    refine Nat.pos_of_ne_zero fun e => h ?_
    unfold partsNat
    rw [e, Nat.mul_zero, Nat.zero_div]
  have off : removes.toNat * PARTS.toNat ≤ partsNat s.factor xQty xFactor := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ hr) ?_
    rw [isHeld]
    exact Nat.div_mul_le_self ..
  have cs := mv.contracts
  have added := mv.added
  have z : (0 : UInt64).toNat = 0 := rfl
  have new : (s'.contracts.toNat + removes.toNat) * PARTS.toNat =
      (s.contracts.toNat + adds.toNat) * PARTS.toNat := by rw [cs]
  rw [Nat.add_mul, Nat.add_mul] at new
  have xle : x.toNat + removes.toNat * PARTS.toNat ≤ partsNat s.factor xQty xFactor := by
    by_cases all : removes = held
    · rw [mv.all all, z, Nat.zero_add]
      exact off
    · exact Nat.le_of_eq (mv.rest all)
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩
  · rw [mv.factor]
    refine pos xQty xFactor fun e => h (UInt64.toNat_inj.mp ?_)
    rw [z]
    omega
  · rw [mv.factor]
    by_cases p : partsNat s.factor yQty yFactor = 0
    · have some : adds.toNat ≠ 0 := fun n => h (UInt64.toNat_inj.mp (by rw [z, added, p, n, Nat.zero_mul]))
      by_cases r : removes.toNat = 0
      · exact Nat.pos_of_ne_zero fun e => live some r (UInt64.toNat_inj.mp (by rw [e, z]))
      · refine pos xQty xFactor fun e => ?_
        rw [e, Nat.zero_div] at isHeld
        omega
    · exact pos yQty yFactor p

/-- A new position stands on one side, which holds it and is within the program's limits. -/
theorem new_side {t : Terms} {m : Book} {long short : UInt64} (one : long = 0 ∨ short = 0)
    (inL : long ≠ 0 → long.toNat ≤ m.long.contracts.toNat * PARTS.toNat ∧ 0 < m.long.factor.toNat)
    (inS : short ≠ 0 → short.toNat ≤ m.short.contracts.toNat * PARTS.toNat ∧ 0 < m.short.factor.toNat)
    (bL : m.long.contracts.toNat ≤ 10 ^ 13 ∧ m.long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23)
    (bS : m.short.contracts.toNat ≤ 10 ^ 13 ∧ m.short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) :
    (sideOf m long short).contracts.toNat ≤ 10 ^ 13 ∧
      (sideOf m long short).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 ∧
      Written (long + short) (sideOf m long short).factor ∧
      contractsNat (sideOf m long short) (long + short) (sideOf m long short).factor ≤
        (sideOf m long short).contracts.toNat := by
  have bounds : (sideOf m long short).contracts.toNat ≤ 10 ^ 13 ∧
      (sideOf m long short).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    simp only [sideOf, pick_eq]
    split
    · exact bS
    · exact bL
  have fits : (long + short).toNat ≤ (sideOf m long short).contracts.toNat * PARTS.toNat ∧
      (long + short ≠ 0 → 0 < (sideOf m long short).factor.toNat) := by
    by_cases l : long = 0
    · subst l
      by_cases r : short = 0
      · subst r
        rw [UInt64.add_zero]
        exact ⟨Nat.zero_le _, fun h => absurd rfl h⟩
      · simp only [sideOf, pick_eq, ite_true, ite_eq_right r, UInt64.zero_add]
        exact ⟨(inS r).1, fun _ => (inS r).2⟩
    · have r : short = 0 := one.resolve_left l
      simp only [sideOf, pick_eq, ite_eq_right l, r, UInt64.add_zero]
      exact ⟨(inL l).1, fun _ => (inL l).2⟩
  exact (side_after (t := t) (side := sideOf m long short) bounds fits.1 fits.2 fun _ => ⟨rfl, rfl⟩).1

/-- The market's count of positions: these two are taken off and counted again. -/
theorem count_works {n a b a' b' : UInt64} (few : (count a).toNat + (count b).toNat ≤ n.toNat)
    (most : n.toNat ≤ 2 ^ 62) :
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
  have h2 := add_works (a := n - (count a + count b)) (b := count a' + count b') (by omega)
  have s2 := add_toNat (a := n - (count a + count b)) (b := count a' + count b') (by omega)
  refine ⟨n - (count a + count b) + (count a' + count b'), ?_, by omega⟩
  simp only [recount, Scalar.eval_ok_bind]
  exact ⟨_, h1 _, h2 _⟩

/-- A side after a fill: a side without positions is whole again, and without any position no contract is open. -/
def closed (s : Side) (any holders : UInt64) : Side :=
  ⟨s.k, pick any s.contracts 0, pick holders s.factor FACTOR_ONE⟩

/-- The market after a fill, from its parts. -/
def booked (t : Terms) (s : Split) (slot : UInt64) (m : Book) (long short : Side) (pool : Pool)
    (holdersLong holdersShort openLegs : UInt64) (z : Money) : Book :=
  let change : UInt64 := if s.over + s.opens != 0 && t.feeBps != 0 then 1 else 0
  ⟨closed long (holdersLong ||| holdersShort) holdersLong, closed short (holdersLong ||| holdersShort) holdersShort,
    pool, holdersLong, holdersShort, openLegs, z.fees, pick change z.premium m.premium,
    pick change slot m.premiumSlot, pick change (pick (m.holdersLong ||| m.holdersShort)
      (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO)
      m.fundingOwed,
    pick change (pick (m.holdersLong ||| m.holdersShort) (m.premiumStood +
      pick (m.holdersLong ||| m.holdersShort)
        (Impl.Funding.owedAt t.premSpeed m.premium m.premiumSlot m.fundingOwed t.lastSlot slot) PREM_ZERO -
      m.fundingOwed) PREM_ZERO) m.premiumStood⟩

/-- A fill succeeds if each of its steps does. -/
theorem fill_of_parts {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position}
    {heldShort heldLong maxGap : UInt64}
    {pool : Pool} {x y : Impl.Settle.Trader} {debtA debtB : UInt64} {long short : Side}
    {sold bought covered shorted value nL nS openLegs : UInt64} {z : Money} {a' b' : Position}
    {freedA freedB : UInt64} (s : Split) (hs : split o.qty heldShort heldLong = s) (price : UInt64)
    (hp : pick o.price o.price t.mark = price)
    (h1 : (Impl.Settle.contractsDown m.short.factor a.short a.factor).eval = .ok heldShort)
    (h2 : (Impl.Settle.contractsDown m.long.factor b.long b.factor).eval = .ok heldLong)
    (c1 : decide (0 < o.qty) = true)
    (hg : (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok maxGap)
    (c2 : (decide (s.closes = o.qty) || !decide (maxGap < excess price t.mark + excess t.mark price)) = true)
    (c3 : (decide (s.opens = 0) || t.active) = true)
    (c5 : (decide (s.opens = 0) || (m.long.factor != 0 && m.short.factor != 0)) = true)
    (hb : (bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
      ⟨a.lock, a.long + a.short, a.factor, a.entryK, a.unpaid, 0, 0⟩
      ⟨b.lock, b.long + b.short, b.factor, b.entryK, b.unpaid, 0, 0⟩).eval = .ok (pool, x, y, debtA, debtB))
    (hl : (move m.long b.long b.factor heldLong (s.takenOff false) a.long a.factor (s.charged true)).eval =
      .ok (long, sold, bought))
    (hr : (move m.short a.short a.factor heldShort (s.takenOff true) b.short b.factor (s.charged false)).eval =
      .ok (short, covered, shorted))
    (hv : (mulDivCeil (Impl.Settle.greatest long.contracts short.contracts) t.mark POS_SCALE).eval = .ok value)
    (c4 : (decide (s.opens = 0) || (decide (Impl.Settle.greatest long.contracts short.contracts ≤ t.maxContracts) &&
      decide (Impl.Settle.greatest long.contracts short.contracts ≤ MAX_OI) &&
      decide (value ≤ MAX_MKT_NOTIONAL))) = true)
    (hm : (pay t s o.qty price (Impl.Settle.greatest long.contracts short.contracts) m.fees
        (Proofs.TradeFill.faded t slot m)).eval = .ok z)
    (hL : (recount m.holdersLong a.long b.long bought sold).eval = .ok nL)
    (hS : (recount m.holdersShort a.short b.short covered shorted).eval = .ok nS)
    (ho : (recount m.openLegs (a.long + a.short) (b.long + b.short) (bought + covered) (sold + shorted)).eval =
      .ok openLegs)
    (pa : (place t (booked t s slot m long short pool nL nS openLegs z) a.lock x.cash x.unpaid bought
      covered).eval = .ok (a', freedA))
    (pb : (place t (booked t s slot m long short pool nL nS openLegs z) b.lock y.cash y.unpaid sold
      shorted).eval = .ok (b', freedB)) :
    (fill t o slot m a b).eval = .ok (booked t s slot m long short pool nL nS openLegs z,
      (a', ⟨debtA, freedA, z.buyerGets, z.buyerPays, s.charged true != 0 ||
        (decide (maxGap < excess price t.mark + excess t.mark price) && decide (z.buyerGets < z.buyerPays))⟩),
      (b', ⟨debtB, freedB, z.sellerGets, z.sellerPays, s.charged false != 0 ||
        (decide (maxGap < excess price t.mark + excess t.mark price) && decide (z.sellerGets < z.sellerPays))⟩)) := by
  subst hs hp
  simp only [fill, near_eq, dear_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require]
  exact ⟨_, h1, _, h2, (), c1, _, hg, (), c2, (), c3, (), c5, _, hb, _, hl, _, hr, _, hv, (), c4, _, hm, _, hL, _, hS,
    _, ho, _, pa, _, pb, rfl⟩

end Percolator.Core.Proofs.TradeAffords
