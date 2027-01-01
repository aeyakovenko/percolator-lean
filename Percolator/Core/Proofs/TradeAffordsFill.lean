import Percolator.Core.Proofs.TradeAffordsParts

/-! # The fill runs for an order that the market allows

`fill_works`: the calculation succeeds, and the margins of the new positions are at most those of the new sizes. -/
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

/-- Both sides of the market can move for this order, and what they look like afterwards. -/
structure SidesRun (t : Terms) (o : Order) (m : Book) (a b : Position) (s : Split) (heldShort heldLong : UInt64)
    (long short : Side) (sold bought covered shorted worst : UInt64) : Prop where
  parts : split o.qty heldShort heldLong = s
  whole : s.closes.toNat + s.over.toNat + s.opens.toNat = o.qty.toNat
  downS : (Impl.Settle.contractsDown m.short.factor a.short a.factor).eval = .ok heldShort
  downL : (Impl.Settle.contractsDown m.long.factor b.long b.factor).eval = .ok heldLong
  longs : (move m.long b.long b.factor heldLong (s.takenOff false) a.long a.factor (s.charged true)).eval =
    .ok (long, sold, bought)
  shorts : (move m.short a.short a.factor heldShort (s.takenOff true) b.short b.factor (s.charged false)).eval =
    .ok (short, covered, shorted)
  value : (mulDivCeil (Impl.Settle.greatest long.contracts short.contracts) t.mark POS_SCALE).eval = .ok worst
  limit : (decide (s.opens = 0) || (decide (Impl.Settle.greatest long.contracts short.contracts ≤ t.maxContracts) &&
      decide (Impl.Settle.greatest long.contracts short.contracts ≤ MAX_OI) &&
      decide (worst ≤ MAX_MKT_NOTIONAL))) = true
  small : (long.contracts.toNat ≤ 10 ^ 13 ∧ long.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) ∧
    short.contracts.toNat ≤ 10 ^ 13 ∧ short.contracts.toNat * t.mark.toNat ≤ 10 ^ 23
  charged : (s.charged true).toNat ≤ long.contracts.toNat ∧ (s.charged false).toNat ≤ short.contracts.toNat
  oneA : bought = 0 ∨ covered = 0
  oneB : sold = 0 ∨ shorted = 0
  onLong : sold.toNat + bought.toNat ≤ long.contracts.toNat * PARTS.toNat ∧
    (sold ≠ 0 → 0 < long.factor.toNat) ∧ (bought ≠ 0 → 0 < long.factor.toNat)
  onShort : covered.toNat + shorted.toNat ≤ short.contracts.toNat * PARTS.toNat ∧
    (covered ≠ 0 → 0 < short.factor.toNat) ∧ (shorted ≠ 0 → 0 < short.factor.toNat)

theorem sides_run {t : Terms} {o : Order} {m : Book} {a b : Position} (limits : InLimits t m)
    (ok : Allowed t o m a b) : ∃ heldShort heldLong long short sold bought covered shorted value,
      SidesRun t o m a b (splitOf o m a b) heldShort heldLong long short sold bought covered shorted value := by
  obtain ⟨-, -, -, -, ⟨l3, l4⟩, ⟨s3, s4⟩⟩ := limits
  -- `omega` splits on every "or" that it sees, so those stay inside `ok` until they are used
  have some := ok.some
  have z : (0 : UInt64).toNat = 0 := rfl
  have e6 : POS_SCALE.toNat = 1000000 := rfl
  have eOI : MAX_OI.toNat = 10 ^ 13 := rfl
  have w := ok.sound.within
  -- what both hold, in contracts
  have down {s : Side} {q f : UInt64} (fit : Within s q f) (oi : s.contracts.toNat ≤ 10 ^ 13) :
      ∃ held, (Impl.Settle.contractsDown s.factor q f).eval = .ok held ∧ held.toNat = heldOf s q f := by
    have eP : PARTS.toNat = 1000000 := rfl
    have g := greatest_toNat f 1
    have o1 : (1 : UInt64).toNat = 1 := rfl
    have le : q.toNat * s.factor.toNat / (Impl.Settle.greatest f 1).toNat ≤ s.contracts.toNat * PARTS.toNat := by
      rcases fit with rfl | ⟨pos, fit⟩
      · simp
      · rw [g, o1, show max f.toNat 1 = f.toNat by omega]
        refine Nat.div_le_of_le_mul ?_
        rw [Nat.mul_left_comm]
        exact fit
    obtain ⟨parts, h⟩ := floor_works (a := q) (b := s.factor) (d := Impl.Settle.greatest f 1) (by omega)
      (by rw [eP] at le; omega)
    have e : (Impl.Settle.contractsDown s.factor q f).eval = .ok (parts / PARTS) := by
      simp only [Impl.Settle.contractsDown, Impl.Settle.partsAt, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
      exact ⟨parts, h, rfl⟩
    exact ⟨_, e, contractsDown_ok fit.written e⟩
  obtain ⟨heldShort, h1, eS⟩ := down w.2.1 s3
  obtain ⟨heldLong, h2, eL⟩ := down w.2.2.1 l3
  have fewS := move_few w.2.1 h1
  have fewL := move_few w.2.2.1 h2
  have parts_ : splitOf o m a b = split o.qty heldShort heldLong := by
    unfold splitOf
    rw [← eS, ← eL, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  -- the parts of the order
  have whole := (split_ok o.qty heldShort heldLong).2.2
  have closes := (split_ok o.qty heldShort heldLong).1
  have tk := takenOff_ok o.qty heldShort heldLong
  have tB := tk true
  have tS := tk false
  dsimp only at tB tS closes
  simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at tB tS
  have live_ := ok.live
  have room_ := ok.room
  rw [parts_] at live_ room_ ⊢
  generalize parts : split o.qty heldShort heldLong = s at *
  obtain ⟨qB, leB, allB, idB⟩ := tB
  obtain ⟨qS, leS, allS, idS⟩ := tS
  have leB' := leB
  have leS' := leS
  rw [UInt64.le_iff_toNat_le] at leB leS
  -- contracts on the two sides afterwards
  have after : m.long.contracts.toNat - (s.takenOff false).toNat + (s.charged true).toNat =
        m.long.contracts.toNat + s.opens.toNat - s.closes.toNat ∧
      m.short.contracts.toNat - (s.takenOff true).toNat + (s.charged false).toNat =
        m.short.contracts.toNat + s.opens.toNat - s.closes.toNat := by
    omega
  have clL : s.closes.toNat ≤ m.long.contracts.toNat := by omega
  have clS : s.closes.toNat ≤ m.short.contracts.toNat := by omega
  obtain ⟨nL, vL, rL⟩ := room_after (t := t) (opens := s.opens) (closes := s.closes) l3 l4 clL
    (room_.imp_right fun r => r _ List.mem_cons_self)
  obtain ⟨nS, vS, rS⟩ := room_after (t := t) (opens := s.opens) (closes := s.closes) s3 s4 clS
    (room_.imp_right fun r => r _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- the sides
  obtain ⟨long', sold, bought, h4⟩ := move_runs (adds := s.charged true) l3 w.2.2.1 w.1 h2 leS'
    (by have := ok.longs; omega) (by rw [after.1]; exact nL)
  obtain ⟨short', covered, shorted, h5⟩ := move_runs (adds := s.charged false) s3 w.2.1 w.2.2.2 h1 leB' ok.shorts
    (by rw [after.2]; exact nS)
  have mL := TradeSides.move_ok (by omega) h4
  have mS := TradeSides.move_ok (by omega) h5
  have nL' : long'.contracts.toNat = m.long.contracts.toNat + s.opens.toNat - s.closes.toNat := by
    have := mL.contracts
    omega
  have nS' : short'.contracts.toNat = m.short.contracts.toNat + s.opens.toNat - s.closes.toNat := by
    have := mS.contracts
    omega
  have gC := greatest_toNat long'.contracts short'.contracts
  obtain ⟨value, h6⟩ := ceil_works (a := Impl.Settle.greatest long'.contracts short'.contracts) (b := t.mark)
    (d := POS_SCALE) (by decide) (by
      have : max long'.contracts.toNat short'.contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
        rcases Nat.le_total long'.contracts.toNat short'.contracts.toNat with h | h
        · rw [Nat.max_eq_right h, nS']; exact vS
        · rw [Nat.max_eq_left h, nL']; exact vL
      rw [gC, e6]
      simp only [Proofs.Settle.ceilDiv_eq]
      omega)
  have limit := limits_pass (t := t) (opens := s.opens) nL' nS' rL rS nL nS h6
  have isL : heldLong.toNat = partsNat m.long.factor b.long b.factor / PARTS.toNat := by
    rw [eL, TradeEffects.heldOf_parts m.long w.2.2.1.written]
  have isS : heldShort.toNat = partsNat m.short.factor a.short a.factor / PARTS.toNat := by
    rw [eS, TradeEffects.heldOf_parts m.short w.2.1.written]
  -- nobody adds to a side that is put out
  have putOut {u off : UInt64} {f : UInt64} (add : u.toNat ≠ 0) (none_ : off.toNat = 0)
      (opened : u.toNat + s.closes.toNat = off.toNat + s.opens.toNat) (alive : s.opens = 0 ∨ f ≠ 0) : f ≠ 0 := by
    refine alive.resolve_left fun n => ?_
    rw [n, z] at opened
    omega
  have onLong := after_move mL isL leS' (by have := ok.longs; omega)
    (fun add none_ => putOut add none_ idB (live_.imp_right (·.1)))
  have onShort := after_move mS isS leB' ok.shorts (fun add none_ => putOut add none_ idS (live_.imp_right (·.2)))
  -- who adds has closed everything first, so nobody is on both sides
  have none_ {s' s'' : Side} {xq xf held removes yq yf x y : UInt64}
      (mv : Moved s' s'' xq xf held removes yq yf 0 x y) (nothing : partsNat s'.factor yq yf = 0) : y = 0 :=
    UInt64.toNat_inj.mp (by rw [mv.added, nothing, z, Nat.zero_mul])
  have empty (s' : Side) (f : UInt64) : partsNat s'.factor 0 f = 0 := by
    unfold partsNat
    rw [z, Nat.zero_mul, Nat.zero_div]
  have oneA : bought = 0 ∨ covered = 0 := by
    by_cases c : s.charged true = 0
    · rw [c] at mL
      rcases ok.sound.oneSide.1 with h | h
      · exact .inl (none_ mL (h ▸ empty ..))
      · refine .inr (UInt64.toNat_inj.mp (show _ = 0 from ?_))
        by_cases all : s.takenOff true = heldShort
        · rw [mS.all all, z]
        · have := mS.rest all
          rw [h, empty] at this
          omega
    · exact .inr (mS.all (allB c))
  have oneB : sold = 0 ∨ shorted = 0 := by
    by_cases c : s.charged false = 0
    · rw [c] at mS
      rcases ok.sound.oneSide.2 with h | h
      · refine .inl (UInt64.toNat_inj.mp (show _ = 0 from ?_))
        by_cases all : s.takenOff false = heldLong
        · rw [mL.all all, z]
        · have := mL.rest all
          rw [h, empty] at this
          omega
      · exact .inr (none_ mS (h ▸ empty ..))
    · exact .inl (mL.all (allS c))
  exact ⟨heldShort, heldLong, long', short', sold, bought, covered, shorted, value, parts, whole, h1, h2, h4, h5, h6,
    limit, ⟨⟨nL' ▸ nL, nL' ▸ vL⟩, nS' ▸ nS, nS' ▸ vS⟩, ⟨by omega, by omega⟩, oneA, oneB, onLong, onShort⟩

/-- The fill runs, whatever the margins of the new positions are. -/
theorem fill_runs {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (limits : InLimits t m)
    (ok : Allowed t o m a b) (sums : Sums t o m a b) (lossA lossB : Nat)
    (hA : lossA = lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a))
    (hB : lossB = lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b))
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + a.lock.toNat + (lossA - a.lock.toNat) + b.lock.toNat +
      (lossB - b.lock.toNat) < 2 ^ 64)
    (buyer : (costA t o m a b).toNat < 2 ^ 64) (seller : (costB t o m a b).toNat < 2 ^ 64)
    (small : gap t o.qty (pick o.price o.price t.mark) < 2 ^ 64) :
    ∃ (m' : Book) (a' : Position) (ta : Tally) (b' : Position) (tb : Tally),
      (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
      After (pick a.long m.long.k m.short.k) m.pool a a' ta
        a'.mm.toNat a'.im.toNat (costA t o m a b)
        ((splitOf o m a b).charged true != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costA t o m a b))) ∧
      After (pick b.long m.long.k m.short.k) m.pool b b' tb
        b'.mm.toNat b'.im.toNat (costB t o m a b)
        ((splitOf o m a b).charged false != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costB t o m a b))) ∧
      -- what one gets for the price
      ta.gets.toNat = (-priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      tb.gets.toNat = (priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      -- no money appears from nowhere
      ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.crossMarginBuffer.toNat +
        m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨heldShort, heldLong, long', short', sold, bought, covered, shorted, value, r⟩ := sides_run limits ok
  obtain ⟨bps, order, minimum, mark, -, -⟩ := limits
  have some := ok.some
  have fees := sums.fees
  have near := ok.near
  have active := ok.active
  have live := ok.live
  have z : (0 : UInt64).toNat = 0 := rfl
  unfold costA costB at *
  generalize splitOf o m a b = s at *
  -- booking
  have money' := money
  rw [hA, hB] at money'
  have written := ok.sound.written
  obtain ⟨pool, x, y, debtA, debtB, h3, dA, dB, kept, lA, lB⟩ := bookBoth_works (t := t)
    (kA := pick a.long m.long.k m.short.k) (kB := pick b.long m.long.k m.short.k) (p := m.pool) (a := asTrader a)
    (b := asTrader b) bps.2.2 sums.owed written.1 written.2 money'
  dsimp only [asTrader] at kept dA dB lA lB
  -- the money
  obtain ⟨money'', h7, gB, gS⟩ := pay_all_works (t := t) (s := s) (qty := o.qty) (price := pick o.price o.price t.mark)
    (contracts := Impl.Settle.greatest long'.contracts short'.contracts) (fees := m.fees)
    (premium := Proofs.TradeFill.faded t slot m) sums.feeBps
    (Nat.le_trans (Nat.mul_le_mul_right _ r.charged.1) r.small.1.2)
    (Nat.le_trans (Nat.mul_le_mul_right _ r.charged.2) r.small.2.2)
    (parts_fit buyer (by omega)) (parts_fit seller (by omega)) small fees
  have paid := pay_ok r.whole h7
  -- the counts
  have count0 (u : UInt64) (h : u ≠ 0) : (count u).toNat = 1 := by
    unfold count
    rw [ite_eq_right h]
    rfl
  obtain ⟨nL, h8, e8⟩ := count_works (a' := bought) (b' := sold) sums.longs.1 sums.longs.2
  obtain ⟨nS, h9, e9⟩ := count_works (a' := covered) (b' := shorted) sums.shorts.1 sums.shorts.2
  obtain ⟨openCount, h10, -⟩ := count_works (a' := bought + covered) (b' := sold + shorted) sums.legs.1 sums.legs.2
  -- a side on which somebody has something stays as `move` left it
  have some_ (n k u v u' v' : UInt64) (e : n.toNat + (count u).toNat + (count v).toNat =
      k.toNat + (count u').toNat + (count v').toNat) (few : (count u).toNat + (count v).toNat ≤ k.toNat)
      (h : u' ≠ 0 ∨ v' ≠ 0) : n ≠ 0 := fun c => by
    rw [c, z] at e
    rcases h with h | h <;> have := count0 _ h <;> omega
  have keptSide (side : Side) (n u : UInt64) (some : u ≠ 0 → n ≠ 0) (any : n ≠ 0 → nL ||| nS ≠ 0) (h : u ≠ 0) :
      closed side (nL ||| nS) n = side := by
    unfold closed
    rw [pick_eq, pick_eq, ite_eq_right (any (some h)), ite_eq_right (some h)]
  have kBought : bought ≠ 0 → closed long' (nL ||| nS) nL = long' := keptSide long' nL bought
    (fun h => some_ nL m.holdersLong a.long b.long bought sold e8 sums.longs.1 (.inl h))
    (fun h e => h (UInt64.or_eq_zero_iff.mp e).1)
  have kSold : sold ≠ 0 → closed long' (nL ||| nS) nL = long' := keptSide long' nL sold
    (fun h => some_ nL m.holdersLong a.long b.long bought sold e8 sums.longs.1 (.inr h))
    (fun h e => h (UInt64.or_eq_zero_iff.mp e).1)
  have kCovered : covered ≠ 0 → closed short' (nL ||| nS) nS = short' := keptSide short' nS covered
    (fun h => some_ nS m.holdersShort a.short b.short covered shorted e9 sums.shorts.1 (.inl h))
    (fun h e => h (UInt64.or_eq_zero_iff.mp e).2)
  have kShorted : shorted ≠ 0 → closed short' (nL ||| nS) nS = short' := keptSide short' nS shorted
    (fun h => some_ nS m.holdersShort a.short b.short covered shorted e9 sums.shorts.1 (.inr h))
    (fun h e => h (UInt64.or_eq_zero_iff.mp e).2)
  -- the two new positions
  let m' : Book := booked t s slot m long' short' pool nL nS openCount money''
  have bounds (side : Side) (n : UInt64)
      (h : side.contracts.toNat ≤ 10 ^ 13 ∧ side.contracts.toNat * t.mark.toNat ≤ 10 ^ 23) :
      (closed side (nL ||| nS) n).contracts.toNat ≤ 10 ^ 13 ∧
        (closed side (nL ||| nS) n).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := by
    unfold closed
    dsimp only
    rw [pick_eq]
    split
    · rw [z, Nat.zero_mul]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact h
  have holds {side : Side} {u n : UInt64} (kept : u ≠ 0 → closed side (nL ||| nS) n = side)
      (fits : u.toNat ≤ side.contracts.toNat * PARTS.toNat) (pos : u ≠ 0 → 0 < side.factor.toNat) (h : u ≠ 0) :
      u.toNat ≤ (closed side (nL ||| nS) n).contracts.toNat * PARTS.toNat ∧
        0 < (closed side (nL ||| nS) n).factor.toNat := by
    rw [kept h]
    exact ⟨fits, pos h⟩
  have oL := r.onLong
  have oS := r.onShort
  have sdA := new_side (t := t) (m := m') (long := bought) (short := covered) r.oneA
    (holds kBought (by have := oL.1; omega) oL.2.2) (holds kCovered (by have := oS.1; omega) oS.2.1)
    (bounds long' nL r.small.1) (bounds short' nS r.small.2)
  have sdB := new_side (t := t) (m := m') (long := sold) (short := shorted) r.oneB
    (holds kSold (by have := oL.1; omega) oL.2.1) (holds kShorted (by have := oS.1; omega) oS.2.2)
    (bounds long' nL r.small.1) (bounds short' nS r.small.2)
  obtain ⟨a', freedA, h11, pA, mA, iA⟩ := place_works (t := t) (m := m') (lock := a.lock) (money := x.cash)
    (unpaid := x.unpaid) (long := bought) (short := covered) ⟨bps.1, bps.2.1⟩ minimum sdA
  obtain ⟨b', freedB, h12, pB, mB, iB⟩ := place_works (t := t) (m := m') (lock := b.lock) (money := y.cash)
    (unpaid := y.unpaid) (long := sold) (short := shorted) ⟨bps.1, bps.2.1⟩ minimum sdB
  have lockA := pA.lock
  have lockB := pB.lock
  have qa5 := pA.freed
  have qb5 := pB.freed
  obtain ⟨maxGap, h13, eG⟩ : ∃ g, (bpsFloor t.mark (t.imBps - t.mmBps)).eval = .ok g ∧
      g.toNat = t.mark.toNat * (t.imBps - t.mmBps).toNat / BPS_DEN.toNat := by
    have le := UInt64.le_iff_toNat_le.mp order
    have d := sub_toNat le
    obtain ⟨g, h⟩ := floor_works (a := t.mark) (b := t.imBps - t.mmBps) (d := LeanSVM.Verify.BPS_SCALE)
      (by decide) (by
        have := Nat.mul_le_mul mark (show (t.imBps - t.mmBps).toNat ≤ 10000 by omega)
        rw [scale, show BPS_DEN.toNat = 10000 from rfl]
        omega)
    exact ⟨g, h, (bpsFloor_exact h).2.1⟩
  have far : decide (maxGap < excess (pick o.price o.price t.mark) t.mark +
      excess t.mark (pick o.price o.price t.mark)) = decide (Far t (pick o.price o.price t.mark)) := by
    refine decide_eq_decide.mpr ?_
    rw [UInt64.lt_iff_toNat_lt, gap_eq, eG]
    rfl
  have pays (gets pays : UInt64) (c : Int) (e : (pays.toNat : Int) - gets.toNat = c) :
      decide (gets < pays) = decide (0 < c) :=
    decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt]; omega)
  have needA := pays _ _ _ paid.buyer
  have needB := pays _ _ _ paid.seller
  have c2 : (decide (s.closes = o.qty) || !decide (maxGap < excess (pick o.price o.price t.mark) t.mark +
      excess t.mark (pick o.price o.price t.mark))) = true := by
    rcases near with h | h
    · rw [decide_eq_true h, Bool.true_or]
    · rw [far, decide_eq_false (show ¬ Far t (pick o.price o.price t.mark) from Nat.not_lt.mpr h), Bool.not_false,
        Bool.or_true]
  have c3 : (decide (s.opens = 0) || t.active) = true := by
    rcases active with h | h
    · rw [decide_eq_true h, Bool.true_or]
    · rw [h, Bool.or_true]
  have c5 : (decide (s.opens = 0) || (m.long.factor != 0 && m.short.factor != 0)) = true := by
    rcases live with h | ⟨h, k⟩
    · rw [decide_eq_true h, Bool.true_or]
    · simp [h, k]
  have ran := fill_of_parts s r.parts _ rfl r.downS r.downL (decide_eq_true some) h13 c2 c3 c5 h3 r.longs r.shorts
    r.value r.limit h7 h8 h9 h10 h11 h12
  rw [far, needA, needB] at ran
  have paidA := paid.buyer
  have paidB := paid.seller
  -- the sums below need only the money
  clear r paid kBought kSold kCovered kShorted some_ keptSide holds oL oS sdA sdB bounds count0 e8 e9 needA needB far
  refine ⟨_, a', _, b', _, ran, ?_, ?_, gB, gS, ?_⟩
  · refine ⟨⟨Nat.le_refl _, mA⟩, ⟨Nat.le_refl _, iA⟩, ⟨by omega, by omega⟩, dA, ?_, paidA, rfl⟩
    dsimp only [asTrader]
    omega
  · refine ⟨⟨Nat.le_refl _, mB⟩, ⟨Nat.le_refl _, iB⟩, ⟨by omega, by omega⟩, dB, ?_, paidB, rfl⟩
    dsimp only [asTrader]
    omega
  · dsimp only
    omega

/-- **The fill works** if the market allows it, all money fits, and whoever pays the price difference can hold it. -/
theorem fill_works {t : Terms} {o : Order} {slot : UInt64} {m : Book} {a b : Position} (limits : InLimits t m)
    (ok : Allowed t o m a b) (sums : Sums t o m a b) (lossA lossB : Nat)
    (hA : lossA = lossOf (pick a.long m.long.k m.short.k) m.pool (asTrader a))
    (hB : lossB = lossOf (pick b.long m.long.k m.short.k) m.pool (asTrader b))
    (money : m.pool.crossMarginBuffer.toNat + m.pool.cash.toNat + a.lock.toNat + (lossA - a.lock.toNat) + b.lock.toNat +
      (lossB - b.lock.toNat) < 2 ^ 64)
    (buyer : (costA t o m a b).toNat < 2 ^ 64) (seller : (costB t o m a b).toNat < 2 ^ 64)
    (small : gap t o.qty (pick o.price o.price t.mark) < 2 ^ 64) :
    ∃ (m' : Book) (a' : Position) (ta : Tally) (b' : Position) (tb : Tally),
      (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb)) ∧
      After (pick a.long m.long.k m.short.k) m.pool a a' ta
        (askedMargin t (sizeA o m a) t.mmBps) (askedMargin t (sizeA o m a) t.imBps) (costA t o m a b)
        ((splitOf o m a b).charged true != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costA t o m a b))) ∧
      After (pick b.long m.long.k m.short.k) m.pool b b' tb
        (askedMargin t (sizeB o m b) t.mmBps) (askedMargin t (sizeB o m b) t.imBps) (costB t o m a b)
        ((splitOf o m a b).charged false != 0 ||
          (decide (Far t (pick o.price o.price t.mark)) && decide (0 < costB t o m a b))) ∧
      -- what one gets for the price
      ta.gets.toNat = (-priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      tb.gets.toNat = (priceDiff t o.qty (pick o.price o.price t.mark)).toNat ∧
      -- no money appears from nowhere
      ta.freed.toNat + a'.lock.toNat + tb.freed.toNat + b'.lock.toNat ≤ m.pool.crossMarginBuffer.toNat +
        m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat + tb.debt.toNat := by
  obtain ⟨m', a', ta, b', tb, ran, A, B, rest⟩ := fill_runs limits ok sums lossA lossB hA hB money buyer seller small
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := fill_margins ran ok.sound
  exact ⟨m', a', ta, b', tb, ran, { A with mm := ⟨a1, A.mm.2⟩, im := ⟨a2, A.im.2⟩ },
    { B with mm := ⟨b1, B.mm.2⟩, im := ⟨b2, B.im.2⟩ }, rest⟩

end Percolator.Core.Proofs.TradeAffords
