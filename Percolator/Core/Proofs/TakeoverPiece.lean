import Percolator.Core.Proofs.TakeoverHelps
import Percolator.Core.Proofs.TradeReduces

/-! # What an accepted piece does to the position that is taken over -/
namespace Percolator.Core.Proofs.TakeoverPiece

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side contractsDown)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Takeover Percolator.Core.Proofs.TakeoverHelps
open Percolator.Core.Proofs.TradeSides (partsNat)
open Percolator.Core.Proofs.TradeWorks (Within)

/-- `taken` in plain words. -/
theorem taken_ok {held asks need smallest qty : UInt64} (h : (taken held asks need smallest).eval = .ok qty) :
    qty.toNat = min asks.toNat need.toNat ∧
      (qty = need ∨ (smallest.toNat ≤ qty.toNat ∧ smallest.toNat ≤ (held - qty).toNat / 2)) := by
  simp only [taken, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at h
  obtain ⟨_, ok, rfl⟩ := h
  refine ⟨least_toNat _ _, ?_⟩
  · simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_div,
      show (2 : UInt64).toNat = 2 from rfl] using ok

/-- `needed` in plain words: everything, or at least enough and the smallest piece, and more than that is left. -/
theorem needed_ok {t : Terms} {feeBps held short smallest need : UInt64} {s : Side}
    (h : (needed t feeBps s held short smallest).eval = .ok need) : need = held ∨
      ∃ enough, (enoughFor t feeBps s short).eval = .ok enough ∧ enough.toNat ≤ need.toNat ∧
        smallest.toNat ≤ need.toNat ∧ smallest.toNat + need.toNat < held.toNat := by
  simp only [needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨enough, h1, rfl⟩ := h
  split
  · exact .inl rfl
  · rename_i more
    rw [UInt64.le_iff_toNat_le, excess_toNat] at more
    have := greatest_toNat smallest enough
    exact .inr ⟨enough, h1, by omega, by omega, by omega⟩

/-- The whole contracts of a position fit into a side that holds it. -/
theorem held_le {s : Side} {qty factor held : UInt64} (fit : Within s qty factor)
    (h : (contractsDown s.factor qty factor).eval = .ok held) : held.toNat ≤ s.contracts.toNat := by
  rw [contractsDown_ok fit.written h]
  rcases fit with rfl | ⟨pos, fit⟩
  · change 0 * _ / _ ≤ _
    rw [Nat.zero_mul, Nat.zero_div]
    exact Nat.zero_le _
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_comm (factor.toNat * PARTS.toNat)]
  exact fit

/-- A position without size has no contracts. -/
theorem held_zero {side factor held : UInt64} (h : (contractsDown side 0 factor).eval = .ok held) : held = 0 := by
  refine UInt64.toNat_inj.mp ?_
  rw [contractsDown_ok (.inl rfl) h]
  change 0 * _ / _ = 0
  rw [Nat.zero_mul, Nat.zero_div]

/-- **What an accepted piece does.** `s` is the side before and `s'` after; `mm` is the margin before. `x` is what is
    written for the position that is left. -/
theorem piece_ok {t : Terms} {feeBps held size asks lock mm smallest need qty fee : UInt64}
    {xQty xFactor yQty yFactor adds x y : UInt64} {s s' : Side}
    (written : Written xQty xFactor) (hHeld : (contractsDown s.factor xQty xFactor).eval = .ok held)
    (hContracts : held.toNat ≤ s.contracts.toNat) (few : held.toNat ≤ 10 ^ 13)
    (mark : 0 < t.mark.toNat ∧ t.mark.toNat ≤ 10 ^ 12) (bps : t.mmBps.toNat ≤ 10 ^ 4)
    (hmm : mm.toNat = marginNat t.toTerms s xQty xFactor t.mmBps) (short : lock.toNat < mm.toNat)
    (h1 : (smallestPiece t feeBps s).eval = .ok smallest)
    (h2 : (needed t feeBps s held (mm - lock) smallest).eval = .ok need)
    (h3 : (taken held asks need smallest).eval = .ok qty)
    (hSize : held.toNat ≤ size.toNat) (h4 : (feeFor t feeBps size lock qty).eval = .ok fee)
    (h5 : (move s xQty xFactor held qty yQty yFactor adds).eval = .ok (s', x, y)) :
    qty ≤ held ∧ fee.toNat ≤ lock.toNat ∧ ((qty = held ∧ x = 0) ∨ (x ≠ 0 ∧ s'.factor = s.factor ∧
      marginNat t.toTerms s' x s'.factor t.mmBps + fee.toNat < mm.toNat ∧
        (qty = need → marginNat t.toTerms s' x s'.factor t.mmBps + fee.toNat ≤ lock.toNat))) := by
  obtain ⟨a1, a2⟩ := taken_ok h3
  have b := needed_ok h2
  have le : qty ≤ held := by
    rw [UInt64.le_iff_toNat_le]
    rcases b with rfl | ⟨_, -, -, -, b⟩ <;> omega
  have le' := UInt64.le_iff_toNat_le.mp le
  have m := TradeSides.move_ok (Nat.le_trans le' hContracts) h5
  obtain ⟨pos, u2⟩ := feeFor_ok h4
  -- the fee fits in the lock
  have feeFits : fee.toNat ≤ lock.toNat := by
    have : lock.toNat * qty.toNat / size.toNat ≤ lock.toNat :=
      Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm size.toNat]
        exact Nat.mul_le_mul_left _ (Nat.le_trans le' hSize))
    omega
  refine ⟨le, feeFits, ?_⟩
  by_cases whole : qty = held
  · exact .inl ⟨whole, m.all whole⟩
  right
  have less : qty.toNat < held.toNat := Nat.lt_of_le_of_ne le' fun e => whole (UInt64.toNat_inj.mp e)
  have left_ := sub_toNat le
  -- neither the piece nor the rest is too small
  have parts : smallest.toNat ≤ qty.toNat ∧ (1 ≤ smallest.toNat → smallest.toNat + qty.toNat < held.toNat) := by
    rcases a2 with e | ⟨p1, p2⟩
    · subst e
      rcases b with e | ⟨_, -, -, b1, b2⟩
      · exact absurd e whole
      · exact ⟨b1, fun _ => b2⟩
    · exact ⟨p1, fun _ => by omega⟩
  have small := smallestPiece_ok mark.1 mark.2 h1 (by omega)
  have rest := parts.2 small.some
  have six : PARTS.toNat = 10 ^ 6 := rfl
  have million : 0 < 10 ^ 6 := by decide
  have isHeld := contractsDown_ok written hHeld
  rw [six] at isHeld
  have kept := m.rest whole
  rw [six] at kept
  -- the position has a size, and its side a factor
  have sized : xQty ≠ 0 := fun e => by
    have z : (0 : UInt64).toNat = 0 := rfl
    rw [e, z, Nat.zero_mul, Nat.zero_div] at isHeld
    omega
  have positive : 0 < xFactor.toNat := written.resolve_left sized
  have side : 0 < s.factor.toNat := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.mul_zero, Nat.zero_div] at isHeld
    omega
  have isParts : partsNat s.factor xQty xFactor = xQty.toNat * s.factor.toNat / xFactor.toNat := by
    unfold partsNat
    rw [Nat.max_eq_left (show 1 ≤ xFactor.toNat by omega)]
  have whole_ : held.toNat = partsNat s.factor xQty xFactor / 10 ^ 6 := by
    rw [isHeld, isParts, Nat.div_div_eq_div_mul]
  have under : held.toNat * 10 ^ 6 ≤ partsNat s.factor xQty xFactor := by
    rw [whole_]
    exact Nat.div_mul_le_self _ _
  have some : x ≠ 0 := fun e => by
    have z : (0 : UInt64).toNat = 0 := rfl
    rw [e, z] at kept
    omega
  have left1 : (held.toNat - qty.toNat) * 10 ^ 6 ≤ x.toNat := by
    rw [Nat.sub_mul]
    omega
  have counted : held.toNat - qty.toNat ≤ contractsNat s' x s'.factor := by
    unfold contractsNat
    rw [m.factor, six]
    have d : 0 < s.factor.toNat * 10 ^ 6 := Nat.mul_pos side million
    have up := (ceil_bounds (x.toNat * s.factor.toNat) d).1
    have low := Nat.mul_le_mul_right s.factor.toNat left1
    refine Nat.le_of_mul_le_mul_right (c := s.factor.toNat * 10 ^ 6) (Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans low up)) d
    ac_rfl
  have most_ : contractsNat s xQty xFactor ≤ held.toNat + 1 := by
    unfold contractsNat
    rw [six]
    have d : 0 < xFactor.toNat * 10 ^ 6 := Nat.mul_pos positive million
    refine ceil_le d ?_
    have a := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (xQty.toNat * s.factor.toNat / xFactor.toNat)) positive
    have b : xQty.toNat * s.factor.toNat / xFactor.toNat < (held.toNat + 1) * 10 ^ 6 := by
      rw [← isParts, whole_]
      exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) million
    have c := Nat.mul_le_mul_right xFactor.toNat (show
      xQty.toNat * s.factor.toNat / xFactor.toNat + 1 ≤ (held.toNat + 1) * 10 ^ 6 by omega)
    refine Nat.le_trans (Nat.le_of_lt a) (Nat.le_trans c (Nat.le_of_eq ?_))
    ac_rfl
  have few_ := contracts_left m written whole
  have byValue := small.byValue (contractsNat s' x s'.factor) (by omega) (by omega)
  have hFee : fee.toNat ≤ valueFee t.mark.toNat feeBps.toNat qty.toNat := by
    unfold valueFee
    omega
  refine ⟨some, m.factor, ?_, ?_⟩
  · rw [hmm]
    have := piece_helps (short := 0) m written bps (Nat.le_of_lt small.more) whole some sized
      (by rw [Nat.zero_add]; exact small.helps _ parts.1 (by omega)) byValue hFee
    omega
  · intro e
    subst e
    rcases b with e | ⟨enough, b0, b1, -, -⟩
    · exact absurd e whole
    · have := piece_helps m written bps (Nat.le_of_lt small.more) whole some sized
        (enoughFor_ok mark.1 mark.2 small.more b0 b1 (by omega)) byValue hFee
      rw [← hmm, sub_toNat (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt short))] at this
      omega

/-! ### The takeover itself -/

open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fillTaker fill pick topUp recount count)
open Percolator.Core.Impl.TradeMoney (split Split)
open Percolator.Core.Proofs.TradeMoney (split_ok)
open Percolator.Core.Proofs.TradeFill (sideOf Placed fill_ok fillTaker_eq pick_eq)
open Percolator.Core.Proofs.TradeReduces (asTrader)

/-- If one of the two holds the quantity and the other nothing, all of it is handed over. -/
theorem split_over {qty short long : UInt64} (some : 0 < qty)
    (h : (short = 0 ∧ qty ≤ long) ∨ (long = 0 ∧ qty ≤ short)) : let s := split qty short long
    let buyer := decide (short = 0)
    s.takenOff (!buyer) = qty ∧ s.charged buyer = qty ∧ s.takenOff buyer = 0 ∧ s.charged (!buyer) = 0 ∧
      s.opens = 0 := by
  obtain ⟨c, o, w⟩ := split_ok qty short long
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [UInt64.lt_iff_toNat_lt, z] at some
  simp only [UInt64.le_iff_toNat_le] at h
  dsimp only at c o w ⊢
  have e : (split qty short long).buyerTakes = decide (short = 0) := by
    change decide ((split qty short long).closes < long) = _
    rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, c]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [z]
      exact ⟨fun _ => rfl, fun _ => by omega⟩
    · rw [z]
      refine ⟨fun h => by omega, fun e => ?_⟩
      rw [e, z] at h
      omega
  generalize split qty short long = s at *
  have closes : s.closes = 0 := UInt64.toNat_inj.mp (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have opens : s.opens = 0 := UInt64.toNat_inj.mp (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have over : s.over = qty := UInt64.toNat_inj.mp (by
    rw [closes, opens] at w
    omega)
  unfold Split.takenOff Split.charged
  rw [e, closes, opens, over]
  cases decide (short = 0) <;> simp

/-- The side on which `x` stands. -/
def sideAt (m : Book) (x : Position) : Side := if x.long ≠ 0 then m.long else m.short

/-- What the hand-over does to the one who hands over: one `move` on his side, and a new margin. Nothing is settled, so
    his lock stays, up to the new margin. -/
structure HandedOver (t : Terms) (m : Book) (x x' : Position) (qty : UInt64) (tally : Tally) : Prop where
  parts : ∃ held s' yQty yFactor kept got, 0 < qty ∧ qty ≤ held ∧
    (contractsDown (sideAt m x).factor (x.long + x.short) x.factor).eval = .ok held ∧
    (move (sideAt m x) (x.long + x.short) x.factor held qty yQty yFactor qty).eval = .ok (s', kept, got) ∧
    x'.long + x'.short = kept ∧ (kept ≠ 0 → x'.factor = s'.factor) ∧
    x'.mm.toNat = marginNat t.toTerms s' kept s'.factor t.mmBps
  lock : x'.lock.toNat = min x.lock.toNat x'.mm.toNat
  tally : tally.debt = 0 ∧ tally.freed.toNat + x'.lock.toNat = x.lock.toNat

/-- The side on which nothing is handed over leaves the taker nothing. -/
theorem adds_none {s s' : Side} {xq xf held yf x y : UInt64}
    (h : (move s xq xf held 0 0 yf 0).eval = .ok (s', x, y)) : y = 0 := by
  refine UInt64.toNat_inj.mp ?_
  have m := (TradeSides.move_ok (Nat.zero_le _) h).added
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [m]
  unfold partsNat
  rw [z, Nat.zero_mul, Nat.zero_div, Nat.zero_mul]

/-- A margin does not depend on the other side, and of its side only on the factor. -/
theorem margin_side {t : Impl.Settle.Terms} {s s' : Side} {qty factor bps : UInt64} (h : s.factor = s'.factor) :
    marginNat t s qty factor bps = marginNat t s' qty factor bps := by
  unfold marginNat contractsNat
  rw [h]

/-- What is written for a position that is left is counted on a side with a holder, which keeps its factor. -/
theorem holder_after {n a b a' b' n' : UInt64} (h : (recount n a b a' b').eval = .ok n') (some : a' ≠ 0 ∨ b' ≠ 0) :
    n' ≠ 0 := by
  intro e
  simp only [recount, Scalar.eval_ok_bind] at h
  obtain ⟨fewer, -, h⟩ := h
  have add := (checkedAdd_exact h).2.2
  have c := (checkedAdd_exact h).1
  have one (v : UInt64) (some_ : v ≠ 0) : (count v).toNat = 1 := by
    unfold count
    rw [ite_eq_right some_]
    rfl
  have le (v : UInt64) : (count v).toNat ≤ 1 := by
    unfold count
    split <;> decide
  have z : (0 : UInt64).toNat = 0 := rfl
  have := le a'
  have := le b'
  rw [e, z, UInt64.toNat_add, Nat.mod_eq_of_lt (a := (count a').toNat + (count b').toNat) (by omega)] at add
  rcases some with h | h
  all_goals
    have := one _ h
    omega

theorem handed_over {t : Terms} {qty : UInt64} {m m' : Book} {x y x' y' : Position} {tx ty : Tally}
    (one : (x.long = 0) ≠ (x.short = 0))
    (qx : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x))
    (qy : Quiet t.toTerms (sideAt m y).k m.pool (asTrader y))
    (same : (x.long = 0 ∨ y.short = 0) ∧ (x.short = 0 ∨ y.long = 0))
    (fit : Within (sideAt m x) (x.long + x.short) x.factor)
    (whole : ∀ held : UInt64, (contractsDown (sideAt m x).factor (x.long + x.short) x.factor).eval = .ok held →
      qty ≤ held)
    (h : (fillTaker (x.long != 0) t ⟨qty, 0⟩ 0 m y x).eval = .ok (m', (y', ty), (x', tx))) :
    HandedOver t m x x' qty tx := by
  have index (z : Position) : pick z.long m.long.k m.short.k = (sideAt m z).k := by
    rw [pick_eq]
    unfold sideAt
    by_cases c : z.long = 0 <;> simp [c]
  simp only [fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨m1, a, b⟩, h, rfl, h2, h3⟩ := h
  have margin {s s' : Side} {kept factor : UInt64} (f : kept ≠ 0 → factor = s'.factor ∧ s.factor = s'.factor) :
      marginNat t.toTerms s kept factor t.mmBps = marginNat t.toTerms s' kept s'.factor t.mmBps := by
    by_cases e : kept = 0
    · unfold marginNat
      rw [ite_eq_left e, ite_eq_left e]
    obtain ⟨a, b⟩ := f e
    rw [a]
    exact margin_side b
  by_cases l : x.long = 0
  · have sh : x.short ≠ 0 := fun e => one (by rw [l, e])
    have side : sideAt m x = m.short := by unfold sideAt; simp [l]
    simp only [l, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h h2 h3
    subst h2
    subst h3
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, long, short, hs, hl, some, -, -, -, booked,
      ml, ms, -, -, -, -, pa, -, -, -, -, -, -, -, -, -, nShort, -, -, shortIs⟩ := (fill_ok h).parts
    have size : x.long + x.short = x.short := by rw [l, UInt64.zero_add]
    have le : qty ≤ heldShort := whole _ (by rw [side, size]; exact hs)
    have none_ : heldLong = 0 := by
      rw [same.2.resolve_left sh] at hl
      exact held_zero hl
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inr ⟨none_, le⟩)
    have no : decide (heldShort = 0) = false := decide_eq_false fun e => by
      rw [e, UInt64.le_iff_toNat_le] at le
      rw [UInt64.lt_iff_toNat_lt] at some
      exact absurd (Nat.lt_of_lt_of_le some le) (Nat.lt_irrefl _)
    rw [no] at e1 e2 e3 e4
    simp only [Bool.not_false] at e1 e2 e3 e4
    simp only [] at ml ms booked
    rw [e1, e2] at ms
    rw [e3, e4, same.2.resolve_left sh, l] at ml
    obtain rfl := adds_none ml
    rw [index, index] at booked
    obtain ⟨-, rfl, -, d, -⟩ := bookBoth_quiet qx qy booked
    have factor : covered ≠ 0 → m1.short.factor = short.factor := fun e => by
      have := holder_after nShort (.inl e)
      rw [shortIs]
      exact ite_eq_right this
    have fac : covered ≠ 0 → (sideOf m1 0 covered).factor = short.factor := fun e => by
      unfold sideOf
      simp only [pick_eq, ↓reduceIte, ite_eq_right e]
      exact factor e
    have hs' : (contractsDown m.short.factor (x.long + x.short) x.factor).eval = .ok heldShort := by
      rw [size]
      exact hs
    have fit' : Within m.short (x.long + x.short) x.factor := side ▸ fit
    have wr : Written (0 + covered) (sideOf m1 0 covered).factor := by
      rw [UInt64.zero_add]
      by_cases e : covered = 0
      · exact .inl e
      refine .inr ?_
      rw [fac e, (TradeSides.move_ok (Nat.le_trans (UInt64.le_iff_toNat_le.mp le)
        (held_le fit' hs')) ms).factor]
      refine Nat.pos_of_ne_zero fun z => ?_
      have := UInt64.le_iff_toNat_le.mp le
      rw [contractsDown_ok fit'.written hs', z, Nat.mul_zero, Nat.zero_div] at this
      rw [UInt64.lt_iff_toNat_lt] at some
      exact absurd (Nat.lt_of_lt_of_le some this) (Nat.lt_irrefl _)
    have mm := pa.mm wr
    rw [UInt64.zero_add] at mm
    refine ⟨⟨heldShort, short, y.short, y.factor, covered, shorted, some, le, ?_, ?_, ?_, ?_, ?_⟩, ?_, d, pa.freed⟩
    · rw [side, size]
      exact hs
    · rw [side, size]
      exact ms
    · rw [pa.size.1, pa.size.2, UInt64.zero_add]
    · intro e
      rw [pa.factor]
      exact fac e
    · rw [mm]
      exact margin fun e => ⟨fac e, fac e⟩
    · rw [pa.lock]
      exact congrArg (Nat.min · _) (Nat.min_self _)
  · have sh : x.short = 0 := Classical.byContradiction fun e => one (by rw [eq_false l, eq_false e])
    have side : sideAt m x = m.long := by unfold sideAt; simp [l]
    have yes : (x.long != 0) = true := bne_iff_ne.mpr l
    simp only [yes, ↓reduceIte] at h h2 h3
    subst h2
    subst h3
    obtain ⟨heldShort, heldLong, u, v, z, sold, bought, covered, shorted, long, short, hs, hl, some, -, -, -, booked,
      ml, ms, -, -, -, -, -, pb, -, -, -, -, -, -, -, nLong, -, -, longIs, -⟩ := (fill_ok h).parts
    have size : x.long + x.short = x.long := by rw [sh, UInt64.add_zero]
    have le : qty ≤ heldLong := whole _ (by rw [side, size]; exact hl)
    have none_ : heldShort = 0 := by
      rw [same.1.resolve_left l] at hs
      exact held_zero hs
    obtain ⟨e1, e2, e3, e4, -⟩ := split_over some (.inl ⟨none_, le⟩)
    rw [decide_eq_true none_] at e1 e2 e3 e4
    simp only [Bool.not_true] at e1 e2 e3 e4
    simp only [] at ml ms booked
    rw [e1, e2] at ml
    rw [e3, e4, sh] at ms
    obtain rfl := adds_none ms
    rw [index, index] at booked
    obtain ⟨-, -, rfl, -, d⟩ := bookBoth_quiet qy qx booked
    have factor : sold ≠ 0 → m1.long.factor = long.factor := fun e => by
      have := holder_after nLong (.inr e)
      rw [longIs]
      exact ite_eq_right this
    have fac : sold ≠ 0 → (sideOf m1 sold 0).factor = long.factor := fun e => by
      unfold sideOf
      simp only [pick_eq, ite_eq_right e]
      exact factor e
    have hl' : (contractsDown m.long.factor (x.long + x.short) x.factor).eval = .ok heldLong := by
      rw [size]
      exact hl
    have fit' : Within m.long (x.long + x.short) x.factor := side ▸ fit
    have wr : Written (sold + 0) (sideOf m1 sold 0).factor := by
      rw [UInt64.add_zero]
      by_cases e : sold = 0
      · exact .inl e
      refine .inr ?_
      rw [fac e, (TradeSides.move_ok (Nat.le_trans (UInt64.le_iff_toNat_le.mp le)
        (held_le fit' hl')) ml).factor]
      refine Nat.pos_of_ne_zero fun z => ?_
      have := UInt64.le_iff_toNat_le.mp le
      rw [contractsDown_ok fit'.written hl', z, Nat.mul_zero, Nat.zero_div] at this
      rw [UInt64.lt_iff_toNat_lt] at some
      exact absurd (Nat.lt_of_lt_of_le some this) (Nat.lt_irrefl _)
    have mm := pb.mm wr
    rw [UInt64.add_zero] at mm
    refine ⟨⟨heldLong, long, y.long, y.factor, sold, bought, some, le, ?_, ?_, ?_, ?_, ?_⟩, ?_, d, pb.freed⟩
    · rw [side, size]
      exact hl
    · rw [side, size]
      exact ml
    · rw [pb.size.1, pb.size.2, UInt64.add_zero]
    · intro e
      rw [pb.factor]
      exact fac e
    · rw [mm]
      exact margin fun e => ⟨fac e, fac e⟩
    · rw [pb.lock]
      exact congrArg (Nat.min · _) (Nat.min_self _)

/-- A position that was brought up to date in this slot: nothing is left to settle, and its margin is the one that the
    market demands now. -/
structure UpToDate (t : Terms) (m : Book) (x : Position) : Prop where
  quiet : Quiet t.toTerms (sideAt m x).k m.pool (asTrader x)
  mm : x.mm.toNat = marginNat t.toTerms (sideAt m x) (x.long + x.short) x.factor t.mmBps
  im : x.im.toNat = marginNat t.toTerms (sideAt m x) (x.long + x.short) x.factor t.imBps

theorem canCarry_iff {q : Purse} {credit : UInt64} : (canCarry q credit).eval = .ok () ↔
    q.free.toNat + q.locked.toNat < 2 ^ 64 ∧ q.locked = q.allMm ∧
      q.allIm.toNat ≤ q.free.toNat + q.locked.toNat + credit.toNat := by
  simp only [canCarry, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    excess_toNat]
  constructor
  · rintro ⟨money, h, _, full, enough⟩
    obtain ⟨fits, -, e⟩ := checkedAdd_exact h
    exact ⟨fits, full, by omega⟩
  · rintro ⟨fits, full, enough⟩
    have e := add_toNat fits
    exact ⟨_, (checkedAdd_eval_ok_iff ..).mpr ⟨fits, rfl, e⟩, (), full, by omega⟩

theorem topUp_ok (p : Purse) (x : Position) : let r := (topUp p x).2
    r.long = x.long ∧ r.short = x.short ∧ r.mm = x.mm ∧
      (x.lock ≤ x.mm → x.lock.toNat ≤ r.lock.toNat ∧ r.lock.toNat ≤ r.mm.toNat) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  rw [UInt64.le_iff_toNat_le] at h
  have a := least_toNat (x.mm - x.lock) p.free
  rw [sub_toNat h] at a
  have := x.mm.toNat_lt
  dsimp only [topUp]
  rw [add_toNat (by omega)]
  omega

/-- **Every takeover leaves the position closer to a full lock**, also where a side was cut and a contract is rounded:
    either it is gone, or less is missing than before. If the taker asks for everything needed, nothing is
    missing. -/
theorem takeOver_helps {t : Terms} {feeBps asks gains : UInt64} {young : Bool} {m m' : Book} {x y x' y' : Position}
    {p q p' q' : Purse} {other : UInt64} (limits : TradeReduces.InLimits t m) (mark : 0 < t.mark)
    (one : (x.long = 0) ≠ (x.short = 0)) (fit : Within (sideAt m x) (x.long + x.short) x.factor)
    (hx : UpToDate t m x) (hy : Quiet t.toTerms (sideAt m y).k m.pool (asTrader y))
    (h : (takeOver t feeBps asks gains young other m x y p q).eval = .ok (m', (x', p'), (y', q'))) :
    x'.long + x'.short = 0 ∨ (x'.lock.toNat ≤ x'.mm.toNat ∧
      x'.mm.toNat - x'.lock.toNat < x.mm.toNat - x.lock.toNat ∧
      let s : Side := ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩
      ∀ held smallest need, (contractsDown s.factor (x.long + x.short) x.factor).eval = .ok held →
        (smallestPiece t feeBps s).eval = .ok smallest →
        (needed t feeBps s held (x.mm - x.lock) smallest).eval = .ok need → need ≤ asks → x'.lock = x'.mm) := by
  have few_ : (sideAt m x).contracts.toNat ≤ 10 ^ 13 := by
    unfold sideAt
    split
    · exact limits.long.1
    · exact limits.short.1
  have side : (⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.factor m.short.factor⟩ : Side) =
      ⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩ := by
    unfold sideAt
    simp only [pick_eq]
    by_cases c : x.long = 0 <;> simp [c]
  simp only [takeOver, side, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨_, -, may, h1, _, isAllowed, _, same, held, h2, _, -, smallest, h3, need, h4, qty, h5, sizeUp, hz, fee, h6,
    ⟨m1, ⟨y1, ty⟩, x1, tx⟩,
    h7, _, -, _, -, _, -, _, -, p2, -, _, -, q2, -, _, -, _, -, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨-, ⟨rfl, -⟩, -⟩ := h
  have short : x.lock.toNat < x.mm.toNat := by
    simp only [allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h1
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h1
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at isAllowed
    exact isAllowed.1
  have fit' : Within (⟨0, (sideAt m x).contracts, (sideAt m x).factor⟩ : Side) (x.long + x.short) x.factor := fit
  have factorIs : pick x.long m.long.factor m.short.factor = (sideAt m x).factor := by
    unfold sideAt
    rw [pick_eq]
    by_cases c : x.long = 0 <;> simp [c]
  rw [factorIs] at h2
  obtain ⟨⟨held', s', yQty, yFactor, kept, got, some, le, worth_, moved, size, -, mm⟩, lock, -⟩ := handed_over
    (t := { t with feeBps := 0 }) (x := { x with lock := x.lock - fee }) one
    ⟨hx.quiet.booked, hx.quiet.written, hx.quiet.owed, hx.quiet.waits⟩ hy (by simpa using same) fit (fun n e => by
      obtain rfl := Except.ok.inj (e.symm.trans h2)
      refine UInt64.le_iff_toNat_le.mpr ((taken_ok h5).1 ▸ Nat.le_trans (Nat.min_le_right _ _) ?_)
      rcases needed_ok h4 with rfl | ⟨_, -, -, -, b⟩ <;> omega) h7
  obtain rfl := Except.ok.inj (worth_.symm.trans h2)
  have inside : held'.toNat ≤ (sideAt m x).contracts.toNat := held_le fit' h2
  have hSize : held'.toNat ≤ sizeUp.toNat := by
    rw [Proofs.Settle.contractsDown_ok fit.written worth_, Proofs.Settle.contractsOf_ok fit.written hz]
    exact Takeover.floor_le_ceil _ _
  obtain ⟨-, fits, piece⟩ := piece_ok (s := sideAt m x) fit.written worth_ inside (Nat.le_trans inside few_)
    ⟨UInt64.lt_iff_toNat_lt.mp mark, limits.mark⟩ limits.bps.1 hx.mm short h3 h4 h5 hSize h6 moved
  obtain ⟨u1, u2, u3, top⟩ := topUp_ok p2 x1
  rw [u1, u2, u3]
  rcases piece with ⟨-, gone⟩ | ⟨-, -, helps, full⟩
  · exact .inl (size.trans gone)
  refine .inr ?_
  have e : (x.lock - fee).toNat = x.lock.toNat - fee.toNat := sub_toNat fits
  dsimp only at lock mm helps full
  rw [e] at lock
  rw [← mm] at helps full
  have top := top (UInt64.le_iff_toNat_le.mpr (by omega))
  rw [u3] at top
  refine ⟨top.2, by omega, fun n1 n2 n3 e1 e2 e3 all => UInt64.toNat_inj.mp ?_⟩
  obtain rfl := Except.ok.inj (h2.symm.trans e1)
  obtain rfl := Except.ok.inj (h3.symm.trans e2)
  obtain rfl := Except.ok.inj (h4.symm.trans e3)
  rw [UInt64.le_iff_toNat_le] at all
  have := full (UInt64.toNat_inj.mp ((taken_ok h5).1.trans (Nat.min_eq_right all)))
  omega

end Percolator.Core.Proofs.TakeoverPiece
