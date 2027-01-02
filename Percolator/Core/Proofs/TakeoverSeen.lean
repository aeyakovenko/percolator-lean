import Percolator.Core.Proofs.TakeoverRecords

/-! # What an accepted takeover did to the two positions, in the words of the sentences -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)
open Percolator.Core.Proofs.TradeSides (Moved)

attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- The numbers of the records before and after. `s` is the side of the position that is taken over, `s'` the same side
    afterwards. `held` and `qty` are contracts; `took` is what the loser's record is written with afterwards, `added`
    the taker's, both in millionths. -/
structure Seen (h : Hit) (s s' : Impl.Settle.Side) (held qty took added fee : UInt64) : Prop where
  some : h.x.side ≠ SIDE_FLAT
  moved : Moved s s' h.x.qty h.x.factor held qty h.y.qty h.y.factor qty took added
  heldIs : h.held = held.toNat
  isQty : qty.toNat = h.qty
  factorIs : s.factor = sideFactor h.x h.m
  left : contracts h.x' h.m' + h.qty = h.held
  got : contracts h.y' h.m' = contracts h.y h.m + h.qty
  flat : h.x'.qty = 0 ↔ h.qty = h.held
  rawX : h.x'.qty = took
  rawY : h.y'.qty = added
  /-- What a position that keeps contracts is written with. -/
  parts : h.qty < h.held →
    h.x'.qty.toNat + h.qty * Audit.PARTS = h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat
  /-- Written anew at the side: one millionth of the record is one of a contract. -/
  newX : h.x'.qty = 0 ∨ (0 < h.x'.factor.toNat ∧ sideFactor h.x' h.m' = h.x'.factor)
  newY : 0 < h.y'.factor.toNat ∧ sideFactor h.y' h.m' = h.y'.factor
  tidyX : Tidy h.x'
  tidyY : Tidy h.y'
  sideX : h.x'.side = if h.x'.qty = 0 then SIDE_FLAT else h.x.side
  sideY : h.y'.side = h.x.side
  /-- The taker held nothing here, or a position on the same side. -/
  before : h.y.side = SIDE_FLAT ∨ h.y.side = h.x.side

theorem raw_side {l : Rec.Leg} {y : Position} (n : Now l y) (one : y.long = 0 ∨ y.short = 0) :
    (y.long ≠ 0 → l.side = SIDE_LONG ∧ l.qty = y.long) ∧
      (y.short ≠ 0 → l.side = SIDE_SHORT ∧ l.qty = y.short) := by
  have side := n.side
  have raw := n.numbers.1
  constructor
  · intro a
    rw [ite_eq_left a] at side
    rw [one.resolve_left a, UInt64.add_zero] at raw
    exact ⟨side, raw⟩
  · intro b
    have a := one.resolve_right b
    rw [ite_eq_right (fun h => h a), ite_eq_left b] at side
    rw [a, UInt64.zero_add] at raw
    exact ⟨side, raw⟩

theorem marginNat_none (t : Impl.Settle.Terms) (s : Impl.Settle.Side) (factor bps : UInt64) :
    Settle.marginNat t s 0 factor bps = 0 := by
  unfold Settle.marginNat
  rw [ite_eq_left rfl]

/-- A record written at the factor of its side holds its size in millionths. -/
theorem contracts_new {l : Rec.Leg} {m : Rec.Market}
    (new : l.qty = 0 ∨ (0 < l.factor.toNat ∧ sideFactor l m = l.factor)) :
    contracts l m = l.qty.toNat / Audit.PARTS := by
  unfold contracts
  rcases new with z | ⟨pos, e⟩
  · rw [z, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div, Nat.zero_div]
  · rw [e, Nat.mul_comm l.factor.toNat, Nat.mul_div_mul_right _ _ pos]

/-- What the two positions hold after the move. `F` is the factor of their side. -/
theorem counted_moved {h : Hit} {s s' : Impl.Settle.Side} {held qty took added : UInt64}
    (moved : Moved s s' h.x.qty h.x.factor held qty h.y.qty h.y.factor qty took added)
    (heldIs : h.held = held.toNat) (isQty : qty.toNat = h.qty) (_le : h.qty ≤ h.held)
    (factorIs : s.factor = sideFactor h.x h.m) (x : Settle.Written h.x.qty h.x.factor) (raw : h.x.qty ≠ 0)
    (y : Settle.Written h.y.qty h.y.factor) (same : h.y.qty = 0 ∨ sideFactor h.y h.m = sideFactor h.x h.m)
    (rawX : h.x'.qty = took) (rawY : h.y'.qty = added)
    (newX : h.x'.qty = 0 ∨ (0 < h.x'.factor.toNat ∧ sideFactor h.x' h.m' = h.x'.factor))
    (newY : h.y'.qty = 0 ∨ (0 < h.y'.factor.toNat ∧ sideFactor h.y' h.m' = h.y'.factor)) :
    contracts h.x' h.m' + h.qty = h.held ∧ contracts h.y' h.m' = contracts h.y h.m + h.qty ∧
      (h.x'.qty = 0 ↔ h.qty = h.held) ∧ (h.qty < h.held →
        h.x'.qty.toNat + h.qty * Audit.PARTS = h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have parts : Percolator.PARTS.toNat = Audit.PARTS := rfl
  have million : Audit.PARTS = 1000000 := rfl
  have pos : 0 < h.x.factor.toNat := x.resolve_left raw
  have px : TradeSides.partsNat s.factor h.x.qty h.x.factor =
      h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat := by
    unfold TradeSides.partsNat
    rw [factorIs, Nat.max_eq_left (by omega)]
  have was : h.held = h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat / Audit.PARTS := by
    unfold Hit.held contracts
    rw [Nat.div_div_eq_div_mul]
  have py : contracts h.y h.m = TradeSides.partsNat s.factor h.y.qty h.y.factor / Audit.PARTS := by
    unfold contracts TradeSides.partsNat
    rcases same with e | e
    · rw [e, z, Nat.zero_mul, Nat.zero_mul, Nat.zero_div, Nat.zero_div, Nat.zero_div]
    · rcases y with w | w
      · rw [w, z, Nat.zero_mul, Nat.zero_mul, Nat.zero_div, Nat.zero_div, Nat.zero_div]
      · rw [e, factorIs, Nat.max_eq_left (by omega), Nat.div_div_eq_div_mul]
  have got : contracts h.y' h.m' = contracts h.y h.m + h.qty := by
    rw [contracts_new newY, rawY, moved.added, py, parts, isQty,
      Nat.add_mul_div_right _ _ (by omega : 0 < Audit.PARTS)]
  have gone : h.qty = h.held → h.x'.qty.toNat = 0 := fun e => by
    have : qty = held := UInt64.toNat_inj.mp (by omega)
    rw [rawX, moved.all this, z]
  have kept : h.qty ≠ h.held → h.x'.qty.toNat + h.qty * Audit.PARTS =
      h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat := fun ne => by
    have := moved.rest (fun e => ne (by rw [← isQty, e, heldIs]))
    rw [parts, px, isQty, ← rawX] at this
    exact this
  refine ⟨?_, got, ?_, fun lt => kept (by omega)⟩
  · rw [contracts_new newX]
    by_cases e : h.qty = h.held
    · rw [gone e, Nat.zero_div]
      omega
    · have k := kept e
      have : h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat / Audit.PARTS =
          h.x'.qty.toNat / Audit.PARTS + h.qty := by
        rw [← k, Nat.add_mul_div_right _ _ (by omega : 0 < Audit.PARTS)]
      omega
  · constructor
    · intro e
      refine Classical.byContradiction fun ne => ?_
      have k := kept ne
      rw [e, z, Nat.zero_add] at k
      rw [← k, Nat.mul_div_cancel _ (by omega : 0 < Audit.PARTS)] at was
      omega
    · intro e
      exact UInt64.toNat_inj.mp (gone e)

theorem seen {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (op : Opened h gains other o b) :
    Now h.x' o.x ∧ Now h.y' o.y ∧ Amounts h b ∧ ∃ s s' took added, Seen h s s' b.held b.qty took added b.fee ∧
      b.fee.toNat = min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
        (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m) := by
  have tx : Tidy h.x := tidy sane done.records.1 _
  have ty : Tidy h.y := tidy sane done.records.2.1 _
  have ex : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have ey : read h.before h.taker h.market = positionOf h.y := read_is _ _ _
  obtain ⟨one, -, ⟨-, qle, qpos⟩, -, -, ⟨s', took, added, hand, moved, fee⟩, loser, taker⟩ := op.facts
  have same := op.steps.sameSide
  have ux := units_of tx
  have uy := units_of ty
  unfold inputOf at one hand moved fee loser taker same
  dsimp only at one hand moved fee loser taker same
  rw [ex] at one hand moved fee loser same
  rw [ey] at hand moved taker same
  rw [ux, uy, show (positionOf h.x).factor = h.x.factor from rfl,
    show (positionOf h.y).factor = h.y.factor from rfl] at moved
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have some : h.x.side ≠ SIDE_FLAT := fun e => by
    apply one
    unfold positionOf
    simp only [e, d.1, d.2.1, ite_false]
  have am := amounts op tx some
  have raw : h.x.qty ≠ 0 := fun e => some (tx.empty.mpr e)
  have isQty : b.qty.toNat = h.qty := am.qty.symm
  have le : h.qty ≤ h.held := by
    rw [← isQty, am.held]
    exact UInt64.le_iff_toNat_le.mp qle
  -- both positions afterwards: only the lock was filled up
  have ox := loser.same
  have oy := taker.same
  have px := hand.placed b.x (by simp)
  have py := hand.placed b.y (by simp)
  have ofx : o.x.long = b.x.long ∧ o.x.short = b.x.short ∧ o.x.factor = b.x.factor := by
    rw [ox]
    exact ⟨rfl, rfl, rfl⟩
  have ofy : o.y.long = b.y.long ∧ o.y.short = b.y.short ∧ o.y.factor = b.y.factor := by
    rw [oy]
    exact ⟨rfl, rfl, rfl⟩
  have wx : Settle.Written (o.x.long + o.x.short) o.x.factor := by
    rw [ofx.1, ofx.2.1, ofx.2.2]
    exact px.2.2.1
  have wy : Settle.Written (o.y.long + o.y.short) o.y.factor := by
    rw [ofy.1, ofy.2.1, ofy.2.2]
    exact py.2.2.1
  have empty (y z : Position) (e : z = { y with lock := z.lock }) (le : z.lock.toNat ≤ y.mm.toNat)
      (mm : y.mm.toNat = Settle.marginNat { termsOf h.m with feeBps := 0 }.toTerms
        (TradeFill.sideOf o.m y.long y.short) (y.long + y.short) y.factor (termsOf h.m).mmBps)
      (im : y.im.toNat = Settle.marginNat { termsOf h.m with feeBps := 0 }.toTerms
        (TradeFill.sideOf o.m y.long y.short) (y.long + y.short) y.factor (termsOf h.m).imBps) :
      z.long + z.short = 0 → z.mm = 0 ∧ z.im = 0 ∧ z.lock = 0 := fun none_ => by
    have e1 : z.long = y.long := by rw [e]
    have e2 : z.short = y.short := by rw [e]
    have e3 : z.mm = y.mm := by rw [e]
    have e4 : z.im = y.im := by rw [e]
    rw [e1, e2] at none_
    rw [none_, marginNat_none] at mm im
    exact ⟨e3.trans (UInt64.toNat_inj.mp mm), e4.trans (UInt64.toNat_inj.mp im), UInt64.toNat_inj.mp (by
      rw [show (0 : UInt64).toNat = 0 from rfl]
      omega)⟩
  have marketAfter : h.m' = marketWith h.m o.m := op.market.2
  have heldPos : 0 < h.held := by
    rw [am.held]
    exact UInt64.lt_iff_toNat_lt.mp op.steps.held.2
  have takesSome : 0 < h.qty := by
    rw [← isQty]
    exact UInt64.lt_iff_toNat_lt.mp qpos
  have feeIs : b.fee.toNat = min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m) := by
    rw [am.qty, am.size]
    exact fee
  have hadd : h.qty * Audit.PARTS ≤ added.toNat := by
    rw [moved.added, isQty, show Percolator.PARTS.toNat = Audit.PARTS from rfl]
    omega
  have million : Audit.PARTS = 1000000 := rfl
  have addedSome : added ≠ 0 := fun e => by
    rw [e, show (0 : UInt64).toNat = 0 from rfl, million] at hadd
    omega
  by_cases l : h.x.side = SIDE_LONG
  · have pos : (positionOf h.x).long = h.x.qty ∧ (positionOf h.x).short = 0 := by
      unfold positionOf
      simp only [l, d.2.2.2, ite_true, ite_false, and_self]
    have flatY : (positionOf h.y).short = 0 := same.1.resolve_left (by rw [pos.1]; exact raw)
    have hy : h.y.side = SIDE_FLAT ∨ h.y.side = SIDE_LONG := by
      rcases ty.side with e | e | e
      · exact .inl e
      · exact .inr e
      · refine .inl (ty.empty.mpr ?_)
        unfold positionOf at flatY
        simpa only [e, ite_true] using flatY
    have sides := hand.sides
    rw [ite_eq_left (by rw [pos.1]; exact raw)] at sides
    obtain ⟨m1, m2, x1, x2, y1, y2⟩ := sides
    have at_ : sideAt (bookOf h.m) (positionOf h.x) = (bookOf h.m).long := by
      unfold sideAt
      rw [ite_eq_left (by rw [pos.1]; exact raw)]
    rw [at_] at moved
    have nx : Now h.x' o.x := now op.loser.here (.inr (ofx.2.1.trans x2)) wx
      (empty _ _ ox loser.lock.2.1 px.2.2.2.1 px.2.2.2.2)
    have ny : Now h.y' o.y := now op.taker.here (.inr (ofy.2.1.trans y2)) wy
      (empty _ _ oy taker.lock.2.1 py.2.2.2.1 py.2.2.2.2)
    have rx : h.x'.qty = took := by rw [nx.numbers.1, ofx.1, ofx.2.1, x1, x2, UInt64.add_zero]
    have ry : h.y'.qty = added := by rw [ny.numbers.1, ofy.1, ofy.2.1, y1, y2, UInt64.add_zero]
    have sX : h.x'.qty ≠ 0 → h.x'.side = SIDE_LONG := fun e =>
      ((raw_side nx (.inr (ofx.2.1.trans x2))).1 (by rw [ofx.1, x1, ← rx]; exact e)).1
    have sY : h.y'.side = SIDE_LONG :=
      ((raw_side ny (.inr (ofy.2.1.trans y2))).1 (by rw [ofy.1, y1]; exact addedSome)).1
    have fresh (q : Rec.Leg) (z : Position) (e : q.side = SIDE_LONG) (f : q.factor = z.factor)
        (zl : z.factor = (TradeFill.sideOf o.m z.long z.short).factor) (some_ : z.long ≠ 0) :
        sideFactor q h.m' = q.factor := by
      rw [f, zl]
      unfold sideFactor TradeFill.sideOf
      rw [marketAfter, e]
      dsimp only
      rw [TradeFill.pick_eq, ite_eq_right some_]
      rfl
    have newX : h.x'.qty = 0 ∨ (0 < h.x'.factor.toNat ∧ sideFactor h.x' h.m' = h.x'.factor) :=
      (Classical.em (h.x'.qty = 0)).imp_right fun e => by
        have kept := nx.kept (by rw [ofx.1, ofx.2.1, x1, x2, UInt64.add_zero, ← rx]; exact e)
        exact ⟨nx.tidy.written.resolve_left e, fresh _ b.x (sX e) (kept.1.trans ofx.2.2) px.2.1
          (by rw [x1, ← rx]; exact e)⟩
    have newY : 0 < h.y'.factor.toNat ∧ sideFactor h.y' h.m' = h.y'.factor := by
      have e : h.y'.qty ≠ 0 := ry ▸ addedSome
      have kept := ny.kept (by rw [ofy.1, ofy.2.1, y1, y2, UInt64.add_zero]; exact addedSome)
      exact ⟨ny.tidy.written.resolve_left e, fresh _ b.y sY (kept.1.trans ofy.2.2) py.2.1
        (by rw [y1]; exact addedSome)⟩
    have factorIs : (bookOf h.m).long.factor = sideFactor h.x h.m := by
      unfold sideFactor
      rw [l]
      rfl
    have sameY : h.y.qty = 0 ∨ sideFactor h.y h.m = sideFactor h.x h.m :=
      hy.imp ty.empty.mp fun e => by
        unfold sideFactor
        rw [e, l]
    obtain ⟨c1, c2, c3, c4⟩ := counted_moved moved am.held isQty le factorIs tx.written raw ty.written sameY rx ry newX
      (.inr newY)
    refine ⟨nx, ny, am, (bookOf h.m).long, s', took, added, ⟨some, moved, am.held, isQty, factorIs, c1, c2, c3, rx, ry,
      c4, newX, newY, nx.tidy, ny.tidy, ?_, sY.trans l.symm, ?_⟩, feeIs⟩
    · split
      · rename_i e
        exact nx.tidy.empty.mpr e
      · rename_i e
        exact (sX e).trans l.symm
    · rw [l]
      exact hy
  · have sh : h.x.side = SIDE_SHORT := (tx.side.resolve_left some).resolve_left l
    have pos : (positionOf h.x).long = 0 ∧ (positionOf h.x).short = h.x.qty := by
      unfold positionOf
      simp only [sh, d.2.2.1, ite_true, ite_false, and_self]
    have flatY : (positionOf h.y).long = 0 := same.2.resolve_left (by rw [pos.2]; exact raw)
    have hy : h.y.side = SIDE_FLAT ∨ h.y.side = SIDE_SHORT := by
      rcases ty.side with e | e | e
      · exact .inl e
      · refine .inl (ty.empty.mpr ?_)
        unfold positionOf at flatY
        simpa only [e, ite_true] using flatY
      · exact .inr e
    have sides := hand.sides
    rw [ite_eq_right (by rw [pos.1]; exact fun e => e rfl)] at sides
    obtain ⟨m1, m2, x1, x2, y1, y2⟩ := sides
    have at_ : sideAt (bookOf h.m) (positionOf h.x) = (bookOf h.m).short := by
      unfold sideAt
      rw [ite_eq_right (by rw [pos.1]; exact fun e => e rfl)]
    rw [at_] at moved
    have nx : Now h.x' o.x := now op.loser.here (.inl (ofx.1.trans x2)) wx
      (empty _ _ ox loser.lock.2.1 px.2.2.2.1 px.2.2.2.2)
    have ny : Now h.y' o.y := now op.taker.here (.inl (ofy.1.trans y2)) wy
      (empty _ _ oy taker.lock.2.1 py.2.2.2.1 py.2.2.2.2)
    have rx : h.x'.qty = took := by rw [nx.numbers.1, ofx.1, ofx.2.1, x1, x2, UInt64.zero_add]
    have ry : h.y'.qty = added := by rw [ny.numbers.1, ofy.1, ofy.2.1, y1, y2, UInt64.zero_add]
    have sX : h.x'.qty ≠ 0 → h.x'.side = SIDE_SHORT := fun e =>
      ((raw_side nx (.inl (ofx.1.trans x2))).2 (by rw [ofx.2.1, x1, ← rx]; exact e)).1
    have sY : h.y'.side = SIDE_SHORT :=
      ((raw_side ny (.inl (ofy.1.trans y2))).2 (by rw [ofy.2.1, y1]; exact addedSome)).1
    have fresh (q : Rec.Leg) (z : Position) (e : q.side = SIDE_SHORT) (f : q.factor = z.factor)
        (zl : z.factor = (TradeFill.sideOf o.m z.long z.short).factor) (none_ : z.long = 0) (some_ : z.short ≠ 0) :
        sideFactor q h.m' = q.factor := by
      rw [f, zl]
      unfold sideFactor TradeFill.sideOf
      rw [marketAfter, e]
      dsimp only
      rw [TradeFill.pick_eq, ite_eq_left none_, TradeFill.pick_eq, ite_eq_right some_]
      rfl
    have newX : h.x'.qty = 0 ∨ (0 < h.x'.factor.toNat ∧ sideFactor h.x' h.m' = h.x'.factor) :=
      (Classical.em (h.x'.qty = 0)).imp_right fun e => by
        have kept := nx.kept (by rw [ofx.1, ofx.2.1, x1, x2, UInt64.zero_add, ← rx]; exact e)
        exact ⟨nx.tidy.written.resolve_left e, fresh _ b.x (sX e) (kept.1.trans ofx.2.2) px.2.1 x2
          (by rw [x1, ← rx]; exact e)⟩
    have newY : 0 < h.y'.factor.toNat ∧ sideFactor h.y' h.m' = h.y'.factor := by
      have e : h.y'.qty ≠ 0 := ry ▸ addedSome
      have kept := ny.kept (by rw [ofy.1, ofy.2.1, y1, y2, UInt64.zero_add]; exact addedSome)
      exact ⟨ny.tidy.written.resolve_left e, fresh _ b.y sY (kept.1.trans ofy.2.2) py.2.1 y2
        (by rw [y1]; exact addedSome)⟩
    have factorIs : (bookOf h.m).short.factor = sideFactor h.x h.m := by
      unfold sideFactor
      rw [sh]
      rfl
    have sameY : h.y.qty = 0 ∨ sideFactor h.y h.m = sideFactor h.x h.m :=
      hy.imp ty.empty.mp fun e => by
        unfold sideFactor
        rw [e, sh]
    obtain ⟨c1, c2, c3, c4⟩ := counted_moved moved am.held isQty le factorIs tx.written raw ty.written sameY rx ry newX
      (.inr newY)
    refine ⟨nx, ny, am, (bookOf h.m).short, s', took, added, ⟨some, moved, am.held, isQty, factorIs, c1, c2, c3, rx, ry,
      c4, newX, newY, nx.tidy, ny.tidy, ?_, sY.trans sh.symm, ?_⟩, feeIs⟩
    · split
      · rename_i e
        exact nx.tidy.empty.mpr e
      · rename_i e
        exact (sX e).trans sh.symm
    · rw [sh]
      exact hy

end Percolator.Core.Proofs.TakeoverDone
