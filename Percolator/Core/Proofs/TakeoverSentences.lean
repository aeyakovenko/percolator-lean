import Percolator.Core.Proofs.TakeoverSeen
import Percolator.Core.Proofs.TakeoverRuns
import Percolator.Core.Proofs.TradeSentences

/-! # The sentences about a takeover, proved from `Done` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps steps_iff)
open Percolator.Core.Proofs.TradeSides (Moved)
open Percolator.Core.Proofs.TradeDone (size_before rounded size_of_record)

attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- Either everything goes, or at least the smallest piece goes and more than that is left. -/
theorem amount_rule {h : Hit} {gains other : UInt64} {o : Output} {b : Between} (op : Opened h gains other o b)
    (am : Amounts h b) : h.qty ≤ h.held ∧ 1 ≤ h.smallest ∧ (h.qty = h.needed ∨ (h.smallest ≤ h.qty ∧
      h.smallest ≤ (h.held - h.qty) / 2)) ∧ (h.qty = h.held ∨ (h.smallest ≤ h.qty ∧ h.smallest + h.qty < h.held)) := by
  have le := UInt64.le_iff_toNat_le.mp op.facts.qty.2.1
  have s := TakeoverRuns.smallest_some op.steps.smallest
  have sub := Settle.sub_toNat le
  obtain ⟨-, which⟩ := TakeoverPiece.taken_ok op.steps.qty
  have need := TakeoverPiece.needed_ok op.steps.need
  rw [am.qty, am.held, am.needed]
  rcases am.smallest with same | ⟨whole, whole'⟩
  case inr =>
    -- no piece smaller than the whole position: all of it is taken
    have pos := UInt64.lt_iff_toNat_lt.mp op.steps.held.2
    rw [show (0 : UInt64).toNat = 0 from rfl] at pos
    have all : b.need.toNat = b.held.toNat := by
      rcases need with f | ⟨_, -, -, a, c⟩
      · rw [f]
      · omega
    have taken : b.qty.toNat = b.need.toNat := by
      rcases which with e | ⟨-, c⟩
      · rw [e]
      · rw [sub] at c
        omega
    exact ⟨le, by omega, .inl taken, .inl (by omega)⟩
  rw [same]
  refine ⟨le, s, ?_, ?_⟩
  · rcases which with e | ⟨a, c⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨a, by rwa [sub] at c⟩
  · rcases which with e | ⟨a, c⟩
    · rcases need with f | ⟨_, -, -, a, c⟩
      · exact .inl (by rw [e, f])
      · rw [e]
        exact .inr ⟨a, c⟩
    · rw [sub] at c
      exact .inr ⟨a, by omega⟩

/-- The exact size of a position that is long or short. -/
theorem exact_of (m : Rec.Market) {l : Rec.Leg} (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    exactOn SIDE_LONG m l + exactOn SIDE_SHORT m l =
      ((l.qty.toNat * (sideFactor l m).toNat : Nat) : Rat) / (l.factor.toNat * Audit.PARTS : Nat) := by
  have d : SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by decide
  unfold exactOn
  rcases side with e | e
  · rw [ite_eq_left e, ite_eq_right (fun f => d.2 (e.symm.trans f)), Rat.add_zero]
    simp only [Rat.natCast_mul]
  · rw [ite_eq_right (fun f => d.1 (e.symm.trans f)), ite_eq_left e, Rat.zero_add]
    simp only [Rat.natCast_mul]

/-- The exact size of what a takeover leaves: the size before less `qty`, less at most a millionth. -/
theorem kept_size {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (less : h.qty < h.held) :
    let kept : Rat := exactSize h.before h.loser h.market - (h.qty : Rat)
    kept - 1 / (Audit.PARTS : Rat) ≤ exactSize h.after h.loser h.market ∧
      exactSize h.after h.loser h.market ≤ kept := by
  intro kept
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen done sane op
  have some : h.x'.qty ≠ 0 := fun e => by
    have := see.flat.mp e
    omega
  have million : Audit.PARTS = 1000000 := rfl
  have live : h.x.side = SIDE_LONG ∨ h.x.side = SIDE_SHORT :=
    ((tidy sane done.records.1 h.market).side.resolve_left see.some)
  have live' : h.x'.side = SIDE_LONG ∨ h.x'.side = SIDE_SHORT := by
    rw [see.sideX, ite_eq_right some]
    exact live
  obtain ⟨pos', factor'⟩ := see.newX.resolve_left some
  have pos : 0 < h.x.factor.toNat :=
    (tidy sane done.records.1 h.market).written.resolve_left fun e =>
      see.some ((tidy sane done.records.1 h.market).empty.mpr e)
  have before : exactSize h.before h.loser h.market =
      ((h.x.qty.toNat * (sideFactor h.x h.m).toNat : Nat) : Rat) / (h.x.factor.toNat * 1000000 : Nat) := by
    rw [size_before sane done.records.1, read_is]
    have := size_of_record (m := h.m) (tidy sane done.records.1 h.market).side
    exact this.symm.trans (exact_of h.m live)
  have after : exactSize h.after h.loser h.market = (h.x'.qty.toNat : Rat) / (1000000 : Nat) := by
    have legs : legsIn h.after h.loser h.market = [h.x'] := by
      have here := op.loser.here
      unfold Stored at here
      split at here
      · refine absurd ?_ some
        unfold Hit.x' positionAt
        rw [here]
        rfl
      · obtain ⟨l, e, -⟩ := here
        unfold Hit.x' positionAt
        rw [e]
        rfl
    unfold exactSize
    rw [legs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    change exactOn SIDE_LONG h.m' h.x' + exactOn SIDE_SHORT h.m' h.x' = _
    rw [exact_of h.m' live', factor', million]
    have nz : (h.x'.factor.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos')
    simp only [Rat.natCast_mul]
    grind
  have size : h.x'.qty.toNat + h.qty * 1000000 =
      h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat + 0 * 1000000 := by
    rw [Nat.zero_mul, Nat.add_zero, ← million]
    exact see.parts less
  have r := rounded pos size
  have e : ((((0 : Nat) : Int) - (h.qty : Int) : Int) : Rat) = -(h.qty : Rat) := by
    rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_sub, Rat.intCast_neg, Rat.intCast_natCast]
  rw [e, ← Rat.sub_eq_add_neg, ← before, ← after] at r
  exact r

/-- 3. -/
theorem takesWhatIsNeeded {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) : h.qty ≤ h.held ∧
    contracts h.x' h.m' + h.qty = h.held ∧ (h.x'.side = SIDE_FLAT ↔ h.qty = h.held) ∧
    (h.qty < h.held → let kept : Rat := exactSize h.before h.loser h.market - (h.qty : Rat)
      kept - 1 / (Audit.PARTS : Rat) ≤ exactSize h.after h.loser h.market ∧
        exactSize h.after h.loser h.market ≤ kept) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, s, s', took, added, see, -⟩ := seen done sane op
  obtain ⟨le, -⟩ := amount_rule op am
  exact ⟨le, see.left, see.tidyX.empty.trans see.flat, kept_size done sane⟩

/-- 4. -/
theorem everyPieceHelps {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) : h.x'.side = SIDE_FLAT ∨
    (lacks h.x' < lacks h.x ∧ (h.needed ≤ h.asks.toNat → h.x'.lockedMm = h.x'.cachedMm)) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, -, am, s, s', took, added, see, -⟩ := seen done sane op
  have fine := op.fine
  have run := steps_iff.mpr ⟨b, op.steps⟩
  have helps := TakeoverPiece.takeOver_helps fine.limits fine.mark op.facts.one fine.loser.fit fine.loser.now
    fine.taker.now.quiet run
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  rcases helps with gone | ⟨-, less, full⟩
  · exact .inl (see.tidyX.empty.mpr (nx.numbers.1.trans gone))
  · right
    obtain ⟨-, -, mm, -, lock⟩ := nx.numbers
    unfold lacks
    rw [mm, lock]
    rw [ex] at less
    refine ⟨less, fun all => ?_⟩
    exact full _ _ _ op.steps.held.1 op.steps.smallest op.steps.need (by
      rw [am.needed] at all
      exact UInt64.le_iff_toNat_le.mpr all)

/-- 5. -/
theorem noTinyPieces {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (rest : h.x'.side ≠ SIDE_FLAT) :
    h.smallest ≤ h.qty ∧ h.smallest ≤ contracts h.x' h.m' := by
  obtain ⟨-, left, flat, -⟩ := takesWhatIsNeeded done sane
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, -⟩ := seen done sane op
  obtain ⟨-, -, -, rule⟩ := amount_rule op am
  rcases rule with e | ⟨a, c⟩
  · exact absurd (flat.mpr e) rest
  · exact ⟨a, by omega⟩

/-- Who is taken over has no free money: the lock is short and the portfolio is up to date. -/
theorem free_none {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64}
    {o : Output} {b : Between} (op : Opened h gains other o b) : (portfolioAt h.before h.loser).capital = 0 := by
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have lack := op.steps.allowed
  simp only [Impl.Takeover.allowed, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at lack
  obtain ⟨_, -, _, -, _, -, can⟩ := lack
  rw [Bool.and_eq_true, decide_eq_true_eq, ex] at can
  refine done.upToDate.1.2.2.resolve_right fun all => ?_
  have mem : h.x ∈ positions h.before h.loser := by
    have : h.x = positionAt h.before h.loser h.market := rfl
    rw [this]
    unfold positionAt
    rcases TradeDone.one_record (k := h.market) sane done.records.1 with e | ⟨r, e, mem, -⟩
    · refine absurd ?_ see.some
      rw [this]
      unfold positionAt
      rw [e]
      rfl
    · rw [e]
      exact mem
  have full := all _ mem
  have lt : h.x.lockedMm < h.x.cachedMm := can.1
  rw [full] at lt
  exact absurd lt (UInt64.lt_irrefl _)

/-- What the call did to the cash of both, and to the lock of the loser if it is still short. -/
theorem fee_paid {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let fee := min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m)
    TakeoverText.cash (portfolioAt h.after h.loser) + fee = TakeoverText.cash (portfolioAt h.before h.loser) ∧
    TakeoverText.cash (portfolioAt h.after h.taker) = TakeoverText.cash (portfolioAt h.before h.taker) + fee ∧
    (h.x'.lockedMm < h.x'.cachedMm → h.x'.lockedMm.toNat + fee = h.x.lockedMm.toNat) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, -, am, s, s', took, added, see, fee⟩ := seen done sane op
  intro f
  have ef : f = b.fee.toNat := fee.symm
  rw [ef]
  have p0 : ((inputOf h gains other).p.free = (portfolioAt h.before h.loser).capital ∧
      (inputOf h gains other).p.locked = (portfolioAt h.before h.loser).totalLockedMm) ∧
      (inputOf h gains other).q.free = (portfolioAt h.before h.taker).capital ∧
      (inputOf h gains other).q.locked = (portfolioAt h.before h.taker).totalLockedMm := by
    unfold inputOf TradeDone.purseOf
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨p1, p2⟩, q1, q2⟩ := p0
  have l := op.facts.loser
  have t := op.facts.taker
  have cl := l.cash
  have ct := t.cash
  rw [p1, p2] at cl
  rw [q1, q2] at ct
  have hl := op.loser.header
  have ht := op.taker.header
  unfold TakeoverText.cash
  rw [hl, ht]
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun short => ?_⟩
  -- a lock that is short before and after: there is no free money
  obtain ⟨-, -, mm, -, lock⟩ := nx.numbers
  rw [mm, lock, UInt64.lt_iff_toNat_lt] at short
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ezero : o.p.free = 0 := by
    have same := congrArg (·.mm) l.same
    dsimp only at same
    rcases l.lock.2.2 with e | e
    · rw [e, same] at short
      exact absurd short (Nat.lt_irrefl _)
    · exact e
  have none_ := free_none done sane op
  have locked := l.locked
  rw [p2, ex] at locked
  have xl : (positionOf h.x).lock = h.x.lockedMm := rfl
  rw [xl] at locked
  rw [ezero, none_, show (0 : UInt64).toNat = 0 from rfl] at cl
  rw [lock]
  omega

/-- 6. -/
theorem theFee {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let fee := min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m)
    TakeoverText.cash (portfolioAt h.after h.loser) + fee = TakeoverText.cash (portfolioAt h.before h.loser) ∧
    TakeoverText.cash (portfolioAt h.after h.taker) = TakeoverText.cash (portfolioAt h.before h.taker) + fee :=
  ⟨(fee_paid done sane).1, (fee_paid done sane).2.1⟩

/-- Who is taken over: the lock is short, and the position has units. -/
theorem short_lock {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    h.x.side ≠ SIDE_FLAT ∧ h.x.lockedMm < h.x.cachedMm := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have lack := op.steps.allowed
  simp only [Impl.Takeover.allowed, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at lack
  obtain ⟨_, -, _, -, _, -, can⟩ := lack
  rw [Bool.and_eq_true, decide_eq_true_eq, ex] at can
  exact ⟨see.some, can.1⟩

/-- 7. -/
theorem piecesCostNoMore {h g : Hit} (first : Done h) (second : Done g) (sane : Sane h.before h.pid h.dex)
    (sane' : Sane g.before g.pid g.dex) (next : g.before = h.after) (market : g.market = h.market)
    (loser : g.loser = h.loser) :
    let fees := TakeoverText.cash (portfolioAt h.before h.loser) - TakeoverText.cash (portfolioAt g.after g.loser)
    fees ≤ (h.qty + g.qty) * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4 ∧
    fees * h.held ≤ h.x.lockedMm.toNat * (h.qty + g.qty) := by
  intro fees
  obtain ⟨a1, -, a2⟩ := fee_paid first sane
  obtain ⟨b1, -, -⟩ := fee_paid second sane'
  have start : g.x = h.x' := by
    change positionAt g.before g.loser g.market = positionAt h.after h.loser h.market
    rw [next, market, loser]
  obtain ⟨some, short⟩ := short_lock second sane'
  rw [start] at short some
  have lock := a2 short
  obtain ⟨gains, other, o, b, op⟩ := opened first sane
  obtain ⟨-, -, am, s, s', took, added, see, -⟩ := seen first sane op
  obtain ⟨_, _, _, _, op'⟩ := opened second sane'
  obtain ⟨-, -, am', -⟩ := seen second sane' op'
  obtain ⟨le, -⟩ := amount_rule op am
  obtain ⟨le', one', -⟩ := amount_rule op' am'
  have held' : 0 < g.held := by
    rw [am'.held]
    exact UInt64.lt_iff_toNat_lt.mp op'.steps.held.2
  have held : 0 < h.held := by
    rw [am.held]
    exact UInt64.lt_iff_toNat_lt.mp op.steps.held.2
  have market' : g.m = h.m' := by
    change marketAt g.before g.market = marketAt h.after h.market
    rw [next, market]
  have rules : g.m.markPrice = h.m.markPrice ∧ g.m.liqFeeBps = h.m.liqFeeBps := by
    have e : h.m' = marketWith h.m o.m := op.market.2
    rw [market', e]
    exact ⟨rfl, rfl⟩
  have rest : g.held = h.held - h.qty := by
    have := see.left
    unfold Hit.held at this ⊢
    rw [start, market']
    omega
  rw [start] at b1
  rw [rules.1, rules.2, next, loser] at b1
  have pieces : Takeover.Taken h.m.markPrice.toNat h.m.liqFeeBps.toNat h.x.lockedMm.toNat h.held
      [⟨h.qty, min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
          (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m)⟩,
        ⟨g.qty, min (g.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
          (h.x'.lockedMm.toNat * g.qty / contractsUp h.x' g.m)⟩] := by
    have up : h.held ≤ contractsUp h.x h.m := contracts_le_up _ _
    have up' : g.held ≤ contractsUp h.x' g.m := by
      rw [← start]
      exact contracts_le_up _ _
    refine ⟨held, le, Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_div_left up held),
      by dsimp only; omega, by dsimp only; omega, Nat.min_le_left _ _, ?_, trivial⟩
    have e1 : h.x.lockedMm.toNat - min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
        (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m) = h.x'.lockedMm.toNat := by omega
    dsimp only
    rw [e1, ← rest]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_div_left up' held')
  have all := Takeover.pieces_cost_no_more pieces
  simp only [Takeover.total, Takeover.valueFee, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at all
  have sum : fees = min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m) +
      min (g.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
      (h.x'.lockedMm.toNat * g.qty / contractsUp h.x' g.m) := by
    change TakeoverText.cash _ - TakeoverText.cash (portfolioAt g.after g.loser) = _
    rw [loser]
    generalize min (h.qty * _ / _ * _ / _) _ = f1 at a1 ⊢
    generalize min (g.qty * _ / _ * _ / _) _ = f2 at b1 ⊢
    clear a2 lock pieces all
    omega
  rw [sum]
  exact all

/-- 8. -/
theorem onlyThisPositionMoves {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    h.y'.side = h.x.side ∧ contracts h.y' h.m' = contracts h.y h.m + h.qty ∧
    h.x'.posPnl = h.x.posPnl ∧ h.y'.posPnl = h.y.posPnl ∧
    ∀ p ∈ [h.loser, h.taker], ∀ l, l.market ≠ h.market → (l ∈ positions h.before p ↔ l ∈ positions h.after p) := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, ny, -, s, s', took, added, see, -⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ey : (inputOf h gains other).y = positionOf h.y := read_is _ _ _
  obtain ⟨_, _, _, hand, -⟩ := op.facts.hand
  refine ⟨see.sideY, see.got, ?_, ?_, ?_⟩
  · have e := congrArg (·.unpaid) op.facts.loser.same
    dsimp only at e
    rw [nx.numbers.2.1, e, hand.loser.unpaid, ex]
    rfl
  · have e := congrArg (·.unpaid) op.facts.taker.same
    dsimp only at e
    rw [ny.numbers.2.1, e, hand.taker.unpaid, ey]
    rfl
  · intro p hp l other_
    have same : legsIn h.after p l.market = legsIn h.before p l.market := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact op.loser.others _ other_
      · rw [List.mem_singleton.mp hp]
        exact op.taker.others _ other_
    have is (c : Chain) : l ∈ positions c p ↔ l ∈ legsIn c p l.market := by
      unfold legsIn
      rw [List.mem_filter]
      simp
    rw [is, is, same]

end Percolator.Core.Proofs.TakeoverDone
