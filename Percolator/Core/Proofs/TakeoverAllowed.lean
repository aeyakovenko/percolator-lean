import Percolator.Core.Proofs.TakeoverTaker
import Percolator.Core.Proofs.TakeoverKeeps

/-! # Sentence 1, the part about the numbers: only a position that may be taken is taken -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Hit lacks)
open Percolator.Core.Proofs.TradeDone (positionOf purseOf read)
open Percolator.Core.Proofs.TakeoverSteps (Output Between)

theorem purse_is (c : Chain) (p : Pubkey) : (purseOf c p).free = (portfolioAt c p).capital ∧
    (purseOf c p).locked = (portfolioAt c p).totalLockedMm ∧ (purseOf c p).allMm = (portfolioAt c p).totalMm :=
  ⟨rfl, rfl, rfl⟩

attribute [local irreducible] TradeDone.read TradeDone.purseOf TakeoverText.positionAt marketAt portfolioAt

/-- `allowed` says yes only to a short lock where the money and the gains do not cover the margins, or where this
    position alone is below three fifths of its margin. -/
theorem allowed_says {p : Impl.TradeFill.Purse} {x : Impl.TradeFill.Position} {gains : UInt64}
    (h : (Impl.Takeover.allowed p x gains).eval = .ok true) : x.lock < x.mm ∧
    (p.free.toNat + p.locked.toNat + gains.toNat < p.allMm.toNat ∨
      p.free.toNat + x.lock.toNat + x.unpaid.toNat < x.mm.toNat * 3 / 5) := by
  simp only [Impl.Takeover.allowed, Impl.Takeover.floorOf, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at h
  obtain ⟨all, h1, reach, h2, limit, h3, h⟩ := h
  obtain ⟨-, -, e1⟩ := DslArith.checkedAdd_exact h1
  obtain ⟨-, -, e2⟩ := DslArith.checkedAdd_exact h2
  have e3 : limit.toNat = x.mm.toNat * 3 / 5 := (DslArith.mulDivFloor_exact h3).2.2.1
  have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
  have b1 := all.toNat_lt
  have b2 := reach.toNat_lt
  have b3 := p.allMm.toNat_lt
  have b4 := x.mm.toNat_lt
  have s1 := Settle.sub_toNat (a := Impl.Settle.most) (b := all) (by omega)
  have s2 := Settle.sub_toNat (a := Impl.Settle.most) (b := reach) (by omega)
  have l1 := Settle.least_toNat gains (Impl.Settle.most - all)
  have l2 := Settle.least_toNat x.unpaid (Impl.Settle.most - reach)
  have a1 := Settle.add_toNat (a := all) (b := Impl.Settle.least gains (Impl.Settle.most - all)) (by omega)
  have a2 := Settle.add_toNat (a := reach) (b := Impl.Settle.least x.unpaid (Impl.Settle.most - reach)) (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, h.2.imp ?_ ?_⟩ <;> intro k <;> rw [UInt64.lt_iff_toNat_lt] at k <;> omega

/-- After a piece that is less than everything needed, a position is left: it is written at the side's factor and
    its margin is stored. -/
theorem rest_kept {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64}
    {o : Output} {b : Between} (op : Opened h gains other o b) (more : b.qty ≠ b.need) :
    h.qty < h.held ∧ sideFactor h.x' h.m' = sideFactor h.x h.m ∧
    b.x.mm.toNat = marginNeeded h.rest h.m h.m.mmBps ∧ h.x'.cachedMm = b.x.mm := by
  obtain ⟨nx, -, am, s, s', took, added, see, -⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  obtain ⟨-, -, ⟨qIs, qLe, -⟩, -, -⟩ := op.facts
  have needLe : b.need.toNat ≤ b.held.toNat := by
    rcases TakeoverPiece.needed_ok op.steps.need with e | ⟨_, -, -, -, k⟩
    · rw [e]
      exact Nat.le_refl _
    · omega
  have qtyNeed : b.qty.toNat ≤ b.need.toNat := by omega
  have less : h.qty < h.held := by
    rw [am.qty, am.held]
    refine Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp qLe) fun e => more ?_
    exact UInt64.toNat_inj.mp (by omega)
  have some : h.x'.qty ≠ 0 := fun e => by
    have := see.flat.mp e
    omega
  -- what is left is written at the side, and its margin is stored
  have live : h.x'.side ≠ SIDE_FLAT := fun e => some (see.tidyX.empty.mp e)
  have member : h.x' ∈ positions h.after h.loser := by
    have here := op.loser.here
    unfold TradeDone.Stored at here
    split at here
    · refine absurd ?_ some
      unfold Hit.x' TakeoverText.positionAt
      rw [here]
      rfl
    · obtain ⟨l, e, -⟩ := here
      have eq : h.x' = l := by
        unfold Hit.x' TakeoverText.positionAt
        rw [e]
        rfl
      have mem : l ∈ Audit.TradeText.legsIn h.after h.loser h.market := e ▸ List.mem_cons_self
      exact eq ▸ (List.mem_filter.mp mem).1
  have settled := (settled_after done sane h.loser List.mem_cons_self h.x' member live).2.1
  have place : h.x'.market = h.market := by
    have here := op.loser.here
    unfold TradeDone.Stored at here
    split at here
    · refine absurd ?_ some
      unfold Hit.x' TakeoverText.positionAt
      rw [here]
      rfl
    · obtain ⟨l, e, holds⟩ := here
      have eq : h.x' = l := by
        unfold Hit.x' TakeoverText.positionAt
        rw [e]
        rfl
      exact eq ▸ holds.place.2.1
  rw [place] at settled
  obtain ⟨long, short, legs, now⟩ := market_counts done sane
  have side : h.x'.side = h.x.side := by rw [see.sideX, ite_eq_right some]
  have sameFactor : sideFactor h.x' h.m' = sideFactor h.x h.m := by
    unfold sideFactor Hit.m'
    rw [side, now]
  have qtyIs : h.x'.qty = h.rest.qty := by
    change _ = (h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat - h.qty * Audit.PARTS).toUInt64
    rw [← see.parts less, Nat.add_sub_cancel]
    exact UInt64.ofNat_toNat.symm
  have factorIs : h.x'.factor = sideFactor h.x h.m := by
    rw [← sameFactor]
    exact ((see.newX.resolve_left some).2).symm
  have margin : Positions.mm h.x' (marketAt h.after h.market) = marginNeeded h.rest h.m h.m.mmBps := by
    have rest : marginNeeded h.x' h.m h.m.mmBps = marginNeeded h.rest h.m h.m.mmBps := by
      unfold marginNeeded contractsUp
      rw [qtyIs, factorIs, show sideFactor h.x' h.m = sideFactor h.x h.m by unfold sideFactor; rw [side],
        show sideFactor h.rest h.m = sideFactor h.x h.m from rfl,
        show h.rest.factor = sideFactor h.x h.m from rfl]
    have f : sideFactor h.x' (marketAt h.after h.market) = sideFactor h.x' h.m := by
      unfold sideFactor
      rw [now]
    rw [← rest]
    unfold Positions.mm marginNeeded contractsUp
    rw [f, now]
  have stored : h.x'.cachedMm = b.x.mm := by
    have e := congrArg (·.mm) op.facts.loser.same
    dsimp only at e
    rw [nx.numbers.2.2.1, e]
  exact ⟨less, sameFactor, by rw [← stored, settled, margin], stored⟩
/-- After a piece that is less than everything needed, the lock without the fee lacks what the page says. -/
theorem after_needed {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64}
    {o : Output} {b : Between} (op : Opened h gains other o b) (more : b.qty ≠ b.need) :
    h.neededAfter ≤ h.needed - h.qty := by
  obtain ⟨-, -, mmIs, -⟩ := rest_kept done sane op more
  obtain ⟨-, -, am, s, s', took, added, see, fee⟩ := seen done sane op
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  obtain ⟨-, -, ⟨qIs, qLe, -⟩, fits, -⟩ := op.facts
  rw [ex] at fits
  obtain ⟨still, stillRun, rule⟩ := op.steps.still
  have smaller := rule.resolve_left more
  have needLe : b.need.toNat ≤ b.held.toNat := by
    rcases TakeoverPiece.needed_ok op.steps.need with e | ⟨_, -, -, -, k⟩
    · rw [e]
      exact Nat.le_refl _
    · omega
  have qtyNeed : b.qty.toNat ≤ b.need.toNat := by omega
  have feeIs : h.fee = b.fee.toNat := by
    unfold Hit.fee
    exact fee.symm
  have lockIs : (positionOf h.x).lock = h.x.lockedMm := rfl
  have e0 : (inputOf h gains other).x.lock = h.x.lockedMm := by rw [ex, lockIs]
  rw [e0] at stillRun
  have enough : b.fee ≤ h.x.lockedMm := by
    rw [lockIs] at fits
    exact UInt64.le_iff_toNat_le.mpr fits
  have side_ : (inputOf h gains other).side = sideOfHit h :=
    input_side gains other (tidy sane done.records.1 _) see.some
  have small := op.steps.smallest
  rw [side_] at small stillRun
  obtain ⟨hm, hm', bound⟩ := held_bound op
  have after := after_words hm hm' bound small am.held am.qty qLe feeIs enough mmIs stillRun
  have sub := Settle.sub_toNat (a := b.need) (b := b.qty) qtyNeed
  rw [UInt64.le_iff_toNat_le, sub, ← after, ← am.needed, ← am.qty] at smaller
  exact smaller

/-- What is needed right after a piece is what the page computes before it. -/
theorem next_needed {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (more : h.qty < h.needed) :
    ({ h with before := h.after } : Hit).needed = h.neededAfter := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨nx, -, am, s, s', took, added, see, fee⟩ := seen done sane op
  have ne : b.qty ≠ b.need := fun e => by
    rw [am.qty, am.needed, e] at more
    exact Nat.lt_irrefl _ more
  obtain ⟨less, sameFactor, mmIs, stored⟩ := rest_kept done sane op ne
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ep : (inputOf h gains other).p = purseOf h.before h.loser := rfl
  have moved := op.facts.loser
  have cash := moved.cash
  have locked := moved.locked
  have top := moved.lock
  rw [ep, (purse_is h.before h.loser).1, free_none done sane op, (purse_is h.before h.loser).2.1] at cash
  rw [ex, ep, (purse_is h.before h.loser).2.1] at locked
  have xl : (positionOf h.x).lock = h.x.lockedMm := rfl
  rw [xl] at locked
  have lock' : h.x'.lockedMm = o.x.lock := nx.numbers.2.2.2.2
  have feeIs : h.fee = b.fee.toNat := by
    unfold Hit.fee
    exact fee.symm
  -- the lock after the piece lacks what the page subtracts
  have short : lacks h.x' = marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee) := by
    have le : o.x.lock.toNat ≤ b.x.mm.toNat := top.2.1
    have eq : b.x.mm.toNat - o.x.lock.toNat =
        marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee) := by
      rw [← mmIs, feeIs]
      rw [show (0 : UInt64).toNat = 0 from rfl] at cash
      rcases top.2.2 with full | none_
      · rw [full] at locked ⊢
        omega
      · rw [none_, show (0 : UInt64).toNat = 0 from rfl] at cash
        omega
    unfold lacks
    rw [stored, lock']
    exact eq
  obtain ⟨long, short_, legs, now⟩ := market_counts done sane
  have rules : h.m'.markPrice = h.m.markPrice ∧ h.m'.mmBps = h.m.mmBps ∧ h.m'.liqFeeBps = h.m.liqFeeBps ∧
      h.m'.minMm = h.m.minMm := by
    rw [show h.m' = _ from now]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨price, rate, paid, least_⟩ := rules
  have worth : ∀ money bps, ({ h with before := h.after } : Hit).worth money bps = h.worth money bps := by
    intro money bps
    unfold Hit.worth
    rw [show ({ h with before := h.after } : Hit).m = h.m' from rfl, price]
  have toFill : ∀ lacking, ({ h with before := h.after } : Hit).toFill lacking = h.toFill lacking := by
    intro lacking
    unfold Hit.toFill Hit.rounding
    rw [worth, show ({ h with before := h.after } : Hit).m = h.m' from rfl,
      show ({ h with before := h.after } : Hit).x = h.x' from rfl, sameFactor, price, rate, paid]
  have held : ({ h with before := h.after } : Hit).held = h.held - h.qty := by
    have := see.left
    change contracts h.x' h.m' = _
    omega
  -- a piece was left, so the margin rate is above the fee rate and the smallest piece does not depend on the position
  have real : ¬ h.m.mmBps ≤ h.m.liqFeeBps := fun none_ => by
    obtain ⟨-, one, rule, -⟩ := amount_rule op am
    have whole : h.smallest = h.held := by
      unfold Hit.smallest
      rw [ite_eq_left none_]
    rcases rule with e | ⟨-, k⟩
    · omega
    · omega
  have smallest : ({ h with before := h.after } : Hit).smallest = h.smallest := by
    unfold Hit.smallest
    rw [worth, toFill, show ({ h with before := h.after } : Hit).m = h.m' from rfl, rate, paid, least_,
      ite_eq_right real, ite_eq_right real]
  have enough : ({ h with before := h.after } : Hit).enough =
      h.toFill (marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee)) := by
    unfold Hit.enough
    rw [toFill, show ({ h with before := h.after } : Hit).x = h.x' from rfl, short]
  unfold Hit.needed Hit.neededAfter
  dsimp only
  rw [held, smallest, enough]

/-- **However many takeovers there are**: after a piece, what is needed fell by at least the piece. -/
theorem together {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (more : h.qty < h.needed) :
    ({ h with before := h.after } : Hit).needed ≤ h.needed - h.qty := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, -⟩ := seen done sane op
  have ne : b.qty ≠ b.need := fun e => by
    rw [am.qty, am.needed, e] at more
    exact Nat.lt_irrefl _ more
  rw [next_needed done sane more]
  exact after_needed done sane op ne

/-- 1, the numbers. -/
theorem onlyIf {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let l := portfolioAt h.before h.loser
    h.m.status = STATUS_ACTIVE ∧ Young h.before h.m ∧ Priced h.before h.taker ∧
    (h.x.side ≠ SIDE_FLAT ∧ h.x.lockedMm < h.x.cachedMm ∧
      (TakeoverText.cash l + h.gains h.loser < l.totalMm.toNat ∨
        l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5)) ∧
    0 < h.held ∧ (h.y.side = SIDE_FLAT ∨ h.y.side = h.x.side) ∧
    (h.qty = h.needed ∨
      (h.smallest ≤ h.qty ∧ h.smallest ≤ (h.held - h.qty) / 2 ∧ h.neededAfter ≤ h.needed - h.qty)) := by
  intro l
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, s, s', took, added, see, -⟩ := seen done sane op
  obtain ⟨-, -, rule, -⟩ := amount_rule op am
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ep : (inputOf h gains other).p = purseOf h.before h.loser := rfl
  obtain ⟨short, why⟩ := allowed_says op.steps.allowed
  rw [ex] at short why
  obtain ⟨p1, p2, p3⟩ := purse_is h.before h.loser
  rw [ep, p1, p2, p3] at why
  change l.capital.toNat + l.totalLockedMm.toNat + gains.toNat < l.totalMm.toNat ∨
    l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5 at why
  have some : 0 < h.held := by
    rw [am.held]
    exact UInt64.lt_iff_toNat_lt.mp op.steps.held.2
  have gainsAre := op.gainsAre
  have bound := l.totalMm.toNat_lt
  have money : TakeoverText.cash l + h.gains h.loser < l.totalMm.toNat ∨
      l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5 := by
    rcases why with a | a
    · left
      unfold TakeoverText.cash
      omega
    · right
      exact a
  refine ⟨done.active.1, op.young.1, op.young.2, ⟨see.some, short, money⟩, some, see.before, ?_⟩
  by_cases all : b.qty = b.need
  · exact .inl (by rw [am.qty, am.needed, all])
  rcases rule with e | k
  · exact .inl e
  · exact .inr ⟨k.1, k.2, after_needed done sane op all⟩

end Percolator.Core.Proofs.TakeoverDone
