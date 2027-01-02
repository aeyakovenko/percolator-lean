import Percolator.Core.Proofs.TakeoverExampleCreditRun

/-!
# Takeover example: the taker needs an unpaid gain

The loser is long 10 contracts in market A with a lock of 40 where 50 are needed. The taker has 15 of money and an
unpaid gain of 20 in market C, which owes 40 and has 20: what it has beyond what it owes others is nothing, so a
refresh pays them none of it. They take everything that is needed. Afterwards
their money is less than their initial margins, and the position that is left has a full lock.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Credit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def call_ : TakeoverText.Call := callOf chain asked passed fits

theorem happened : call_.Happened := by
  obtain ⟨o, is, checks⟩ := of_any checked
  exact ⟨(shown fits is (of_decide_eq_true checks)).1, sane⟩

/-! What is read before the call. -/

theorem sizes : call_.hit.qty = call_.hit.needed ∧ call_.hit.needed ≤ call_.hit.asks.toNat ∧
    call_.hit.qty ≠ call_.hit.held ∧ 1_700_000 ≤ call_.hit.qty ∧ call_.hit.qty ≤ 3_000_000 := by
  decide +kernel

theorem before : call_.hit.x.side = SIDE_LONG ∧ cash call_.taker.before = 15000000 ∧
    contracts call_.hit.y call_.hit.m = 0 := by
  decide +kernel

theorem terms : call_.hit.m.markPrice = 100000000 ∧ call_.hit.m.imBps = 1000 ∧ call_.hit.m.liqFeeBps = 100 := by
  decide +kernel

/-- Whole contracts, rounded down, are no more than rounded up. -/
theorem down_up (l : Rec.Leg) (m : Rec.Market) : contracts l m ≤ contractsUp l m := by
  unfold contracts contractsUp divUp
  split
  · next zero =>
    rcases zero with zero | zero
    · rw [zero, Nat.zero_div]
      exact Nat.le_refl _
    · rw [zero, Nat.div_zero]
      exact Nat.le_refl _
  · exact Nat.div_le_div_right (by omega)

/-- The sentences give what the example claims, from what is read before the call. So nothing that the call wrote
has to be computed. -/
theorem carried (r : TakeoverText.Call) (happened : r.Happened) (all : r.hit.qty = r.hit.needed)
    (fits_ : r.hit.needed ≤ r.hit.asks.toNat) (some_ : r.hit.qty ≠ r.hit.held) (big : 1700000 ≤ r.hit.qty)
    (long : r.hit.x.side = SIDE_LONG) (money : cash r.taker.before = 15000000)
    (empty : contracts r.hit.y r.hit.m = 0) (mark : r.hit.m.markPrice = 100000000) (imBps : r.hit.m.imBps = 1000)
    (fee : r.hit.m.liqFeeBps = 100) :
    r.hit.x'.side ≠ SIDE_FLAT ∧ r.hit.x'.lockedMm = r.hit.x'.cachedMm ∧
      cash r.taker.after < TradeText.initialMargins r.after r.taker.key := by
  have left : r.hit.x'.side ≠ SIDE_FLAT := fun flat =>
    some_ ((Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded r happened).2.2.1.mp flat)
  have full := ((Percolator.Core.Proofs.TakeoverCalls.everyPieceHelps r happened).resolve_left left).2 fits_
  refine ⟨left, full, ?_⟩
  have paid := (Percolator.Core.Proofs.TakeoverCalls.theFee r happened).2
  obtain ⟨side, more, -⟩ := Percolator.Core.Proofs.TakeoverCalls.onlyThisPositionMoves r happened
  rw [long] at side
  have open_ : r.hit.y'.side ≠ SIDE_FLAT := by
    rw [side]
    decide
  obtain ⟨mem, at_⟩ := held_one (c := r.hit.after) (p := r.hit.taker) (k := r.hit.market) open_
  have stays := Percolator.Core.Proofs.TakeoverCalls.marketStays r happened
  have count : contracts r.hit.y' r.hit.m' = r.hit.qty := by
    rw [empty, Nat.zero_add] at more
    exact more
  have same : r.hit.m'.markPrice = 100000000 ∧ r.hit.m'.imBps = 1000 := by
    have is := stays.1
    constructor
    · rw [is]
      exact mark
    · rw [is]
      exact imBps
  have one : im r.hit.y' r.hit.m' ≤ TradeText.initialMargins r.hit.after r.hit.taker := by
    unfold TradeText.initialMargins
    refine le_sum (List.mem_map.mpr ⟨r.hit.y', List.mem_filter.mpr ⟨mem, decide_eq_true open_⟩, ?_⟩)
    exact congrArg (fun k => im r.hit.y' (marketAt r.hit.after k)) at_
  have value : r.hit.qty * 10 ≤ im r.hit.y' r.hit.m' := by
    have positive : r.hit.y'.qty ≠ 0 := fun zero => by
      unfold contracts at count
      rw [zero] at count
      simp only [UInt64.reduceToNat, Nat.zero_mul, Nat.zero_div] at count
      omega
    have up : r.hit.qty ≤ contractsUp r.hit.y' r.hit.m' := count ▸ down_up _ _
    unfold im marginNeeded
    rw [ite_eq_right positive, same.1, same.2]
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    have scale : POS_SCALE.toNat = 1000000 := rfl
    have bps : BPS_DEN.toNat = 10000 := rfl
    simp only [UInt64.reduceToNat, scale, bps, divUp]
    split <;> split <;> omega
  have least : cash r.taker.after ≤ 15000000 + r.hit.qty := by
    rw [paid, money, mark, fee]
    refine Nat.add_le_add_left (Nat.le_trans (Nat.min_le_left _ _) ?_) _
    simp only [UInt64.reduceToNat]
    omega
  change _ < TradeText.initialMargins r.hit.after r.hit.taker
  omega

/-- Everything needed is taken, and the taker can carry it only with the unpaid gain. -/
theorem example_ : ∃ r : TakeoverText.Call, r.Happened ∧ r.hit.qty = r.hit.needed ∧ r.hit.x'.side ≠ SIDE_FLAT ∧
    r.hit.x'.lockedMm = r.hit.x'.cachedMm ∧ cash r.taker.after < TradeText.initialMargins r.after r.taker.key := by
  obtain ⟨all, fits_, some_, big, -⟩ := sizes
  obtain ⟨long, money, empty⟩ := before
  obtain ⟨mark, imBps, fee⟩ := terms
  exact ⟨call_, happened, all,
    carried call_ happened all fits_ some_ big long money empty mark imBps fee⟩

end Percolator.Core.Proofs.TakeoverExample.Credit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Credit."
