import Percolator.Core.Proofs.TakeoverExampleCreditRun

/-!
# Takeover example: the taker needs an unpaid gain

The loser is long 10 contracts in market A with a lock of 40 where 50 are needed. The taker has 15 of money and an
unpaid gain of 20 in market C, of which the market can pay half. They take everything that is needed. Afterwards
their money is less than their initial margins, and the position that is left has a full lock.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Credit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut
open Percolator.Core.Audit.TradeOp11.Example (key dex market leg portfolio)


theorem of_any {α : Type} {x : Option α} {f : α → Bool} (h : x.any f = true) : ∃ o, x = some o ∧ f o = true := by
  cases x with
  | none => cases h
  | some o => exact ⟨o, rfl, h⟩

def call_ : TakeoverText.Call := callOf chain asked passed fits

theorem happened : call_.Happened := by
  obtain ⟨o, is, checks⟩ := of_any checked
  exact ⟨(shown fits is (of_decide_eq_true checks)).1, sane⟩

/-! What is read before the call. -/

theorem sizes : call_.hit.qty = call_.hit.needed ∧ call_.hit.needed ≤ call_.hit.asks.toNat ∧
    call_.hit.qty ≠ call_.hit.held ∧ 1_700_000 ≤ call_.hit.qty ∧ call_.hit.qty ≤ 3_000_000 := by
  decide +kernel

theorem before : call_.hit.y = noPosition ∧ call_.hit.x.side = SIDE_LONG ∧ cash call_.taker.before = 15000000 ∧
    contracts call_.hit.y call_.hit.m = 0 := by
  decide +kernel

theorem long_before : call_.hit.m.rawBasisLong = 10000000 ∧
    TradeText.onSide call_.hit.before SIDE_LONG call_.hit.market call_.loser.key = 10000000 ∧
    TradeText.onSide call_.hit.before SIDE_LONG call_.hit.market call_.taker.key = 0 := by
  decide +kernel

theorem terms : call_.hit.m.markPrice = 100000000 ∧ call_.hit.m.imBps = 1000 ∧ call_.hit.m.liqFeeBps = 100 ∧
    call_.hit.m.rawBasisLong ≤ call_.hit.m.oiLong ∧ call_.hit.m.rawBasisShort ≤ call_.hit.m.oiShort := by
  decide +kernel

/-- The sentences give what the example claims, from what is read before the call. So nothing that the call wrote
has to be computed. -/
theorem carried (r : TakeoverText.Call) (happened : r.Happened) (all : r.hit.qty = r.hit.needed)
    (fits_ : r.hit.needed ≤ r.hit.asks.toNat) (some_ : r.hit.qty ≠ r.hit.held) (big : 1700000 ≤ r.hit.qty)
    (long : r.hit.x.side = SIDE_LONG) (money : cash r.taker.before = 15000000)
    (empty : contracts r.hit.y r.hit.m = 0) (mark : r.hit.m.markPrice = 100000000) (imBps : r.hit.m.imBps = 1000)
    (fee : r.hit.m.liqFeeBps = 100) (rawL : r.hit.m.rawBasisLong ≤ r.hit.m.oiLong)
    (rawS : r.hit.m.rawBasisShort ≤ r.hit.m.oiShort) (was : r.hit.m.rawBasisLong = 10000000)
    (held : TradeText.onSide r.hit.before SIDE_LONG r.hit.market r.hit.loser = 10000000)
    (none_ : TradeText.onSide r.hit.before SIDE_LONG r.hit.market r.hit.taker = 0) :
    r.hit.x'.side ≠ SIDE_FLAT ∧ r.hit.x'.lockedMm = r.hit.x'.cachedMm ∧
      cash r.taker.after < TradeText.initialMargins r.after r.taker.key := by
  have left : r.hit.x'.side ≠ SIDE_FLAT := fun flat =>
    some_ ((Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded r happened).2.2.2.mp flat)
  have full := ((Percolator.Core.Proofs.TakeoverCalls.everyPieceHelps r happened).resolve_left left).2 fits_
  refine ⟨left, full, ?_⟩
  have paid := (Percolator.Core.Proofs.TakeoverCalls.theFee r happened).2
  obtain ⟨side, -, -, more, -⟩ := Percolator.Core.Proofs.TakeoverCalls.onlyThisPositionMoves r happened
  rw [long] at side
  have open_ : r.hit.y'.side ≠ SIDE_FLAT := by
    rw [side]
    decide
  obtain ⟨mem, at_⟩ := held_one (c := r.hit.after) (p := r.hit.taker) (k := r.hit.market) open_
  have stays := Percolator.Core.Proofs.TakeoverCalls.marketStays r happened
  have booked : r.hit.y'.rawBasis.toNat ≤ r.hit.m'.rawBasisLong.toNat := by
    have sum := stays.2.2.2.2.1
    have mine : Positions.units SIDE_LONG r.hit.y' ≤
        TradeText.onSide r.hit.after SIDE_LONG r.hit.market r.hit.taker :=
      le_sum (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, decide_eq_true at_⟩))
    unfold Positions.units at mine
    rw [ite_eq_left side] at mine
    change r.hit.m'.rawBasisLong.toNat + TradeText.onSide r.hit.before SIDE_LONG r.hit.market r.hit.loser +
      TradeText.onSide r.hit.before SIDE_LONG r.hit.market r.hit.taker = r.hit.m.rawBasisLong.toNat +
      TradeText.onSide r.hit.after SIDE_LONG r.hit.market r.hit.loser +
      TradeText.onSide r.hit.after SIDE_LONG r.hit.market r.hit.taker at sum
    rw [held, none_, was] at sum
    simp only [UInt64.reduceToNat] at sum
    omega
  have uncut_ : sideUnits r.hit.y' r.hit.m' ≤ sideContracts r.hit.y' r.hit.m' :=
    uncut happened rawL rawS _
  have units : r.hit.qty ≤ r.hit.y'.rawBasis.toNat + 1 := by
    have count : contracts r.hit.y' r.hit.m' = r.hit.y'.rawBasis.toNat := by
      unfold contracts
      exact ite_eq_left uncut_
    rw [empty, count] at more
    omega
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
  have value : r.hit.y'.rawBasis.toNat * 10 ≤ im r.hit.y' r.hit.m' := by
    have positive : r.hit.y'.rawBasis ≠ 0 := fun zero => by
      rw [zero] at units
      simp only [UInt64.reduceToNat] at units
      omega
    have filled : sideUnits r.hit.y' r.hit.m' = r.hit.m'.rawBasisLong := by
      unfold sideUnits
      rw [side]
      rfl
    have up : contractsUp r.hit.y' r.hit.m' = r.hit.y'.rawBasis.toNat := by
      have nonzero : r.hit.y'.rawBasis.toNat ≠ 0 := fun zero => positive (UInt64.toNat_inj.mp zero)
      have some_ : (sideUnits r.hit.y' r.hit.m').toNat ≠ 0 := by
        rw [filled]
        omega
      have le := UInt64.le_iff_toNat_le.mp uncut_
      unfold contractsUp
      rw [ite_eq_right some_, ite_eq_left le]
    unfold im marginNeeded
    rw [up, ite_eq_right positive, ite_eq_left uncut_, same.1, same.2]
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
  obtain ⟨-, long, money, empty⟩ := before
  obtain ⟨mark, imBps, fee, rawL, rawS⟩ := terms
  obtain ⟨was, held, none_⟩ := long_before
  exact ⟨call_, happened, all,
    carried call_ happened all fits_ some_ big long money empty mark imBps fee rawL rawS was held none_⟩

end Percolator.Core.Proofs.TakeoverExample.Credit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Credit."
