import Percolator.Core.Audit.Portfolio

/-! The effect half of `op10_refreshLeg_constructive`: what a refresh of a settled portfolio does.

- op10_refreshLeg_constructive: refresh_settled (with `OneOfThemWorks` in Refresh.lean: the call succeeds)

`PositionsStay` (10): the position keeps its market, side and units; only a finished flat position is removed. `UpToDateAfterwards` (2a): the margins are the
current ones. `MarketMoney` (8) with no result: the market record does not change. `OnlyTheseAccounts` (7): no dex. -/
set_option autoImplicit false

namespace WmainOldRefresh
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText

/-- A position that is settled and has no unpaid gain owes nothing, so it is not broke. -/
theorem settled_not_broke {op : UInt8} (r : Call op) (l : Rec.Leg) (gain : l.posPnl = 0)
    (at_index : l.side ≠ SIDE_FLAT → l.entryK = index (r.m l) l.side) : ¬ r.Broke l := by
  have zero : r.result l = 0 := by
    unfold Call.result resultOf
    split
    · rfl
    · rename_i h
      rw [at_index h]
      simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
      have : (0 : Int) ≤ ((most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat) : Int) := Int.natCast_nonneg _
      omega
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [zero, gain]; rfl
  unfold Call.Broke Call.missing Call.debt
  rw [loss]
  simp

theorem refresh_settled (stays : PositionsStay) (current : UpToDateAfterwards) (money : MarketMoney)
    (only : OnlyTheseAccounts) {op : UInt8} (r : Call op) (refresh : r.isRefresh) (ran : r.Happened) (success : r.ok)
    (settled : ∀ l ∈ r.mine, l.posPnl = 0 ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (r.m l) l.side)) :
    r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) ∧ UpToDate r.after r.portfolio.key ∧
    ∀ l ∈ r.mine, marketAt r.after l.market = r.m l ∧
      (¬ r.Done l → ∃ l' ∈ r.mine', l' = { l with entryK := l'.entryK, posPnl := l'.posPnl, lockedMm := l'.lockedMm,
                                                  cachedMm := l'.cachedMm, cachedIm := l'.cachedIm }) := by
  refine ⟨(only r (.inl refresh) success).1, current r (.inl refresh) ran, fun l mine => ?_⟩
  obtain ⟨gain, at_index⟩ := settled l mine
  have whole := settled_not_broke r l gain at_index
  obtain ⟨moved, position⟩ := (stays r (.inl refresh) ran).1 l mine whole
  refine ⟨?_, position⟩
  have zero : r.result l = 0 := by
    unfold Call.result resultOf
    split
    · rfl
    · rename_i h
      rw [at_index h]
      simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
      have : (0 : Int) ≤ ((most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat) : Int) := Int.natCast_nonneg _
      omega
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [zero, gain]; rfl
  have none : r.missing l = 0 := Nat.eq_zero_of_not_pos whole
  have nothing : r.gain l = 0 := by
    unfold Call.gain
    rw [zero, gain]; rfl
  have unpaid : r.paid l = 0 := by
    unfold Call.paid
    rw [nothing]
    simp
  have eqs := money r (.inl refresh) ran l mine
  simp only [loss, none, nothing, unpaid, gain, Nat.zero_min, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
    Nat.zero_sub, UInt64.toNat_zero] at eqs
  obtain ⟨pool, ins, fronted, buffer, total⟩ := eqs
  unfold OnlyMoneyMoved at moved
  rw [UInt64.toNat_inj.mp pool, UInt64.toNat_inj.mp total, UInt64.toNat_inj.mp ins,
    UInt64.toNat_inj.mp fronted] at moved
  exact moved

#print axioms refresh_settled
end WmainOldRefresh
