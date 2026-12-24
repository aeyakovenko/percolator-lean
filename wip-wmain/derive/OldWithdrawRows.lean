import Percolator.Core.Proofs.WithdrawExample
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.WithdrawMargin

/-!
A withdrawal leaves the initial margin, on every chain that Core has reached: at the market's price now, of every open
position, and about the chain after the call. The one premise about the chain is `Reached`. Compiled on
core-386-wwalk-table 32d3a3e7.

WithdrawCollateralIMReachable: `withdraw_leaves_initial_margin`
-/
set_option autoImplicit false

namespace OldWithdrawRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Withdraw Percolator.Core.Proofs

theorem margins_le (im : Rec.Leg → Nat) (place : Nat → Rec.Leg) : ∀ js : List Nat,
    (∀ l ∈ js.map place, l.active ≠ 0 → l.side ≠ SIDE_FLAT → im l = l.cachedIm.toNat) →
    ((((js.map place).filter (·.active ≠ 0)).filter (·.side ≠ SIDE_FLAT)).map im).sum ≤
      (js.map fun j => if (place j).active = 0 then 0 else (place j).cachedIm.toNat).sum
  | [], _ => Nat.le_refl 0
  | j :: js, eq => by
    have rest := margins_le im place js fun l mem => eq l (List.mem_cons_of_mem _ mem)
    rw [List.map_cons, List.map_cons, List.sum_cons]
    by_cases active : (place j).active = 0
    · rw [List.filter_cons_of_neg (by simpa using active), ite_eq_left active]
      omega
    rw [List.filter_cons_of_pos (by simpa using active), ite_eq_right active]
    by_cases flat : (place j).side = SIDE_FLAT
    · rw [List.filter_cons_of_neg (by simpa using flat)]
      omega
    rw [List.filter_cons_of_pos (by simpa using flat), List.map_cons, List.sum_cons,
      eq (place j) List.mem_cons_self active flat]
    omega

/-- The margins that the open positions need are at most the sum of the margins stored in them. -/
theorem margins_stored (im : Rec.Leg → Nat) (data : ByteArray)
    (eq : ∀ l ∈ ((List.range 8).map (positionIn data)).filter (·.active ≠ 0), l.side ≠ SIDE_FLAT →
      im l = l.cachedIm.toNat) :
    (((((List.range 8).map (positionIn data)).filter (·.active ≠ 0)).filter (·.side ≠ SIDE_FLAT)).map im).sum ≤
      sumOf Rec.Leg.cachedIm data :=
  margins_le im (positionIn data) (List.range 8) fun l mem active =>
    eq l (List.mem_filter.mpr ⟨mem, decide_eq_true active⟩)

theorem untouched {old new : Chain} {k : Pubkey} (same : new.acctOrEmpty k = old.acctOrEmpty k) :
    (removeEmptied old new).acctOrEmpty k = old.acctOrEmpty k := by
  refine Eq.trans ?_ same
  cases get : new.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
  | some a =>
    have here : new.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    have kept : ¬ (a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)) := by
      rintro ⟨-, changed⟩
      rw [same] at changed
      exact changed ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [Chain.acctOrEmpty, removeEmptied, get] at kept ⊢
    rw [ite_eq_right kept]

/-- The page says it now (sentence 9), so it is that sentence. -/
theorem withdraw_leaves_initial_margin : LeavesTheInitialMargin := Percolator.Core.Proofs.Withdraw.promises.2.2.2.2.2.2.2.2.1

end OldWithdrawRows

#print axioms OldWithdrawRows.withdraw_leaves_initial_margin
