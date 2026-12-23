import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.TradeSentence9
import Percolator.Core.Proofs.TradeSentence11

/-!
# The sentences of the trade page (`Audit/Trade`), each from `Done`

`Done d matcher` is what the proof of the program shows of an accepted call; `matcher` is the matcher's account in
Op 23 and empty in Op 11. `Asked` and `Signed` are on the page itself and are shown next to `Done`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradePage

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeDone

variable {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
include done sane

theorem onlyWhatFits : OnlyWhatFits d := TradeDone.onlyWhatFits done sane

theorem positionsMove : PositionsMove d := fun _ mem => (contracts_moved done sane mem).moved

theorem exactCost : ExactCost d := TradeDone.exactCost done sane

theorem moreNeedsAll : MoreNeedsAll d := TradeDone.moreNeedsAll done sane

theorem noHiddenLoss : NoHiddenLoss d := fun p hp => ⟨ready done sane p hp, settled_after done sane p hp⟩

theorem bothGainsOrNone : BothGainsOrNone d := fun _ mem => gains_both_or_none done sane mem

theorem openInterest : OpenInterest d := fun _ mem => (contracts_moved done sane mem).interest

theorem premiumMoves : PremiumMoves d := TradeDone.premiumMoves done sane

theorem moneyIsThere : MoneyIsThere d := TradeDone.moneyIsThere done sane

theorem othersKeepTheirs : OthersKeepTheirs d := TradeDone.othersKeepTheirs done sane

theorem nothingElseChanges : NothingElseChanges d matcher := by
  obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
  exact ⟨written.only, TradeDone.nothingElseChanges done sane⟩

omit sane in
/-- 5, for the maker of Op 23. -/
theorem makerWasUpToDate (op23 : matcher ≠ []) : TradeOp23.MakerWasUpToDate d := done.maker op23

omit done sane

/-- Shares of parts of what is owed add up to at most the whole share. -/
theorem shares_le (a owed : Nat) : ∀ gains : List Nat,
    (gains.map fun x => x * a / owed).sum * owed ≤ gains.sum * a
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (shares_le a owed xs)

theorem share_sum (m : Rec.Market) (gains : List Nat) (le : gains.sum ≤ m.totalPosPnl.toNat) :
    (gains.map fun g => share m g m.totalPosPnl.toNat).sum ≤ funds m := by
  unfold share
  split
  · generalize m.totalPosPnl.toNat = owed at le ⊢
    by_cases zero : owed = 0
    · subst zero
      simp only [Nat.mul_zero, Nat.div_zero, List.map_const', List.sum_replicate_nat, Nat.zero_le]
    refine Nat.le_trans ?_ (Nat.min_le_left (funds m) owed)
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero zero)
    refine Nat.le_trans (shares_le _ owed gains) ?_
    rw [Nat.mul_comm (min _ _)]
    exact Nat.mul_le_mul_right _ le
  · rw [List.map_const']
    simp

theorem sum_flat {α β : Type} (f : β → Nat) (g : α → List β) : ∀ l : List α,
    (l.map fun x => ((g x).map f).sum).sum = ((l.flatMap g).map f).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append_nat, sum_flat f g xs]

/-- 19 needs no call: it holds in every DEX in which what is always true holds. -/
theorem creditIsThere : CreditIsThere := by
  intro c pid dex k sane mk ps once all
  have owed := (sane.1 ps once all k mk).2.2.1
  unfold heldIn at owed
  rw [sum_flat] at owed ⊢
  have := share_sum (marketAt c k) _ owed
  rw [List.map_map] at this
  exact this

end Percolator.Core.Proofs.TradePage
