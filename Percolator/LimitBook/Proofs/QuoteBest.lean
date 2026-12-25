import Percolator.LimitBook.Impl.Quote

/-!
# `bestE` finds the best price
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator

/-- What `bestE` returns. -/
def IsBest (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) (n : Nat) (r : Nat × UInt64) : Prop :=
  (∀ k < n, ∃ v, price k = .ok v) ∧
  ((r.2 = 0 ∧ ∀ k < n, price k = .ok 0) ∨
   (r.2 ≠ 0 ∧ r.1 < n ∧ price r.1 = .ok r.2 ∧
    ∀ k < n, ∀ v, price k = .ok v → v ≠ 0 → ¬ BetterU takerBuys v r.2 ∧ (v = r.2 → r.1 ≤ k)))

theorem bestE_isBest (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) (n : Nat) (r : Nat × UInt64)
    (ran : bestE takerBuys price n = .ok r) : IsBest takerBuys price n r := by
  induction n generalizing r with
  | zero =>
    cases ran
    exact ⟨fun k h => absurd h (Nat.not_lt_zero k), .inl ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩⟩
  | succ n ih =>
    unfold bestE at ran
    cases before : bestE takerBuys price n with
    | error e => rw [before] at ran; exact nomatch ran
    | ok b =>
    cases here : price n with
    | error e => rw [before, here] at ran; exact nomatch ran
    | ok p =>
    rw [before, here] at ran
    replace ran : pick takerBuys b n p = r := Except.ok.inj ran
    obtain ⟨all, found⟩ := ih b before
    have cases : ∀ k, k < n + 1 → k < n ∨ k = n := fun k h => by omega
    have allNext : ∀ k < n + 1, ∃ v, price k = .ok v := fun k h => by
      rcases cases k h with old | rfl
      · exact all k old
      · exact ⟨p, here⟩
    refine ⟨allNext, ?_⟩
    have irrefl : ∀ v : UInt64, ¬ BetterU takerBuys v v := fun v => by
      unfold BetterU; split <;> exact UInt64.lt_irrefl v
    have asym : ∀ v w : UInt64, BetterU takerBuys v w → ¬ BetterU takerBuys w v := fun v w => by
      unfold BetterU; split <;> simp only [UInt64.lt_iff_toNat_lt] <;> omega
    have chain : ∀ x y z : UInt64, BetterU takerBuys x y → ¬ BetterU takerBuys z y →
        ¬ BetterU takerBuys z x ∧ z ≠ x := fun x y z => by
      unfold BetterU
      split <;> simp only [UInt64.lt_iff_toNat_lt] <;> intro h1 h2 <;>
        exact ⟨by omega, fun same => by rw [same] at h2; omega⟩
    subst ran
    unfold pick
    split
    next take =>
      obtain ⟨live, wins⟩ := take
      refine .inr ⟨live, Nat.lt_succ_self n, here, fun k below v at_ has => ?_⟩
      rcases cases k below with old | rfl
      · rcases found with ⟨_, none⟩ | ⟨some_, _, _, least⟩
        · rw [none k old] at at_
          exact absurd (Except.ok.inj at_).symm has
        · have won : BetterU takerBuys p b.2 := wins.resolve_left some_
          have := chain _ _ _ won (least k old v at_ has).1
          exact ⟨this.1, fun same => absurd same this.2⟩
      · rw [here] at at_
        cases at_
        exact ⟨irrefl _, fun _ => Nat.le_refl _⟩
    next keep =>
      rcases found with ⟨zero, none⟩ | ⟨some_, below, at_, least⟩
      · refine .inl ⟨zero, fun k h => ?_⟩
        rcases cases k h with old | rfl
        · exact none k old
        · rw [here]
          by_cases z : p = 0
          · rw [z]
          · exact absurd ⟨z, .inl zero⟩ keep
      · refine .inr ⟨some_, Nat.lt_succ_of_lt below, at_, fun k h v atk has => ?_⟩
        rcases cases k h with old | rfl
        · exact least k old v atk has
        · rw [here] at atk
          cases atk
          refine ⟨fun wins => keep ⟨has, .inr wins⟩, fun _ => Nat.le_of_lt below⟩

end Percolator.LimitBook
