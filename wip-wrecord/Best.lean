/-!
wip: choosing the best order (L1). `price i` is the price at which slot `i` can answer the ask, 0 if it cannot.
The result is (slot, price), price 0 if no slot can.
-/
set_option autoImplicit false

namespace Percolator.LimitBook

/-- A price is better for the taker: lower when the taker buys, higher when the taker sells. -/
def Better (takerBuys : Bool) (p q : UInt64) : Prop := if takerBuys then p < q else q < p

instance (b : Bool) (p q : UInt64) : Decidable (Better b p q) := by
  unfold Better; infer_instance

/-- Look at one more slot. An equal price keeps the earlier slot. -/
@[inline] def pick (takerBuys : Bool) (best : Nat × UInt64) (i : Nat) (p : UInt64) : Nat × UInt64 :=
  if p ≠ 0 ∧ (best.2 = 0 ∨ Better takerBuys p best.2) then (i, p) else best

def bestOf (takerBuys : Bool) (price : Nat → UInt64) : Nat → Nat × UInt64
  | 0 => (0, 0)
  | n + 1 => pick takerBuys (bestOf takerBuys price n) n (price n)

/-- What `bestOf` over the first `n` slots returns. -/
def IsBest (takerBuys : Bool) (price : Nat → UInt64) (n : Nat) (r : Nat × UInt64) : Prop :=
  (r.2 = 0 ∧ ∀ k < n, price k = 0) ∨
  (r.2 ≠ 0 ∧ r.1 < n ∧ price r.1 = r.2 ∧
    ∀ k < n, price k ≠ 0 → ¬ Better takerBuys (price k) r.2 ∧ (price k = r.2 → r.1 ≤ k))

theorem bestOf_isBest (takerBuys : Bool) (price : Nat → UInt64) (n : Nat) :
    IsBest takerBuys price n (bestOf takerBuys price n) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | succ n ih =>
    show IsBest takerBuys price (n + 1) (pick takerBuys (bestOf takerBuys price n) n (price n))
    generalize bestOf takerBuys price n = r at ih ⊢
    have irrefl : ∀ p : UInt64, ¬ Better takerBuys p p := fun p => by
      unfold Better; split <;> exact UInt64.lt_irrefl p
    have asym : ∀ p q : UInt64, Better takerBuys p q → ¬ Better takerBuys q p := fun p q => by
      unfold Better; split <;> simp only [UInt64.lt_iff_toNat_lt] <;> omega
    have chain : ∀ a b c : UInt64, Better takerBuys a b → ¬ Better takerBuys c b → ¬ Better takerBuys c a ∧ c ≠ a :=
      fun a b c => by
        unfold Better
        rw [Ne, ← UInt64.toNat_inj]
        split <;> simp only [UInt64.lt_iff_toNat_lt] <;> omega
    have cases : ∀ k, k < n + 1 → k < n ∨ k = n := fun k h => by omega
    unfold pick
    split
    next take =>
      obtain ⟨live, wins⟩ := take
      refine Or.inr ⟨live, Nat.lt_succ_self n, rfl, fun k below has => ?_⟩
      rcases cases k below with old | rfl
      · rcases ih with ⟨_, none⟩ | ⟨some, _, _, least⟩
        · exact absurd (none k old) has
        · have won : Better takerBuys (price n) r.2 := wins.resolve_left some
          have := chain _ _ _ won (least k old has).1
          exact ⟨this.1, fun same => absurd same this.2⟩
      · exact ⟨irrefl _, fun _ => Nat.le_refl _⟩
    next keep =>
      rcases ih with ⟨zero, none⟩ | ⟨some, below, at_, least⟩
      · refine Or.inl ⟨zero, fun k h => ?_⟩
        rcases cases k h with old | rfl
        · exact none k old
        · exact Classical.not_not.mp fun has => keep ⟨has, Or.inl zero⟩
      · refine Or.inr ⟨some, Nat.lt_succ_of_lt below, at_, fun k h has => ?_⟩
        rcases cases k h with old | rfl
        · exact least k old has
        · exact ⟨fun better => keep ⟨has, Or.inr better⟩, fun _ => Nat.le_of_lt below⟩

end Percolator.LimitBook
