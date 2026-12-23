import Percolator.Oracle.Impl.AdapterCrankPlan

/-! The new adapter step is the old `computeCrankStep`, for a price above 0 and a market that has a
price. Goes with the old text when the adapter lands. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterStepOld

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

def out (u : Update) : UInt64 × UInt8 × UInt64 := (u.mark, u.fundSign, u.fund)

theorem step_eq (m : CrankMarket) (target fundBps slot : UInt64) (s : SvmState)
    (tpos : 0 < target.toNat) (priced : m.mark ≠ 0) :
    computeCrankStep m.mark target m.maxMove fundBps m.fundCfg slot m.lastSlot m.empty s =
      (out <$> (step m target fundBps slot).run) s := by
  unfold computeCrankStep step
  rw [show (m.mark == 0) = false by simpa using priced, Bool.or_false]
  cases m.empty
  · simp only [Scalar.ite, Bool.false_eq_true, ↓reduceIte]
    have hr : ∀ (b : Bool) (x y : Scalar UInt64), (Scalar.ite b x y).run = if b then x.run else y.run := fun _ _ _ => rfl
    change _ = (out <$> ((Scalar.bind _ _).run)) s
    simp only [Scalar.bind, Scalar.mulDiv, Scalar.pure, map_bind]
    apply congrFun
    refine congrArg _ (funext fun al => ?_)
    have fin : ∀ (mk : UInt64) (sg : UInt8) (f : UInt64) (s : SvmState),
        (if (f == 0) = true then (Pure.pure (mk, 0, 0) : SolanaM _) else Pure.pure (mk, sg, f)) s =
          (out <$> (Pure.pure ⟨mk, if (f == 0) = true then 0 else sg, f⟩ : SolanaM Update)) s := by
      intro mk sg f s
      cases h : f == 0
      · rfl
      · rw [beq_iff_eq] at h
        subst h
        rfl
    have pb : ∀ {α β : Type} (x : α) (f : α → SolanaM β), (Pure.pure x >>= f) = f x := fun _ _ => rfl
    have mn : ∀ x : UInt64, (if x < al then x else al) ≤ al := by
      intro x
      split
      · rename_i h; exact UInt64.le_of_lt h
      · exact UInt64.le_refl _
    by_cases up : target ≥ m.mark
    · simp only [ite_eq_left up]
      have le := mn (target - m.mark)
      generalize (if target - m.mark < al then target - m.mark else al) = d at le ⊢
      simp only [ite_eq_left (show al ≥ d from le)]
      generalize al - d = rest
      cases (m.fundCfg != 0 && decide (fundBps > 0) && target != m.mark && decide (rest > 0))
      · rfl
      · simp only [↓reduceIte, pb]
        cases ((if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10 then
            (if slot > m.lastSlot then slot - m.lastSlot else 0) else SLOTS_PER_8H * 10) == 0)
        all_goals
          simp only [Scalar.run_bind, map_bind]
          try simp only [Bool.false_eq_true, ↓reduceIte, pb]
          try (refine congrArg _ (funext fun _ => ?_))
          try (refine congrArg _ (funext fun _ => ?_))
          first | exact funext fun t => fin _ _ _ t | fail
    · simp only [ite_eq_right up]
      have down : target < m.mark := UInt64.not_le.mp up
      have le := mn (m.mark - target)
      have more : m.mark > (if m.mark - target < al then m.mark - target else al) := by
        have t := UInt64.lt_iff_toNat_lt.mp down
        have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt down)
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        split
        · omega
        · rename_i ge
          rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
          omega
      generalize (if m.mark - target < al then m.mark - target else al) = d at le more ⊢
      simp only [ite_eq_left more, ite_eq_left (show al ≥ d from le)]
      generalize al - d = rest
      cases (m.fundCfg != 0 && decide (fundBps > 0) && target != m.mark && decide (rest > 0))
      · rfl
      · simp only [↓reduceIte, pb]
        cases ((if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10 then
            (if slot > m.lastSlot then slot - m.lastSlot else 0) else SLOTS_PER_8H * 10) == 0)
        all_goals
          simp only [Scalar.run_bind, map_bind]
          try simp only [Bool.false_eq_true, ↓reduceIte, pb]
          try (refine congrArg _ (funext fun _ => ?_))
          try (refine congrArg _ (funext fun _ => ?_))
          first | exact funext fun t => fin _ _ _ t | fail
  · rfl

end Percolator.Oracles.Proofs.AdapterStepOld
