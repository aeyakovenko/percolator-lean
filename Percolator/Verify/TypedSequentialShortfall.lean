import Percolator.Verify.TypedPnlSolvent

/-!
Astra W97: sequential pro-rata shortfall claims at a frozen resolution ratio
(`resolvedNum / resolvedDen`, as locked by `ResolveMarket` in `TypedPnlSolvent`)
preserve sufficient residual payout capacity for the entire remaining claim list,
including integer rounding dust.
-/

namespace Percolator.Verify.TypedSequentialShortfall

/-- Sequential pro-rata claim execution: each claim `c` pays its floored share
    `c * poolNum / denom` (capped by the residual pool), draining the pool and
    accumulating the total paid. -/
def seqProRataClaims (claims : List Nat) (pool poolNum denom : Nat) : Nat × Nat :=
  claims.foldl (fun st c =>
    (st.1 - min (c * poolNum / denom) st.1, st.2 + min (c * poolNum / denom) st.1)) (pool, 0)

/-- Floor superadditivity: `a / D + b / D ≤ (a + b) / D`. -/
theorem div_add_div_le (a b D : Nat) (hD : 0 < D) : a / D + b / D ≤ (a + b) / D := by
  rw [Nat.le_div_iff_mul_le hD, Nat.add_mul]
  have h1 : a / D * D ≤ a := Nat.div_mul_le_self _ _
  have h2 : b / D * D ≤ b := Nat.div_mul_le_self _ _
  omega

/-- Floor subadditivity up to one atom: `(a + b) / D ≤ a / D + b / D + 1`. -/
theorem div_add_div_le_add_one (a b D : Nat) (hD : 0 < D) :
    (a + b) / D ≤ a / D + b / D + 1 := by
  have hp : a = a / D * D + a % D := (Nat.div_add_mod' a D).symm
  have hq : b = b / D * D + b % D := (Nat.div_add_mod' b D).symm
  have hr : a % D < D := Nat.mod_lt _ hD
  have hs : b % D < D := Nat.mod_lt _ hD
  have hD2 : (a / D + b / D + 2) * D = a / D * D + b / D * D + 2 * D := by
    rw [Nat.add_mul, Nat.add_mul]
  have hlt : a + b < (a / D + b / D + 2) * D := by omega
  have h := (Nat.div_lt_iff_lt_mul hD).mpr hlt
  omega

/-- Sum of floored shares is bounded by the floored total share. -/
theorem map_div_sum_le (cs : List Nat) (poolNum denom : Nat) (hD : 0 < denom) :
    (cs.map (fun c => c * poolNum / denom)).sum ≤ cs.sum * poolNum / denom := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _)
      (by
        rw [Nat.add_mul]
        exact div_add_div_le _ _ _ hD)

/-- Rounding dust is at most one atom per claim. -/
theorem sum_le_map_div_add_length (cs : List Nat) (poolNum denom : Nat) (hD : 0 < denom) :
    cs.sum * poolNum / denom ≤ (cs.map (fun c => c * poolNum / denom)).sum + cs.length := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := div_add_div_le_add_one (x * poolNum) (xs.sum * poolNum) denom hD
    rw [Nat.add_mul]
    omega

/-- Closed form of the sequential execution: the pool drains by exactly the sum of
    floored shares, which never exceeds the frozen numerator. -/
theorem seqProRataClaims_eq (claims : List Nat) (pool poolNum denom : Nat)
    (hden : 0 < denom) (hnp : poolNum ≤ pool) (hsum : claims.sum ≤ denom) :
    seqProRataClaims claims pool poolNum denom =
      (pool - (claims.map (fun c => c * poolNum / denom)).sum,
        (claims.map (fun c => c * poolNum / denom)).sum) := by
  have hdiv : denom * poolNum / denom = poolNum := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel _ hden
  have key : ∀ (cs : List Nat), cs.sum ≤ denom → ∀ (P paid : Nat),
      (cs.map (fun c => c * poolNum / denom)).sum ≤ P →
      cs.foldl (fun st c =>
        (st.1 - min (c * poolNum / denom) st.1, st.2 + min (c * poolNum / denom) st.1))
        (P, paid) =
        (P - (cs.map (fun c => c * poolNum / denom)).sum,
          paid + (cs.map (fun c => c * poolNum / denom)).sum) := by
    intro cs
    induction cs with
    | nil =>
        intro _ P paid _
        simp
    | cons x xs ih =>
      intro hcs P paid hP
      have hxs : xs.sum ≤ denom := by
        rw [List.sum_cons] at hcs
        omega
      have hP' : x * poolNum / denom + (xs.map (fun c => c * poolNum / denom)).sum ≤ P := hP
      have hS : (xs.map (fun c => c * poolNum / denom)).sum ≤ poolNum := by
        calc (xs.map (fun c => c * poolNum / denom)).sum
            ≤ xs.sum * poolNum / denom := map_div_sum_le xs poolNum denom hden
          _ ≤ denom * poolNum / denom :=
            Nat.div_le_div_right (Nat.mul_le_mul_right poolNum hxs)
          _ = poolNum := hdiv
      have hstep : min (x * poolNum / denom) P = x * poolNum / denom := by
        apply Nat.min_eq_left
        have h1 : x * poolNum / denom + (xs.map (fun c => c * poolNum / denom)).sum ≤
            poolNum := by
          calc x * poolNum / denom + (xs.map (fun c => c * poolNum / denom)).sum
              ≤ x * poolNum / denom + xs.sum * poolNum / denom :=
                Nat.add_le_add_left (map_div_sum_le xs poolNum denom hden) _
            _ ≤ (x * poolNum + xs.sum * poolNum) / denom := div_add_div_le _ _ _ hden
            _ = (x + xs.sum) * poolNum / denom := by rw [Nat.add_mul]
            _ ≤ denom * poolNum / denom :=
              Nat.div_le_div_right (Nat.mul_le_mul_right poolNum hcs)
            _ = poolNum := hdiv
        omega
      have hrec := ih hxs (P - x * poolNum / denom) (paid + x * poolNum / denom) (by omega)
      show xs.foldl (fun st c =>
          (st.1 - min (c * poolNum / denom) st.1, st.2 + min (c * poolNum / denom) st.1))
        (P - min (x * poolNum / denom) P, paid + min (x * poolNum / denom) P) =
        (P - (x * poolNum / denom + (xs.map (fun c => c * poolNum / denom)).sum),
          paid + (x * poolNum / denom + (xs.map (fun c => c * poolNum / denom)).sum))
      rw [hstep, hrec]
      simp only [Prod.mk.injEq]
      exact ⟨Nat.sub_sub _ _ _, by omega⟩
  have h := key claims hsum pool 0 (by
    calc (claims.map (fun c => c * poolNum / denom)).sum
        ≤ claims.sum * poolNum / denom := map_div_sum_le claims poolNum denom hden
      _ ≤ denom * poolNum / denom := Nat.div_le_div_right (Nat.mul_le_mul_right poolNum hsum)
      _ = poolNum := hdiv
      _ ≤ pool := hnp)
  rw [Nat.zero_add] at h
  exact h

/-- Main W97 theorem: sequential pro-rata claims never short a claimant, the total
    paid is within the frozen numerator and the original pool, the budget identity
    holds exactly, and rounding dust is at most `claims.length` atoms. -/
theorem seqProRataClaims_solvent (claims : List Nat) (pool poolNum denom : Nat)
    (hden : 0 < denom) (hnp : poolNum ≤ pool) (hsum : claims.sum ≤ denom) :
    (∀ c ∈ claims, min (c * poolNum / denom) (seqProRataClaims claims pool poolNum denom).1 ≤
      (seqProRataClaims claims pool poolNum denom).1) ∧
    (seqProRataClaims claims pool poolNum denom).2 ≤ poolNum ∧ poolNum ≤ pool ∧
    (seqProRataClaims claims pool poolNum denom).1 +
      (seqProRataClaims claims pool poolNum denom).2 = pool ∧
    (poolNum = pool → claims.sum = denom →
      claims.sum * poolNum / denom ≤
        (seqProRataClaims claims pool poolNum denom).2 + claims.length) := by
  have hkey := seqProRataClaims_eq claims pool poolNum denom hden hnp hsum
  have hS : (claims.map (fun c => c * poolNum / denom)).sum ≤ poolNum := by
    calc (claims.map (fun c => c * poolNum / denom)).sum
        ≤ claims.sum * poolNum / denom := map_div_sum_le claims poolNum denom hden
      _ ≤ denom * poolNum / denom := Nat.div_le_div_right (Nat.mul_le_mul_right poolNum hsum)
      _ = poolNum := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_cancel _ hden
  refine ⟨fun c _ => Nat.min_le_right _ _, ?_, hnp, ?_, ?_⟩
  · rw [hkey]
    show (claims.map (fun c => c * poolNum / denom)).sum ≤ poolNum
    exact hS
  · rw [hkey]
    show (pool - (claims.map (fun c => c * poolNum / denom)).sum) +
        (claims.map (fun c => c * poolNum / denom)).sum = pool
    exact Nat.sub_add_cancel (Nat.le_trans hS hnp)
  · intro _ _
    rw [hkey]
    show claims.sum * poolNum / denom ≤
      (claims.map (fun c => c * poolNum / denom)).sum + claims.length
    exact sum_le_map_div_add_length claims poolNum denom hden

open Lean Elab Command in
local elab "#audit_namespace " ns:str : command =>
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace ns.getString)

#audit_namespace "Percolator.Verify.TypedSequentialShortfall."

end Percolator.Verify.TypedSequentialShortfall