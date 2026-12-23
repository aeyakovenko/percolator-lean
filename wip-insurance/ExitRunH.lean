import QuietS
import ExitImplS
import Percolator.Insurance.Proofs.RequestRun
import Percolator.Insurance.Proofs.ForfeitRun
set_option autoImplicit false
namespace Percolator.Insurance.New.ExitRun
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec

theorem one_safe {len : UInt64} {n : Nat} {α β : Type} (h : Handler 1 (Fin n) len α β) {target : Fin n}
    (targets : h.targets = fun _ => target) (listed : (target, Receipt.account { writable := true }) ∈ h.specs)
    (fits : ∀ i a slot b, Contract.Fits Receipt.size.toNat (h.fields i a slot b).words) : h.toUpdateN.Safe := by
  refine h.toVerifiedHandlerN.safe (tSpecs := fun _ => Receipt.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun i => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ a slot b _ _ _ _ _ i => fits i a slot b)
  rw [show h.toVerifiedHandlerN.targets i = target from congrFun targets i]
  exact listed

theorem cancel_safe (now : UInt64) : (cancelH now).toUpdateN.Safe :=
  one_safe _ rfl (.head _) fun _ _ _ _ => Receipt.set_fits _ _ (by decide)
theorem request_safe (now : UInt64) : (requestH now).toUpdateN.Safe :=
  one_safe _ rfl (.tail _ (.head _)) fun _ _ _ _ => Receipt.set_fits _ _ (by decide)

theorem forfeit_safe (now : UInt64) : (forfeitH now).toUpdateN.Safe := by
  refine (forfeitH now).toVerifiedHandlerN.safe (tSpecs := fun i => if i = 0 then Pool.account { writable := true }
    else Receipt.account { writable := true }) ?_ ?_ ?_ ?_ ?_
  · intro i j other
    match i, j with
    | 0, 0 => exact absurd rfl other
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl other
  · intro i
    match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro _ _ _ _ _ _ _ _ _ i
    match i with
    | 0 => exact Pool.set_fits _ _ (by decide)
    | 1 => exact Receipt.set_fits _ _ (by decide)

theorem cancel_bounded (now : UInt64) : (cancelH now).toUpdateN.Bounded := by
  refine (cancelH now).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (cancelH 0).specs, p.2.WellFormed by decide) fun x _ sat _ => ?_
  have size := UInt64.le_iff_toNat_le.mp ((sat _ (.head _)).minSize (by decide))
  change (cancelH now).read.bounded x
  svm_query_bounds [cancelH]
  all_goals
    refine Nat.le_trans ?_ size
    decide

theorem request_bounded (now : UInt64) : (requestH now).toUpdateN.Bounded := by
  refine (requestH now).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (requestH 0).specs, p.2.WellFormed by decide) ?_
  intro x long sat _
  simp only [requestH, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have hM := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  change requestRead.bounded x
  svm_query_bounds [requestRead]
  all_goals first
    | refine Nat.le_trans ?_ hP
      decide
    | refine Nat.le_trans ?_ hM
      decide
    | refine Nat.le_trans ?_ hR
      decide
    | refine Nat.le_trans ?_ long
      decide

theorem forfeit_bounded (now : UInt64) : (forfeitH now).toUpdateN.Bounded := by
  refine (forfeitH now).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (forfeitH 0).specs, p.2.WellFormed by decide) ?_
  intro x long sat _
  simp only [forfeitH, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  change forfeitRead.bounded x
  svm_query_bounds [forfeitRead]
  all_goals try
    first
      | refine Nat.le_trans ?_ hP
        decide
      | refine Nat.le_trans ?_ hR
        decide
  all_goals
    refine Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp (by assumption : MktOff.size ≤ _))
    decide

theorem cancel_read_iff {x : Query.Inputs (Fin 2)} : (cancelH 0).read.eval x = .ok () ↔
    (Receipt.readBytes (x.acct 0).data).owner = x.key 1 ∧
      (Receipt.readBytes (x.acct 0).data).pendingWithdrawShares ≠ 0 := by
  svm_query_ok [cancelH, Receipt.q.pendingWithdrawShares]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, bne_iff_ne.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, bne_iff_ne.mpr h2⟩
end Percolator.Insurance.New.ExitRun
