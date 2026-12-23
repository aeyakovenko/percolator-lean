import Percolator.Incentives.Audit.Calls
import Percolator.Incentives.Proofs.AddFirstWorks
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Proofs.OpenPoolWorks
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect

/-! # Percolator.Incentives.Proofs.Calls -/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

/-- A declared handler whose last step is empty calls nobody. -/
private theorem silent {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {dupErr : UInt64}
    {calls : List CpiCall} (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ()) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (Handler.entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64) :
    calls = [] := by
  obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, run, -, recorded⟩ := ran
  obtain ⟨_, _, _, _, _, _, _, _, quiet_, _⟩ :=
    Handler.ran_no_call h safe bound quiet (st := st) bounds same stack now none run fits
  exact recorded ▸ quiet_

theorem init_calls (d : Init) (h : d.ok) : d.calls = [] := by
  have ran := d.ran_routed (Attempt.Routes.of_rows init_table init_row (by decide)) h
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, none, _⟩ :=
    Handler.ran_pda_no_call (fun _ now => init now) (fun _ => init_safe _) (fun _ => init_bounded _)
      (fun _ _ _ _ => rfl) d.fits ran (show 3 < 2 ^ 64 by decide)
  exact none

theorem submit_calls (d : Submit) (h : d.ok) : d.calls = [] := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((2 : UInt8), submitEntry) ∈ rows) h
  rw [submitEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  exact silent submit (submit_safe _) (submit_bounded _) (fun _ _ _ => rfl) d.fits ran (by decide)

theorem vetoRate_calls (d : VetoRate) (h : d.ok) : d.calls = [] := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((8 : UInt8), vetoRateEntry) ∈ rows) h
  rw [rateEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  exact silent vetoRate (rate_safe _) (rate_bounded _) (fun _ _ _ => rfl) d.fits ran (by decide)

theorem vetoWeight_calls (d : VetoWeight) (h : d.ok) : d.calls = [] := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((10 : UInt8), vetoWeightEntry) ∈ rows) h
  rw [weightEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  exact silent vetoWeight (weight_safe _) (weight_bounded _) (fun _ _ _ => rfl) d.fits ran (by decide)

theorem vetoAdd_calls (d : VetoAdd) (h : d.ok) : d.calls = [] := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((11 : UInt8), vetoAddEntry) ∈ rows) h
  rw [addEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 4 < 2 ^ 64 by decide)
  obtain ⟨_, _, first, _⟩ := Handler.ran_closes vetoAddBase 1 VetoAddAcc.payer (add_safe d.c.slot)
    (add_bounded d.c.slot) ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩ (by
      change (2 : Fin 4) ≠ 3
      decide) d.fits ran (show 4 < 2 ^ 64 by decide)
  exact silent vetoAddBase (add_safe _) (add_bounded _) (fun _ _ _ => rfl) d.fits first (by decide)

theorem closeCheckpoint_calls (d : CloseCheckpoint) (h : d.ok) : d.calls = [] := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((6 : UInt8), closeCheckpointEntry) ∈ rows) h
  rw [checkpointEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨_, _, first, _⟩ := Handler.ran_closes closeCheckpointBase 0 CloseChk.owner (checkpoint_safe d.c.slot)
    (checkpoint_bounded d.c.slot) ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ ⟨_, List.Mem.head _, rfl, rfl⟩ (by
      change (1 : Fin 3) ≠ 2
      decide) d.fits ran (show 3 < 2 ^ 64 by decide)
  exact silent closeCheckpointBase (checkpoint_safe _) (checkpoint_bounded _) (fun _ _ _ => rfl) d.fits first
    (by decide)

theorem closeApplied_calls (d : CloseApplied) (h : d.ok) : d.calls = [] := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((7 : UInt8), closeAppliedEntry) ∈ rows) h
  rw [appliedEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, _, first, _⟩ := Handler.ran_closes closeAppliedBase 0 CloseAcc.payer (applied_safe d.c.slot)
    (applied_bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by
      change (0 : Fin 2) ≠ 1
      decide) d.fits ran (show 2 < 2 ^ 64 by decide)
  exact silent closeAppliedBase (applied_safe _) (applied_bounded _) (fun _ _ _ => rfl) d.fits first (by decide)

theorem openPool_calls (d : OpenPool) (h : d.ok) : ∀ call ∈ d.calls, call.programIs systemProgId := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((1 : UInt8), openPoolEntry) ∈ rows) h
  unfold openPoolEntry at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [openPoolCreate_eq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, calls, _⟩ :=
    Handler.ran_create openPool (create := newPool) (pool_safe _) (pool_bounded _) d.fits ran (fun i => i.elim0)
      (show PoolAcc.count < 2 ^ 64 by decide)
  exact calls

theorem addFirst_calls (d : AddFirst) (h : d.ok) : ∀ call ∈ d.calls, call.programIs systemProgId := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((5 : UInt8), addFirstEntry) ∈ rows) h
  unfold addFirstEntry at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [addFirstCreate_eq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, calls, _⟩ :=
    Handler.ran_create addFirst (create := firstTarget) (first_safe _) (first_bounded _) d.fits ran
      (fun _ => ⟨show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 1 by decide⟩)
      (show FirstAcc.count < 2 ^ 64 by decide)
  exact calls

theorem addTarget_calls (d : AddTarget) (h : d.ok) : ∀ call ∈ d.calls, call.programIs systemProgId := by
  have ran := d.row (rows := rows) rfl addTarget_row h
  unfold addTargetEntry at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  rw [addTargetCreate_eq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, calls, _⟩ :=
    Handler.ran_create addTarget (create := addedTarget) (addTarget_safe _) (addTarget_bounded _) d.fits ran
      (fun _ => ⟨show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 4 by decide⟩)
      (show AddAcc.count < 2 ^ 64 by decide)
  exact calls

theorem applyRate_calls (d : ApplyRate) (h : d.ok) : ∀ call ∈ d.calls, call.programIs systemProgId := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((4 : UInt8), applyRateEntry) ∈ rows) h
  unfold applyRateEntry at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [applyRateCreate_eq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, calls, _⟩ :=
    Handler.ran_create applyRate (create := rateMark) (rateApply_safe _) (rateApply_bounded _) d.fits ran
      (fun _ => ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩)
      (show RateApplyAcc.count < 2 ^ 64 by decide)
  exact calls

theorem applyWeight_calls (d : ApplyWeight) (h : d.ok) : ∀ call ∈ d.calls, call.programIs systemProgId := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((12 : UInt8), applyWeightEntry) ∈ rows) h
  unfold applyWeightEntry at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  rw [applyWeightCreate_eq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, calls, _⟩ :=
    Handler.ran_create applyWeight (create := weightMark) (weightApply_safe _) (weightApply_bounded _) d.fits ran
      (fun i => by
        match i with
        | 0 => exact ⟨show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 2 by decide⟩
        | 1 => exact ⟨show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 2 by decide⟩)
      (show WeightApplyAcc.count < 2 ^ 64 by decide)
  exact calls

theorem openCheckpoint_calls (d : OpenCheckpoint) (h : d.ok) : ∀ call ∈ d.calls, call.programIs systemProgId := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((13 : UInt8), openCheckpointEntry) ∈ rows) h
  unfold openCheckpointEntry at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  rw [openCheckpointCreate_eq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, calls, _⟩ :=
    Handler.ran_create openCheckpoint (create := newCheckpoint) (open_safe _) (open_bounded _) d.fits ran
      (fun i => i.elim0) (show OpenChkAcc.count < 2 ^ 64 by decide)
  exact calls

theorem onlyClaimCallsToken : OnlyClaimCallsToken := by
  refine ⟨fun d h => ?_, openPool_calls, applyRate_calls, addFirst_calls, addTarget_calls, applyWeight_calls,
    openCheckpoint_calls, init_calls, submit_calls, closeCheckpoint_calls, closeApplied_calls, vetoRate_calls,
    vetoWeight_calls, vetoAdd_calls⟩
  obtain ⟨-, -, -, -, -, made, -⟩ := claim_effect d h
  obtain ⟨mint, only, is⟩ := made
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cap, token, -⟩ := claim_onlyIf d h
  exact ⟨mint, only, token ▸ is, cap⟩

end Percolator.Incentives

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.onlyClaimCallsToken"
