import LeanSVM.Verify.HandlerMeetsCreate
import Percolator.Incentives.Proofs.AddFirstWorks
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Proofs.OpenPoolWorks

/-!
# Percolator.Incentives.Proofs.Payer

Whoever paid for a new record had no data and was the System program's: no record of the program ever pays for one.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
  LeanSVM.Verify.DslPdaExt

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) {k : Nat} {len : UInt64}
  {α β : Type} (h : UInt64 → Handler k (Fin n) len α β) {create : CreateCall (Fin n) α β}

/-- A successful creation that had to add lamports took them from an account without data. -/
theorem payer_empty {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}
    (table : entry = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.createEntry create h dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (apart : ∀ i, (h d.c.slot).targets i ≠ create.payer ∧ (h d.c.slot).targets i ≠ create.address.account)
    (ok : d.ok) {P R : Type} (readPayer : ByteArray → P) (readRecord : ByteArray → R) (small : n < 2 ^ 64)
    (unique : (rows.map Prod.fst).Nodup)
    (short : 0 < missing d.c.rent (d.account create.address.account readRecord) create.size)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    (d.account create.payer readPayer).old.data.size = 0 := by
  obtain ⟨⟨-, -, -, v, new, read, computed⟩, made⟩ :=
    d.met_create h table member safe bound apart ok small unique nothing
  exact (made v new read computed).created.payerEmpty (Nat.lt_of_sub_pos short)

/-- A successful creation that had to add lamports took them from a wallet of the System program. -/
theorem payer_system {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}
    (table : entry = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.createEntry create h dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (apart : ∀ i, (h d.c.slot).targets i ≠ create.payer ∧ (h d.c.slot).targets i ≠ create.address.account)
    (ok : d.ok) {P R : Type} (readPayer : ByteArray → P) (readRecord : ByteArray → R) (small : n < 2 ^ 64)
    (unique : (rows.map Prod.fst).Nodup)
    (short : 0 < missing d.c.rent (d.account create.address.account readRecord) create.size)
    (nothing : (h d.c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    (d.account create.payer readPayer).old.owner = systemProgId := by
  obtain ⟨⟨-, -, -, v, new, read, computed⟩, made⟩ :=
    d.met_create h table member safe bound apart ok small unique nothing
  exact (made v new read computed).created.payerSystem (Nat.lt_of_sub_pos short)

end

theorem openPool_payer (d : OpenPool) (ok : d.ok) (short : 0 < missing d.c.rent d.pool EpochPool.size) :
    d.payer.old.data.size = 0 :=
  payer_empty d openPool (create := newPool) (rows := rows) entry_rows
    (show ((1 : UInt8), openPoolEntry) ∈ rows by simp [rows]) (pool_safe _) (pool_bounded _)
    (fun i => by
      match i with
      | 0 => exact ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩
      | 1 => exact ⟨show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 2 by decide⟩) ok id id (by decide) (by decide) short

theorem addFirst_payer (d : AddFirst) (ok : d.ok) (short : 0 < missing d.c.rent d.target IncentiveTarget.size) :
    d.payer.old.data.size = 0 :=
  payer_empty d addFirst (create := firstTarget) (rows := rows) entry_rows
    (show ((5 : UInt8), addFirstEntry) ∈ rows by simp [rows]) (first_safe _) (first_bounded _)
    (fun _ => ⟨show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 1 by decide⟩) ok id id (by decide) (by decide) short

theorem addTarget_payer (d : AddTarget) (ok : d.ok) (short : 0 < missing d.c.rent d.target IncentiveTarget.size) :
    d.payer.old.data.size = 0 :=
  payer_empty d addTarget (create := addedTarget) (rows := rows) entry_rows
    (show ((9 : UInt8), addTargetEntry) ∈ rows by simp [rows]) (addTarget_safe _) (addTarget_bounded _)
    (fun _ => ⟨show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 4 by decide⟩) ok id id (by decide) (by decide) short

theorem applyRate_payer (d : ApplyRate) (ok : d.ok) (short : 0 < missing d.c.rent d.applied AppliedProposal.size) :
    d.payer.old.data.size = 0 :=
  payer_empty d applyRate (create := rateMark) (rows := rows) entry_rows
    (show ((4 : UInt8), applyRateEntry) ∈ rows by simp [rows]) (rateApply_safe _) (rateApply_bounded _)
    (fun _ => ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩) ok id id (by decide) (by decide) short

theorem applyWeight_payer (d : ApplyWeight) (ok : d.ok) (short : 0 < missing d.c.rent d.applied AppliedProposal.size) :
    d.payer.old.data.size = 0 :=
  payer_empty d applyWeight (create := weightMark) (rows := rows) entry_rows
    (show ((12 : UInt8), applyWeightEntry) ∈ rows by simp [rows]) (weightApply_safe _) (weightApply_bounded _)
    (fun i => by
      match i with
      | 0 => exact ⟨show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 2 by decide⟩
      | 1 => exact ⟨show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 2 by decide⟩) ok id id (by decide) (by
        decide) short

theorem openCheckpoint_payer (d : OpenCheckpoint) (ok : d.ok) (short : 0 < missing d.c.rent d.chk
    ReceiptCheckpoint.size) :
    d.owner.old.data.size = 0 :=
  payer_empty d openCheckpoint (create := newCheckpoint) (rows := rows) entry_rows
    (show ((13 : UInt8), openCheckpointEntry) ∈ rows by simp [rows]) (open_safe _) (open_bounded _)
    (fun i => i.elim0) ok id id (by decide) (by decide) short

theorem openPool_wallet (d : OpenPool) (ok : d.ok) (short : 0 < missing d.c.rent d.pool EpochPool.size) :
    d.payer.old.owner = systemProgId :=
  payer_system d openPool (create := newPool) (rows := rows) entry_rows
    (show ((1 : UInt8), openPoolEntry) ∈ rows by simp [rows]) (pool_safe _) (pool_bounded _)
    (fun i => by
      match i with
      | 0 => exact ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩
      | 1 => exact ⟨show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 2 by decide⟩) ok id id (by decide) (by decide) short

theorem addFirst_wallet (d : AddFirst) (ok : d.ok) (short : 0 < missing d.c.rent d.target IncentiveTarget.size) :
    d.payer.old.owner = systemProgId :=
  payer_system d addFirst (create := firstTarget) (rows := rows) entry_rows
    (show ((5 : UInt8), addFirstEntry) ∈ rows by simp [rows]) (first_safe _) (first_bounded _)
    (fun _ => ⟨show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 1 by decide⟩) ok id id (by decide) (by decide) short

theorem addTarget_wallet (d : AddTarget) (ok : d.ok) (short : 0 < missing d.c.rent d.target IncentiveTarget.size) :
    d.payer.old.owner = systemProgId :=
  payer_system d addTarget (create := addedTarget) (rows := rows) entry_rows
    (show ((9 : UInt8), addTargetEntry) ∈ rows by simp [rows]) (addTarget_safe _) (addTarget_bounded _)
    (fun _ => ⟨show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 4 by decide⟩) ok id id (by decide) (by decide) short

theorem applyRate_wallet (d : ApplyRate) (ok : d.ok) (short : 0 < missing d.c.rent d.applied AppliedProposal.size) :
    d.payer.old.owner = systemProgId :=
  payer_system d applyRate (create := rateMark) (rows := rows) entry_rows
    (show ((4 : UInt8), applyRateEntry) ∈ rows by simp [rows]) (rateApply_safe _) (rateApply_bounded _)
    (fun _ => ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩) ok id id (by decide) (by decide) short

theorem applyWeight_wallet (d : ApplyWeight) (ok : d.ok) (short : 0 < missing d.c.rent d.applied AppliedProposal.size) :
    d.payer.old.owner = systemProgId :=
  payer_system d applyWeight (create := weightMark) (rows := rows) entry_rows
    (show ((12 : UInt8), applyWeightEntry) ∈ rows by simp [rows]) (weightApply_safe _) (weightApply_bounded _)
    (fun i => by
      match i with
      | 0 => exact ⟨show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 2 by decide⟩
      | 1 => exact ⟨show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 2 by decide⟩) ok id id (by decide) (by
        decide) short

theorem openCheckpoint_wallet (d : OpenCheckpoint) (ok : d.ok) (short : 0 < missing d.c.rent d.chk
    ReceiptCheckpoint.size) :
    d.owner.old.owner = systemProgId :=
  payer_system d openCheckpoint (create := newCheckpoint) (rows := rows) entry_rows
    (show ((13 : UInt8), openCheckpointEntry) ∈ rows by simp [rows]) (open_safe _) (open_bounded _)
    (fun i => i.elim0) ok id id (by decide) (by decide) short

end Percolator.Incentives
