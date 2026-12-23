import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Proofs.OpenCheckpoint

/-!
# Percolator.Incentives.Proofs.OpenCheckpointWorks

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The audit's promises of op 13: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

/-- The checkpoint that op 13 writes. -/
def openedCheckpoint (d : OpenCheckpoint) : ReceiptCheckpoint :=
  ReceiptCheckpoint.mk 0 0 0 d.cfg.key d.target.key d.receipt.key d.owner.key 0 0 0

theorem openCheckpoint_both (d : OpenCheckpoint) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid ReceiptCheckpoint.size d.chk ∧ d.chk.Survives ∧
      byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT ∧ d.chk.after = openedCheckpoint d ∧
      Paid d.owner (missing d.c.rent d.chk ReceiptCheckpoint.size) ∧ d.OnlyChanges [d.chk.key, d.owner.key]) := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((13 : UInt8), openCheckpointEntry) ∈ rows) h
  unfold openCheckpointEntry at ran
  obtain ⟨six, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  rw [openCheckpointCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create openCheckpoint (create := newCheckpoint) (open_safe _) (open_bounded _) d.fits ran
      (fun i => i.elim0) (show OpenChkAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex OpenChkAcc.count many) OpenChkAcc.count
      = d.inputs := rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  obtain ⟨cfgRec, targetRec, chkW, long, ownerW, ownerS⟩ := (open_specs_iff d).mp sat
  obtain ⟨len, tcfg, kind, program, live, sized, magic, target, signer, rfl⟩ := (open_reads_iff d v).mp read
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_map] at hi hj
    have ne := differ ⟨i, show i < 6 by omega⟩ ⟨j, show j < 6 by omega⟩ (fun e => Nat.ne_of_lt lt (Fin.mk.inj e))
    rw [← key, ← key] at ne
    rw [List.getElem_map, List.getElem_map]
    exact ne
  have size : d.ix.size = 1 := (d.ix_size_iff 1 (by decide)).mp len
  have at' := (open_accepted_iff d.inputs).mp address
  rw [← key, ← key, ← key, pid] at at'
  have made' : Created d.c d.committed d.pid (d.key OpenChkAcc.owner) (d.key OpenChkAcc.chk)
      ReceiptCheckpoint.size (ReceiptCheckpoint.init (openedCheckpoint d)).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id ReceiptCheckpoint.readBytes
  have sys : d.sys.key = systemProgId := (key OpenChkAcc.sys).trans system
  have room : 160 ≤ (DslCreateRecord.zeroData ReceiptCheckpoint.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    decide
  refine ⟨⟨distinct, six, size, sys, chkW, ownerS, ownerW,
    ⟨cfgRec, targetRec, tcfg, kind, program, live, sized, magic, target, signer⟩, at', fresh.1⟩,
    fresh, stays, ?_, ?_, paid, ?_⟩
  · rw [bytes]
    exact ReceiptCheckpoint.init_marker _ _ room
  · change ReceiptCheckpoint.readBytes (d.account OpenChkAcc.chk ReceiptCheckpoint.readBytes).new.data = _
    rw [bytes]
    exact ReceiptCheckpoint.readBytes_init _ _ room
  · have writes : WroteBut d.c d.committed d.pid [] [d.key OpenChkAcc.owner, d.key OpenChkAcc.chk] := by
      rw [key, key]
      exact wrote
    refine d.onlyChanges writes (fun p member => (List.not_mem_nil member).elim) (fun k member => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    exact member.symm

theorem openCheckpoint_onlyIf : OpenCheckpoint.OnlyIf := fun d h => (openCheckpoint_both d h).1

theorem openCheckpoint_effect : OpenCheckpoint.Effect := fun d h => by
  obtain ⟨_, new, stays, mark, after, paid, only⟩ := openCheckpoint_both d h
  dsimp only
  refine ⟨new, stays, mark, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, paid, only⟩
  all_goals (rw [after]; rfl)

theorem openCheckpoint_works : OpenCheckpoint.Works := fun d plain plainOwner usual pays allowed => by
  obtain ⟨distinct, six, size, sys, chkW, ownerS, ownerW,
    ⟨cfgRec, targetRec, tcfg, kind, program, live, sized, magic, target, signer⟩, address, unused⟩ := allowed
  have long : UInt64.toNat 1 ≤ d.ix.size := by rw [size]; decide
  have len : UInt64.ofNat d.ix.size = 1 := by rw [size]; rfl
  have data : 136 ≤ d.receipt.old.data.size := by
    rw [sized]
    split <;> decide
  have different : d.owner.key ≠ d.chk.key := by
    have few : (d.metas.map (·.key)).length = 6 := (List.length_map _).trans six
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 2 4 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same.symm
  have unique : ((d.metas.take OpenChkAcc.count).map (·.key)).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq six)]
    exact distinct
  have runs : entry ACC_MEM_LO d.start =
      Handler.createEntry newCheckpoint openCheckpoint Err.invalidAccountData ACC_MEM_LO d.start := by
    rw [d.row_start (rows := rows) rfl (by simp [rows] : ((13 : UInt8), openCheckpointEntry) ∈ rows)]
    unfold openCheckpointEntry
    refine (CheckedDispatch.exactly_run (n := 6) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (st := d.start) d.fits rfl (by decide)).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), openCheckpointCreate_eq]
  refine d.create_ok openCheckpoint (create := newCheckpoint) (dupErr := Err.invalidAccountData) (open_safe _)
    (open_bounded _) runs unique long ((open_specs_iff d).mpr ⟨cfgRec, targetRec, chkW, data, ownerW, ownerS⟩)
    (fun p member => (List.not_mem_nil member).elim) (v := openView d)
    ((open_reads_iff d _).mpr ⟨len, tcfg, kind, program, live, sized, magic, target, signer, rfl⟩)
    rfl ?_ (fun i => i.elim0)
  exact {
    atItsAddress := (open_accepted_iff d.inputs).mpr address
    seedsInside := ⟨trivial, trivial, trivial, trivial⟩
    system := sys
    signs := ownerS
    different := different
    writable := ⟨ownerW, chkW⟩
    unused := ⟨unused.1, unused.2, plain⟩
    pays := fun less => by
      have need := pays.2.2 (Nat.sub_pos_of_lt less)
      exact ⟨need.1.1, need.1.2, plainOwner, Nat.sub_le_iff_le_add'.mp need.2⟩
    rent := usual }

#print axioms openCheckpoint_onlyIf
#print axioms openCheckpoint_effect
#print axioms openCheckpoint_works

end Percolator.Incentives
