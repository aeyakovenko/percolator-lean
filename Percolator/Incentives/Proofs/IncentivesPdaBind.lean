import Percolator.Incentives.Proofs.IncentivesHelpers

/-!
# Percolator.Incentives.Proofs.IncentivesPdaBind

Shared PDA derivation bridge (`CanonicalPda` / `AtCanonicalPda` -> `isCanonicalIncPda` over
`Chain`, `Pubkey`, `UInt64`) and thin symexec field-copy helpers for Ops `1`, `2`, and `4`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### 1. AboveStack & Canonical PDA Bridges -/

theorem progId_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    AboveStack (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) 32 := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hno := S.bounds.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr
    exact hv.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    rw [MathAuto.toNat_add_eq (by omega), hAft, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size := by
    have hSz : (UInt64.ofNat ix.size).toNat = ix.size := Nat.mod_eq_of_lt (by omega)
    rw [MathAuto.toNat_add_eq (by omega), hIx8, hSz]
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem ix_off_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {off n : Nat} (hFit : off + n ≤ ix.size) :
    AboveStack (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) n := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hno := S.bounds.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr
    exact hv.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    rw [MathAuto.toNat_add_eq (by omega), hAft, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + off := by
    have hOff : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [MathAuto.toNat_add_eq (by omega), hIx8, hOff]
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem slot_data_off_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {off : UInt64} {n : Nat}
    (hFit : off.toNat + n ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    AboveStack (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + off) n := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have hdp := dataPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h1 := hI.1
  have h2 := hI.2.1
  have hAdd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + off.toNat := by
    rw [MathAuto.toNat_add_eq (by omega), hdp]
  exact ⟨by omega, by omega⟩

theorem isCanonicalIncPda_of_tryFind {tag : UInt32} {k1 : Pubkey} {k2 : List UInt8}
    {pid addr : Pubkey} {bump : UInt8}
    (h : tryFindPda (u32ToLeBytes tag ++ pubkeyToBytes k1 ++ k2) (pubkeyToBytes pid) =
      some (pubkeyToBytes addr, bump)) :
    isCanonicalIncPda tag k1 k2 pid addr := by
  have hSpec := tryFindPda_some_spec (u32ToLeBytes tag ++ pubkeyToBytes k1 ++ k2) (pubkeyToBytes pid) h
  refine ⟨bump, h, ?_⟩
  simpa only [pdaDerive, List.append_assoc] using hSpec.2.2.1

theorem canonicalPda_len0_to_incPda {s : SvmState} {tag : UInt32} {k1 k2 pidPtr : Ptr}
    {pk1 pid addr : Pubkey}
    (hC : CanonicalPda s tag k1 k2 0 pidPtr addr)
    (hK1 : readPubkey s k1 = pk1) (hPid : readPubkey s pidPtr = pid) :
    isCanonicalIncPda tag pk1 [] pid addr := by
  obtain ⟨bump, hF⟩ := hC
  have hEmpty : memReadBytes s.mem k2 (0 : UInt64).toNat = [] := rfl
  rw [hK1, hPid, hEmpty] at hF
  exact isCanonicalIncPda_of_tryFind hF

theorem canonicalPda_len8_to_incPda {s : SvmState} {tag : UInt32} {k1 k2 pidPtr : Ptr}
    {pk1 pid addr : Pubkey} {v : UInt64}
    (hC : CanonicalPda s tag k1 k2 8 pidPtr addr)
    (hK1 : readPubkey s k1 = pk1) (hV : s.readU64 k2 = v) (hPid : readPubkey s pidPtr = pid) :
    isCanonicalIncPda tag pk1 (u64ToLeBytes v) pid addr := by
  obtain ⟨bump, hF⟩ := hC
  have h8 : memReadBytes s.mem k2 (8 : UInt64).toNat = u64ToLeBytes v := by
    have h : memReadBytes s.mem k2 8 = u64ToLeBytes (s.readU64 k2) := memReadBytes_8_eq_u64ToLeBytes s.mem k2
    rw [hV] at h
    exact h
  rw [hK1, hPid, h8] at hF
  exact isCanonicalIncPda_of_tryFind hF

theorem canonicalPda_len32_to_incPda {s : SvmState} {tag : UInt32} {k1 k2 pidPtr : Ptr}
    {pk1 pk2 pid addr : Pubkey}
    (hC : CanonicalPda s tag k1 k2 32 pidPtr addr)
    (hK1 : readPubkey s k1 = pk1) (hK2 : readPubkey s k2 = pk2) (hPid : readPubkey s pidPtr = pid) :
    isCanonicalIncPda tag pk1 (pubkeyToBytes pk2) pid addr := by
  obtain ⟨bump, hF⟩ := hC
  have h32 : memReadBytes s.mem k2 (32 : UInt64).toNat = pubkeyToBytes pk2 := by
    have h := memReadBytes_32_eq_pubkeyToBytes s k2
    simpa [hK2] using h
  rw [hK1, hPid, h32] at hF
  exact isCanonicalIncPda_of_tryFind hF

/-! ### 2. Thin SymExec Field-Binding Helpers (Ops 1, 2, 4) -/

theorem initPool_cfg_epoch {input : Ptr} {s s' : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧ AccountView.nextCursor target s = .ok pool s ∧
      (IncentiveTarget.read s (AccountView.dataPtr target)).cfg = readPubkey s (AccountView.keyPtr cfg) ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        (EpochPool.read s' (AccountView.dataPtr pool)).epoch = s.readU64 (ix.ptr + 1) ∧
        (AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr pool) EpochPool.size (AccountView.keyPtr cfg) 32 →
          (EpochPool.read s' (AccountView.dataPtr pool)).cfg = readPubkey s (AccountView.keyPtr cfg))) := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1, hkey,
    fun validPool => ⟨by svm_struct_update, fun aboveCfg djCfg => ?_⟩⟩
  have validCfgKey : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨aboveCfg.1, aboveCfg.2⟩
  have hC := (copyPubkeyAt_spec validPool (by decide)
    (spansDisjoint_sub_left validPool (by decide) djCfg) (Nat.le_of_lt aboveCfg.2) hcopy).1
  exact (by svm_struct_update : (EpochPool.read s' (AccountView.dataPtr pool)).cfg =
    (EpochPool.read s₆ (AccountView.dataPtr pool)).cfg).trans (hC.trans (by svm_struct_update))

theorem submit_cfg_receiptKey {input : Ptr} {s s' : SvmState}
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧
      AccountView.nextCursor target s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧
      AccountView.nextCursor chk s = .ok receipt s ∧
      (SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        SpanValid (AccountView.dataPtr pool) EpochPool.size →
        spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size
          (AccountView.dataPtr pool) EpochPool.size →
        (AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size (AccountView.keyPtr cfg) 32 →
          (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).cfg = readPubkey s (AccountView.keyPtr cfg)) ∧
        (AboveStack (AccountView.keyPtr receipt) 32 →
          spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size (AccountView.keyPtr receipt) 32 →
          (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).receiptKey =
            readPubkey s (AccountView.keyPtr receipt))) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, fun validChk validPool hDisj => ⟨?_, ?_⟩⟩
  · intro aboveCfg djCfg
    have validCfgKey : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨aboveCfg.1, aboveCfg.2⟩
    have hC := (copyPubkeyAt_spec validChk (by decide)
      (spansDisjoint_sub_left validChk (by decide) djCfg) (Nat.le_of_lt aboveCfg.2) hcopy).1
    exact (by svm_struct_update : (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).cfg =
      (ReceiptCheckpoint.read _ (AccountView.dataPtr chk)).cfg).trans (hC.trans (by svm_struct_update))
  · intro aboveRec djRec
    have validRecKey : SpanValid (AccountView.keyPtr receipt) 32 := ⟨aboveRec.1, aboveRec.2⟩
    have hC := (copyPubkeyAt_spec validChk (by decide)
      (spansDisjoint_sub_left validChk (by decide) djRec) (Nat.le_of_lt aboveRec.2) hcopy_2).1
    exact (by svm_struct_update : (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).receiptKey =
      (ReceiptCheckpoint.read _ (AccountView.dataPtr chk)).receiptKey).trans (hC.trans (by svm_struct_update))

theorem applyGov_kind0_cfg_targetKey {input : Ptr} {s s' : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧
      AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        (GovProposal.read s (AccountView.dataPtr prop)).actionKind = 0 →
        (AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr target) IncentiveTarget.size (AccountView.keyPtr cfg) 32 →
          (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
            readPubkey s (AccountView.keyPtr cfg)) ∧
        (SpanValid (AccountView.dataPtr prop) GovProposal.size →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.dataPtr prop) GovProposal.size →
          spansDisjoint (AccountView.dataPtr target) IncentiveTarget.size
            (AccountView.dataPtr prop) GovProposal.size →
          (IncentiveTarget.read s' (AccountView.dataPtr target)).targetKey =
            (GovProposal.read s (AccountView.dataPtr prop)).targetKey)) := by
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, djAC, djAT, djTC⟩ _ => ⟨?_, ?_⟩⟩
    · intro aboveCfg djACfg djTCfg
      have validCfgKey : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨aboveCfg.1, aboveCfg.2⟩
      have hC := (copyPubkeyAt_spec validTarget (by decide)
        (spansDisjoint_sub_left validTarget (by decide) djTCfg) (Nat.le_of_lt aboveCfg.2) hcopy_2).1
      exact (by svm_struct_update : (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
        (IncentiveTarget.read _ (AccountView.dataPtr target)).cfg).trans (hC.trans (by svm_struct_update))
    · intro validProp djAP djTP
      have hC := (copyPubkeyAt_spec validTarget (by decide)
        (spansDisjoint_sub_left validProp (by decide)
          (spansDisjoint_sub_left validTarget (by decide) djTP).symm).symm
        (validProp.field_noWrap (off := GovProposal.targetKeyOff) (w := 32) (by decide)).2.1 hcopy_3).1
      exact (by svm_struct_update : (IncentiveTarget.read s' (AccountView.dataPtr target)).targetKey =
        (IncentiveTarget.read _ (AccountView.dataPtr target)).targetKey).trans
        (hC.trans (by svm_struct_update))
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun _ h0 => absurd h0 hc⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun _ h0 => absurd h0 hc⟩

end Percolator.Incentives.Proofs
