import Percolator.Incentives.Proofs.IncentivesAdmin
import LeanSVM.Verify.SignedMint
import LeanSVM.Verify.TokenCpiBridge

/-!
# Percolator.Incentives.Proofs.IncentivesClaim

Kernel-pure proofs of Half 2a universal promises over real `Percolator.IncentivesModule.dispatch`:
- `Op2SubmitReceipt` (owner-signed receipt submission, score accounting, non-target frame, reject)
- `Op3ClaimEpoch` (pro-rata payout within cap, SPL `MintTo` supply + dest custody under
  `defaultCpiHandler`, unconditional non-target frame, pre-CPI reject for `∀ cpiH`)
- `Op5AllocRecord` (System-only CPI targets for `∀ cpiH`, `kind ≤ 3`, pre-CPI reject)
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.SignedMint LeanSVM.Verify.TokenCpiBridge
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### 1. Op 2 (`SubmitReceipt`) Universal Proof -/

private theorem submit_extra {input : Ptr} {s s' : SvmState}
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧
      AccountView.nextCursor target s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
      s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (chk + ABI.accIsWritableOffset) ≠ 0 ∧
      (IncentiveTarget.read s (AccountView.dataPtr target)).targetKind ≤ 2 ∧
      (SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        SpanValid (AccountView.dataPtr pool) EpochPool.size →
        spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size
          (AccountView.dataPtr pool) EpochPool.size →
        (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).magic = INC_CHK_MAGIC ∧
        (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).hasClaimed = 0) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, hparse, hcursor, hcursor_1, hcursor_2,
    hreq_2, hreq_5, hreq_8, hreq_12, hreq_13, hreq_10, hreq_15, fun validChk validPool hDisj => ?_⟩
  exact ⟨by svm_struct_update, by svm_struct_update⟩

theorem op2_submitReceipt_proved : Op2SubmitReceipt := by
  refine ⟨?_, ?_⟩
  · intro c pid cfg target pool chk receipt owner rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleSubmitReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 2) (opcodeInput_of_bounds S.bounds 2 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, _, _, hpSg, _, hc1Sg, hc2Sg, hc3Sg, hc4Sg, hc5Sg, _, hOwnSg, hOwnKeyEq⟩ :=
      submitReceipt_requires_owner_signer ACC_MEM_LO (serializeTx c ms sg ix pid) post hRun
    obtain ⟨_, _, _, _, _, _, _, _, hpSub, hc1Sub, hc2Sub, hc3Sub, hc4Sub, hSub⟩ :=
      incentives_submitReceipt_readonly_and_anti_double_count ACC_MEM_LO (serializeTx c ms sg ix pid) post
        (sp_ge 265 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hpEx, hc1Ex, hc2Ex, hc3Ex, hCfgLen, hTgtLen, hPoolLen, hChkLen,
      hPoolWr, hChkWr, hTgtKindLe, hChkPost⟩ := submit_extra (sp_ge 265 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hpSg
    have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Sg
    have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT ▸ hc2Sg)
    have hK := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hP ▸ hc3Sg)
    have hR := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms]) (hK ▸ hc4Sg)
    have hO := nextCursor_eq_of_bounds S.bounds (j := 4) (by simp [ms]) (hR ▸ hc5Sg)
    subst hT
    subst hP
    subst hK
    subst hR
    subst hO
    obtain ⟨_, hCfgSub, _, _⟩ := parse_eq_of_bounds S.bounds hpSub
    subst hCfgSub
    have hT1 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Sub
    have hP1 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT1 ▸ hc2Sub)
    have hK1 := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hP1 ▸ hc3Sub)
    have hR1 := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms]) (hK1 ▸ hc4Sub)
    subst hT1
    subst hP1
    subst hK1
    subst hR1
    obtain ⟨_, hCfgEx, _, _⟩ := parse_eq_of_bounds S.bounds hpEx
    subst hCfgEx
    have hT2 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Ex
    have hP2 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT2 ▸ hc2Ex)
    have hK2 := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hP2 ▸ hc3Ex)
    subst hT2
    subst hP2
    subst hK2
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hTgtLen] at h
      exact h.symm
    have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hPoolLen] at h
      exact h.symm
    have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
      have h := slot_dataLen_toNat S (j := 3) (by simp [ms])
      rw [hChkLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hTgtPre : IncentiveTarget.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = tgtOf c target.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).target hTgtSz).symm
    have hPoolPre : EpochPool.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = poolOf c pool.key :=
      ((bytesMatch_pre S (j := 2) (by simp [ms])).pool hPoolSz).symm
    have hSpanPool := slot_spanValid S (j := 2) (by simp [ms]) (sz := EpochPool.size)
      (le_size_add_pad (by decide))
    have hSpanChk := slot_spanValid S (j := 3) (by simp [ms]) (sz := ReceiptCheckpoint.size)
      (le_size_add_pad (by decide))
    have hDisjKP := slot_data_disjoint S (i := 3) (j := 2) (by simp [ms]) (by simp [ms])
      (by decide) (sz1 := ReceiptCheckpoint.size) (sz2 := EpochPool.size)
      (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
    have hPostSub := hSub.2.2.2.2.2.2.2.2 hSpanChk hSpanPool hDisjKP
    have hPostEx := hChkPost hSpanChk hSpanPool hDisjKP
    have hAboveT := slot_key_aboveStack S (j := 1) (by simp [ms])
    have hChkSz3 : ReceiptCheckpoint.size.toNat ≤ (c.acctOrEmpty (ms[3]'(by simp [ms])).key).data.size := by
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hChkSz]
      decide
    have hPoolSz2 : EpochPool.size.toNat ≤ (c.acctOrEmpty (ms[2]'(by simp [ms])).key).data.size := by
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hPoolSz]
      decide
    have hDisjKT := slot_data_disjoint_key S (i := 3) (j := 1) (by simp [ms]) (by simp [ms])
      (by decide) hChkSz3
    have hDisjPT := slot_data_disjoint_key S (i := 2) (j := 1) (by simp [ms]) (by simp [ms])
      (by decide) hPoolSz2
    have hMem := mem_eq_of_data_writesOnly S hPostSub.1
      (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine ⟨3, by simp [ms], Or.inr rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨2, by simp [ms], Or.inl rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
    have hPoolWrM := slot_writable_meta S (j := 2) (by simp [ms]) hPoolWr
    have hChkWrM := slot_writable_meta S (j := 3) (by simp [ms]) hChkWr
    have hPoolBM := bytesMatch_post_of_hdr_kept S hLive (j := 2) (by simp [ms]) hPoolWrM
      (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hMem.2 2 (by simp [ms])).1 (hMem.2 2 (by simp [ms])).2
    have hChkBM := bytesMatch_post_of_hdr_kept S hLive (j := 3) (by simp [ms]) hChkWrM
      (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hMem.2 3 (by simp [ms])).1 (hMem.2 3 (by simp [ms])).2
    have hPoolPost := hPoolBM.2.pool (by
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPoolBM ⊢
      omega)
    have hChkPostM := hChkBM.2.chk (by
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hChkBM ⊢
      omega)
    simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPoolPost hChkPostM
    have hITgt := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hIRec := serializeTx_slot_info c ms sg ix pid S.bounds (j := 4) (by simp [ms])
      (nonDup_of_local S (j := 4) (by simp [ms]))
    have hIOwn := serializeTx_slot_info c ms sg ix pid S.bounds (j := 5) (by simp [ms])
      (nonDup_of_local S (j := 5) (by simp [ms]))
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    rw [runInc_of_ok hDisp]
    have hRecOwn := hSub.1.2.2.2.2.1
    have hRecLen := hSub.1.2.2.2.2.2.1
    rw [hIRec.2.2.2.2.1, hTgtPre] at hRecOwn
    rw [hTgtPre] at hRecLen hTgtKindLe hOwnKeyEq
    have hRecSz : (c.acctOrEmpty receipt.key).data.size =
        (if (tgtOf c target.key).targetKind = 0 then 152 else 136) := by
      have h := slot_dataLen_toNat S (j := 4) (by simp [ms])
      rw [hRecLen] at h
      by_cases hK0 : (tgtOf c target.key).targetKind = 0
      · simp only [hK0, ↓reduceIte] at h ⊢
        exact h.symm
      · simp only [hK0, ↓reduceIte] at h ⊢
        exact h.symm
    have hOwnEqRec : owner.key = byteArrayReadPubkey (c.acctOrEmpty receipt.key).data
        (if (tgtOf c target.key).targetKind = 0 then 40 else 48) := by
      rw [hIOwn.2.2.2.1] at hOwnKeyEq
      by_cases hK0 : (tgtOf c target.key).targetKind = 0
      · simp only [hK0, ↓reduceIte] at hOwnKeyEq ⊢
        have h := slot_readPubkey_eq S (j := 4) (by simp [ms]) (off := 40) (by
          simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hRecSz]
          simp only [hK0, ↓reduceIte]
          decide)
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at h
        exact hOwnKeyEq.trans h
      · simp only [hK0, ↓reduceIte] at hOwnKeyEq ⊢
        have h := slot_readPubkey_eq S (j := 4) (by simp [ms]) (off := 48) (by
          simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hRecSz]
          simp only [hK0, ↓reduceIte]
          decide)
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at h
        exact hOwnKeyEq.trans h
    have hCapPos := hSub.2.2.2.1
    have hEarly := hSub.2.2.2.2.1
    rw [hPoolPre] at hCapPos
    rw [hCfgPre, hPoolPre, hSlotEq] at hEarly
    have hChkLast := hPostSub.2.1
    have hPoolScore := hPostSub.2.2.2.2.1
    have hChkTgt := hPostSub.2.2.2.2.2.2 hAboveT hDisjKT hDisjPT
    rw [hPoolPre] at hChkLast hPoolScore
    rw [hITgt.2.2.2.1] at hChkTgt
    refine ⟨(slot_signer_iff S (j := 5) (by simp [ms])).mp hOwnSg, hRecOwn, hTgtKindLe,
      hRecSz, hOwnEqRec, hEarly, hCapPos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (ReceiptCheckpoint.readBytes ((commitTx c ms sg post).acctOrEmpty chk.key).data).magic = _
      rw [hChkPostM]
      exact hPostEx.1
    · change (ReceiptCheckpoint.readBytes ((commitTx c ms sg post).acctOrEmpty chk.key).data).hasClaimed = _
      rw [hChkPostM]
      exact hPostEx.2
    · change (ReceiptCheckpoint.readBytes ((commitTx c ms sg post).acctOrEmpty chk.key).data).lastEpoch = _
      rw [hChkPostM]
      exact hChkLast
    · change (ReceiptCheckpoint.readBytes ((commitTx c ms sg post).acctOrEmpty chk.key).data).target = _
      rw [hChkPostM]
      exact hChkTgt
    · change (poolOf c pool.key).totalScore.toNat ≤
        (EpochPool.readBytes ((commitTx c ms sg post).acctOrEmpty pool.key).data).totalScore.toNat
      rw [hPoolPost, hPoolScore]
      exact Nat.le_add_right ..
    · intro k hkP hkK
      exact commitTx_frame_full S.bounds hLive
        (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
        hMem.1 (fun h => h.elim hkP hkK)
  · intro c pid cfg target pool chk receipt owner rest sg ix ms S hLen hTag c0 p0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleSubmitReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 2) (opcodeInput_of_bounds S.bounds 2 (by omega) hTag)).symm.trans hDisp
    rcases hBad with hNoSg | hLate
    · obtain ⟨_, _, _, _, _, _, _, _, _, hpSg, _, hc1, hc2, hc3, hc4, hc5, _, hOwnSg, _⟩ :=
        submitReceipt_requires_owner_signer ACC_MEM_LO (serializeTx c ms sg ix pid) post hRun
      obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hpSg
      have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
      have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT ▸ hc2)
      have hK := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hP ▸ hc3)
      have hR := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms]) (hK ▸ hc4)
      have hO := nextCursor_eq_of_bounds S.bounds (j := 4) (by simp [ms]) (hR ▸ hc5)
      subst hO
      exact hNoSg ((slot_signer_iff S (j := 5) (by simp [ms])).mp hOwnSg)
    · obtain ⟨_, _, _, _, _, _, _, _, hpSub, hc1Sub, hc2Sub, _, _, hSub⟩ :=
        incentives_submitReceipt_readonly_and_anti_double_count ACC_MEM_LO (serializeTx c ms sg ix pid) post
          (sp_ge 265 (by decide)) sp_le hRun
      obtain ⟨_, _, _, _, _, _, _, hpEx, hc1Ex, hc2Ex, _, hCfgLen, _, hPoolLen, _, _, _, _, _⟩ :=
        submit_extra (sp_ge 265 (by decide)) sp_le hRun
      obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hpSub
      have hT1 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Sub
      have hP1 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT1 ▸ hc2Sub)
      subst hT1
      subst hP1
      obtain ⟨_, hCfgEx, _, _⟩ := parse_eq_of_bounds S.bounds hpEx
      subst hCfgEx
      have hT2 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Ex
      have hP2 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT2 ▸ hc2Ex)
      subst hT2
      subst hP2
      have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
        have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
        rw [hCfgLen] at h
        exact h.symm
      have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
        have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
        rw [hPoolLen] at h
        exact h.symm
      have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
        ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
      have hPoolPre : EpochPool.read (serializeTx c ms sg ix pid)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = poolOf c pool.key :=
        ((bytesMatch_pre S (j := 2) (by simp [ms])).pool hPoolSz).symm
      have hEarly := hSub.2.2.2.2.1
      have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
      rw [hCfgPre, hPoolPre, hSlotEq] at hEarly
      exact Nat.not_lt.mpr hLate hEarly

/-! ### 2. Op 5 (`AllocRecord`) Universal Proof -/

private theorem alloc_pos_core {c : Chain} {pid : Pubkey} {payer record sysProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c (payer :: record :: sysProg :: rest) sg ix pid)
    (hLen : 74 ≤ ix.size) (hTag : byteArrayRead ix 0 = 5)
    (hOk : incDispatchWith c pid (payer :: record :: sysProg :: rest) sg ix cpiH = .ok () post) :
    (byteArrayRead ix 1).toNat ≤ 3 ∧ sysProg.key = systemProgId ∧
    (∀ inv ∈ post.cpiTrace,
      readPubkey (serializeTx c (payer :: record :: sysProg :: rest) sg ix pid) inv.progKeyPtr =
        systemProgId) := by
  let ms := payer :: record :: sysProg :: rest
  have hRun : handleAllocRecord ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH } =
      .ok () post :=
    (dispatch_eq_of_opcode (op := 5)
      (opcodeInput_with_cpi S.bounds 5 (by omega) hTag (cpiH := cpiH))).symm.trans hOk
  have hLo : 616 ≤ ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp.toNat :=
    sp_ge (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid) 616 (by decide)
  have hHi : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp.toNat ≤
      STACK_MEM_HI.toNat := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, hc1, hc2, _, _, _, hKindLe, hK0, hK1, hK2, hK3⟩ :=
    incentives_allocRecord_system_only_and_canonical_pda ACC_MEM_LO
      { serializeTx c ms sg ix pid with cpiHandler := cpiH } post hLo hHi hRun
  obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_with_cpi S.bounds hp
  have hR := nextCursor_eq_with_cpi S.bounds (j := 0) (by simp) hc1
  have hSy := nextCursor_eq_with_cpi S.bounds (j := 1) (by simp) (hR ▸ hc2)
  subst hR
  subst hSy
  have hb1 : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).readU8
      ((afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) + 1) = byteArrayRead ix 1 :=
    serializeTx_ix_readU8 (progId := pid) S.bounds
      (s := { serializeTx c ms sg ix pid with cpiHandler := cpiH }) (fun _ _ => rfl) (off := 1)
      (by omega)
  have hKindEq : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).readU8
      ((afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) + 1) = byteArrayRead ix 1 := hb1
  rw [hKindEq] at hKindLe hK0 hK1 hK2 hK3
  have hKindNat : (byteArrayRead ix 1).toNat ≤ 3 := UInt8.le_iff_toNat_le.mp hKindLe
  have hAlloc : ∃ invs,
      accKey { serializeTx c ms sg ix pid with cpiHandler := cpiH }
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) = systemProgId ∧
      post.cpiTrace =
        ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).cpiTrace ++ invs ∧
      ∀ inv ∈ invs,
        inv.progKeyPtr = AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) := by
    have hCases : byteArrayRead ix 1 = 0 ∨ byteArrayRead ix 1 = 1 ∨
        byteArrayRead ix 1 = 2 ∨ byteArrayRead ix 1 = 3 := by
      have h0 : (0 : UInt8).toNat = 0 := rfl
      have h1 : (1 : UInt8).toNat = 1 := rfl
      have h2 : (2 : UInt8).toNat = 2 := rfl
      have h3 : (3 : UInt8).toNat = 3 := rfl
      rcases Nat.lt_or_eq_of_le hKindNat with hLt3 | hEq3
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hLt3) with hLt2 | hEq2
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hLt2) with hLt1 | hEq1
          · exact Or.inl (UInt8.toNat_inj.mp (by omega))
          · exact Or.inr (Or.inl (UInt8.toNat_inj.mp (by omega)))
        · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp (by omega))))
      · exact Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp (by omega))))
    rcases hCases with hk | hk | hk | hk
    · obtain ⟨hSys, _, _, _, invs, hTr, hIn⟩ := hK0 hk
      exact ⟨invs, hSys, hTr, hIn⟩
    · obtain ⟨hSys, _, _, _, invs, hTr, hIn⟩ := hK1 hk
      exact ⟨invs, hSys, hTr, hIn⟩
    · obtain ⟨hSys, _, _, _, invs, hTr, hIn⟩ := hK2 hk
      exact ⟨invs, hSys, hTr, hIn⟩
    · obtain ⟨hSys, _, _, _, invs, hTr, hIn⟩ := hK3 hk
      exact ⟨invs, hSys, hTr, hIn⟩
  obtain ⟨invs, hSysKey, hTr, hIn⟩ := hAlloc
  have hISys := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
    (nonDup_of_local S (j := 2) (by simp))
  have hWithCpiKey : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : AccountView),
      accKey { s with cpiHandler := h } p = readPubkey s (AccountView.keyPtr p) :=
    fun _ _ _ => rfl
  rw [hWithCpiKey] at hSysKey
  have hKeyEq : sysProg.key = systemProgId := by
    have h1 : readPubkey (serializeTx c ms sg ix pid)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = sysProg.key :=
      hISys.2.2.2.1
    exact h1.symm.trans hSysKey
  refine ⟨hKindNat, hKeyEq, fun inv hMem => ?_⟩
  have hWithCpi : ∀ (s : SvmState) (h : VerifyCpiHandler), ({ s with cpiHandler := h }).cpiTrace = s.cpiTrace :=
    fun _ _ => rfl
  have hEmpty : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).cpiTrace = [] :=
    (hWithCpi (serializeTx c ms sg ix pid) cpiH).trans (serializeTx_cpiTrace_empty c ms sg ix pid)
  rw [hEmpty, List.nil_append] at hTr
  rw [hTr] at hMem
  rw [hIn inv hMem]
  exact hISys.2.2.2.1.trans hKeyEq

theorem op5_allocRecord_proved : Op5AllocRecord := by
  refine ⟨fun c pid payer record sysProg rest sg ix cpiH post S hLen hTag hOk =>
      alloc_pos_core S hLen hTag hOk, ?_⟩
  intro c pid payer record sysProg rest sg ix cpiH ms S hLen hTag hBad
  apply not_succeeded_of_not_ok
  intro post hOk
  have hPos := alloc_pos_core S hLen hTag hOk
  rcases hBad with hGt | hNe
  · omega
  · exact hNe hPos.2.1

/-! ### 3. Op 3 (`ClaimEpoch` + SPL `MintTo` Custody & Unconditional Frame) Universal Proof -/

private theorem cpiHandler_eq_of_cpiFree {α : Type} {m : SolanaM α}
    (hf : CpiHandlerFree m) {s s' : SvmState} {a : α} (h : m s = .ok a s') :
    s'.cpiHandler = s.cpiHandler := by
  have h2 := hf s.cpiHandler s s' a h
  have hEq : { s with cpiHandler := s.cpiHandler } = s := rfl
  rw [hEq] at h2
  have hS := (SvmStep.ok.inj (h.symm.trans h2)).2
  simpa using congrArg SvmState.cpiHandler hS

private theorem getClockSlot_priv {r : UInt64} {s s' : SvmState}
    (h : getClockSlot s = .ok r s') : s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold getClockSlot at h
  obtain ⟨buf, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, s3, h5, h6⟩ := (bind_ok_iff ..).mp h4
  have hs1 : s1.callerSlotPrivileges = s.callerSlotPrivileges := by
    unfold stackAlloc rawStackAlloc at h1
    cases h1
    rfl
  have hs2 : s2.callerSlotPrivileges = s1.callerSlotPrivileges := by
    unfold getClock sysGetClock at h3
    split at h3
    · cases h3
      rfl
    · split at h3
      · cases h3
      · cases h3
        rfl
  have hs3 : s3.callerSlotPrivileges = s2.callerSlotPrivileges := by
    unfold SolanaM.require at h5
    split at h5
    · cases h5
      rfl
    · cases h5
  cases h6
  exact hs3.trans (hs2.trans hs1)

theorem claimPrefix_extra {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : claimPrefix input s = .ok args mid) :
    ∃ n cfg ix progId pool chk owner mint destTok incAuth tokProg payout,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pool s ∧ AccountView.nextCursor pool s = .ok chk s ∧
      AccountView.nextCursor chk s = .ok owner s ∧ AccountView.nextCursor owner s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok destTok s ∧
      AccountView.nextCursor destTok s = .ok incAuth s ∧
      AccountView.nextCursor incAuth s = .ok tokProg s ∧
      args = (tokProg, mint, destTok, incAuth, payout, AccountView.keyPtr cfg,
        (IncentiveConfig.read s (AccountView.dataPtr cfg)).pdaBump) ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (chk + ABI.accIsWritableOffset) ≠ 0 ∧
      accKey s tokProg = splTokenProgId ∧
      (IncentiveConfig.read s (AccountView.dataPtr cfg)).mint = accKey s mint ∧
      0 < (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).epochScore.toNat ∧
      0 < (EpochPool.read s (AccountView.dataPtr pool)).totalScore.toNat ∧
      mid.cpiHandler = s.cpiHandler ∧
      mid.callerSlotPrivileges = s.callerSlotPrivileges ∧
      mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      s.stackSp.toNat - 48 ≤ mid.stackSp.toNat ∧
      (SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        SpanValid (AccountView.dataPtr pool) EpochPool.size →
        WritesOnly s mid [(AccountView.dataPtr chk, ReceiptCheckpoint.size),
          (AccountView.dataPtr pool, EpochPool.size)]) := by
  have hCpiEq : mid.cpiHandler = s.cpiHandler :=
    cpiHandler_eq_of_cpiFree (by cpi_free) h
  unfold claimPrefix claimOpenSlot checkRec checkTokenProg at h
  simp only [bind_assoc] at h
  svm_symexec h
  subst hret
  have hTokKey : accKey s tokProg = splTokenProgId := by
    unfold accKey readPubkey splTokenProgId
    rw [u64_add_0] at hreq_13
    rw [hreq_13.1.1.1, hreq_13.1.1.2, hreq_13.1.2, hreq_13.2]
  have hPriv1 : s₁.callerSlotPrivileges = s.callerSlotPrivileges := getClockSlot_priv hgetClockSlot
  have hPriv2 : s₂.callerSlotPrivileges = s₁.callerSlotPrivileges := by
    rw [((Math.mulDiv64_ok_iff ..).mp hmulDiv).2.2]
  have hPrivMid : mid.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hs₄, hs₃]
    exact hPriv2.trans hPriv1
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, owner, mint, destTok, incAuth, tokProg, payout,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, rfl,
    hreq_2, hreq_5, hreq_8, hreq_11, hreq_12, hTokKey, hkey_4,
    UInt64.lt_iff_toNat_lt.mp hreq_16.1.1, UInt64.lt_iff_toNat_lt.mp hreq_16.1.2,
    hCpiEq, hPrivMid, Nat.le_trans hframe.spLe hHi, ?_,
    fun validChk validPool => by close_writes_only hframe⟩
  unfold MathSpecs.StackStep at *
  omega

theorem splV1_mintTo_checks {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {mint tok auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 9) (hOp : mem inv.dataPtr = 7)
    (hResolved : resolveDefaultCpiInfos mem inv = some (mint :: tok :: auth :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    cpiCalleeIsWritable mem inv 0 mint = true ∧ cpiCalleeIsWritable mem inv 1 tok = true ∧
    memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem tok.ownerPtr inv.progKeyPtr = true ∧
    mint.dataLen = 82 ∧ tok.dataLen = 165 := by
  obtain ⟨hNotSys, hIsTok⟩ := isSplTokenV1Inv_flags hProg
  have hL1 : ¬ inv.dataLen < 1 := UInt64.not_lt.mpr (UInt64.le_trans (by decide) hLen)
  have hL9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hL1, hL9, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide] at hOk
  split at hOk
  · cases hOk
  next hChk =>
    have hChkF : (!cpiCalleeIsWritable mem inv 0 mint || !cpiCalleeIsWritable mem inv 1 tok ||
        !cpiCalleeIsSigner mem inv 2 auth || !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
        !memEq32 mem tok.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) || !(tok.dataLen == 165) ||
        mem (mint.dataPtr + 45) != 1 || memReadU32 mem mint.dataPtr != 1 ||
        !memEq32 mem (mint.dataPtr + 4) auth.keyPtr || mem (tok.dataPtr + 108) != 1 ||
        !memEq32 mem tok.dataPtr mint.keyPtr) = false := Bool.eq_false_iff.mpr hChk
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq, beq_iff_eq] at hChkF
    exact ⟨hChkF.1.1.1.1.1.1.1.1.1.1.1, hChkF.1.1.1.1.1.1.1.1.1.1.2,
      hChkF.1.1.1.1.1.1.1.1.2, hChkF.1.1.1.1.1.1.1.2,
      hChkF.1.1.1.1.1.1.2, hChkF.1.1.1.1.1.2⟩

theorem prepared_mem_above (q : SignedMint.Request) (s : SvmState) (b : Ptr)
    (hFit : b.toNat + 96 ≤ 2 ^ 64) (hEq : b = s.stackSp - 96) (hSp : 96 ≤ s.stackSp.toNat)
    (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) :
    (SignedMint.prepared q s b).mem x = s.mem x := by
  have hbNat : b.toNat = s.stackSp.toNat - 96 := hEq ▸ u64_sub_toNat_noWrap hSp
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hBase24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hOk : writePdaSigner3 (b + 24) q.tag q.seed q.bump
      (((({ s with stackSp := b }.writeU64 (b + 0) q.mint).writeU64 (b + 8) q.dest).writeU64
        (b + 16) q.auth)) = .ok (b + 24 + 56) (SignedMint.prepared q s b) := rfl
  obtain ⟨_, _, _, _, _, _, _, hFr, _⟩ := CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _
    (by omega) hOk
  have h1 : (SignedMint.prepared q s b).mem x =
      ((((({ s with stackSp := b }.writeU64 (b + 0) q.mint).writeU64 (b + 8) q.dest).writeU64
        (b + 16) q.auth))).mem x := by
    apply hFr x
    intro hIn
    unfold inSpanNat at hIn
    omega
  rw [h1]
  have hNot (off : UInt64) (ho : off.toNat ≤ 16) : ¬ inSpan (b + off) 8 x := by
    intro hIn
    unfold inSpan at hIn
    have hOff : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hNW (off : UInt64) (ho : off.toNat ≤ 16) : (b + off).toNat + 8 ≤ 2 ^ 64 := by
    have hOff : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    omega
  rw [mem_writeU64_outside_span _ _ _ _ (hNW 16 (by decide)) (hNot 16 (by decide)),
    mem_writeU64_outside_span _ _ _ _ (hNW 8 (by decide)) (hNot 8 (by decide)),
    mem_writeU64_outside_span _ _ _ _ (hNW 0 (by decide)) (hNot 0 (by decide))]

theorem prepared_sp_and_handler (q : SignedMint.Request) (s : SvmState) (b : Ptr)
    (hFit : b.toNat + 96 ≤ 2 ^ 64) :
    (SignedMint.prepared q s b).stackSp = b ∧
    (SignedMint.prepared q s b).cpiHandler = s.cpiHandler ∧
    (SignedMint.prepared q s b).callerSlotPrivileges = s.callerSlotPrivileges := by
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hBase24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by omega)
  let t0 := ((({ s with stackSp := b }.writeU64 (b + 0) q.mint).writeU64 (b + 8) q.dest).writeU64
    (b + 16) q.auth)
  have hOk : writePdaSigner3 (b + 24) q.tag q.seed q.bump t0 =
      .ok (b + 24 + 56) (SignedMint.prepared q s b) := rfl
  obtain ⟨_, hSp, hCpi, _, _, _, _, _, _⟩ := CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _
    (by omega) hOk
  have hBind : (do
      storeU32 (b + 24) 0 q.tag
      storeU8 (b + 24) 4 q.bump
      storeU64 (b + 24 + 8) 0 (b + 24)
      storeU64 (b + 24 + 8) 8 4
      storeU64 (b + 24 + 8) 16 q.seed
      storeU64 (b + 24 + 8) 24 32
      storeU64 (b + 24 + 8) 32 (b + 24 + 4)
      storeU64 (b + 24 + 8) 40 1
      storeU64 (b + 24 + 56) 0 (b + 24 + 8)
      storeU64 (b + 24 + 56) 8 3
      Pure.pure ()) t0 = .ok () (SignedMint.prepared q s b) := by
    change (writePdaSigner3 (b + 24) q.tag q.seed q.bump >>= fun _ => Pure.pure ()) t0 = _
    simp only [Bind.bind, SolanaM.bind, hOk, Pure.pure, SolanaM.pure]
  obtain ⟨s10, _, _, _, _, _, hPriv, _, _, hK⟩ :=
    SplTokenSpecs.pda3_stores_bind_ok (by omega) hBind
  cases hK
  exact ⟨hSp, hCpi, hPriv⟩


end Percolator.Incentives.Proofs
