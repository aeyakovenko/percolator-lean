import Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers
import LeanSVM.Verify.Hygiene

/-!
Universal `AuthenticCpi` (`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`)
postcondition through `sysInvokeSignedC` for compiled Core Op 12 (`handleLiquidate`) takeover CPI:
preserves outer slot 0 (`vault`) and outer slot 9 (`vaultPfl`, CPI index 7) `OpenPortfolioAt` fields
in BOTH `.direct` and `.committed` writeback modes.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverAuth

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticCorePoolVm
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiAuth
open Percolator.Verify.TypedVaultQueueCpiSys Percolator.Verify.TypedVaultQueueCpiLiqGeom
open Percolator.Verify.TypedVaultQueueCpiLiqPost Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers

private theorem readU32_eq_of_off {s1 s2 : SvmState} {p1 p2 off : Ptr}
    (h : ∀ k < 4, s1.mem (p1 + UInt64.ofNat (off.toNat + k)) = s2.mem (p2 + UInt64.ofNat (off.toNat + k))) :
    s1.readU32 (p1 + off) = s2.readU32 (p2 + off) := by
  have hb (k : Nat) (hk : k < 4) : s1.mem (p1 + off + UInt64.ofNat k) = s2.mem (p2 + off + UInt64.ofNat k) := by
    rw [u64_add_assoc, u64_add_assoc, show off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
    exact h k hk
  unfold SvmState.readU32
  rw [show s1.mem (p1 + off) = s2.mem (p2 + off) by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hb 0 (by decide),
    show s1.mem (p1 + off + 1) = s2.mem (p2 + off + 1) from hb 1 (by decide),
    show s1.mem (p1 + off + 2) = s2.mem (p2 + off + 2) from hb 2 (by decide),
    show s1.mem (p1 + off + 3) = s2.mem (p2 + off + 3) from hb 3 (by decide)]

private theorem readPk_eq_of_off {s1 s2 : SvmState} {p1 p2 off : Ptr}
    (h : ∀ k < 32, s1.mem (p1 + UInt64.ofNat (off.toNat + k)) = s2.mem (p2 + UInt64.ofNat (off.toNat + k))) :
    readPubkey s1 (p1 + off) = readPubkey s2 (p2 + off) := by
  rw [← memReadPubkey_eq_readPubkey]
  exact memReadPubkey_eq_readPubkey_of_bytes fun k hk => by
    rw [u64_add_assoc, u64_add_assoc, show off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
    exact h k hk

/-- Universal `AuthenticCpi` postcondition through `sysInvokeSignedC` for Core Op 12 takeover CPI. -/
theorem authenticCpi_sysInvoke_takeover {percProgId : Pubkey}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s t : SvmState} {mi : CpiAccountInfo}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (hProg : isProgInv percProgId s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens))
    (hDl : (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).dataLen = 10)
    (hOp : s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).dataPtr = IxOp.liquidate)
    (hMi : cpiMetaInfo s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) 7 = some mi)
    (hAllow7 : cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) mi = true)
    (hOwn7 : memEq32 s.mem mi.ownerPtr (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).progKeyPtr = true)
    (hLen9 : 9 ≤ (decodeCpiMetas s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).metasPtr
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).metasLen.toNat).length)
    (hNd7 : ∀ resolved, resolveCpiInfos s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) = some resolved →
      ∀ h7 : 7 < (cpiCalleeAccSpecs s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens)).length,
      ((cpiCalleeAccSpecs s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens))[7]'h7).isDup = false)
    (hGeom : TakeoverSlot7Geom s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) mi)
    {v0Ptr : Ptr} {v0Len : Nat}
    (hV0Out : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) info = true →
      ∀ x : Ptr, inSpanNat v0Ptr v0Len x →
        ¬ (x - info.lamportsPtr < 8) ∧ ¬ (x - info.ownerPtr < 32) ∧
        ¬ (x - (info.infoPtr + 16) < 8) ∧ ¬ (x - (info.lamportsPtr + 8) < 8) ∧
        ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE) ∧
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens
    cpiPrivilegesValid s.mem inv = true ∧
    (∀ x : Ptr, inSpanNat v0Ptr v0Len x → t.mem x = s.mem x) ∧
    readPubkey t mi.ownerPtr = percProgId ∧
    t.readU64 (mi.lamportsPtr + 8) = PflOff.size ∧
    t.readU32 (mi.dataPtr + PflOff.magic) = s.readU32 (mi.dataPtr + PflOff.magic) ∧
    readPubkey t (mi.dataPtr + PflOff.dex) = readPubkey s (mi.dataPtr + PflOff.dex) ∧
    readPubkey t (mi.dataPtr + PflOff.owner) = readPubkey s (mi.dataPtr + PflOff.owner) ∧
    readPubkey t (mi.dataPtr + PflOff.matcherCtx) = readPubkey s (mi.dataPtr + PflOff.matcherCtx) ∧
    ∃ cs cs', CoreOp12TakeoverCert cs cs' (cpiCalleeAccSpecs s.mem inv) := by
  intro inv
  obtain ⟨hPriv, hRc0, hLens, hWb⟩ := sysInvokeSignedC_ok0 hCall
  let res := s.cpiHandler s.mem inv
  have hCallPair : s.cpiHandler s.mem inv = (0, res.2) := Prod.ext hRc0 rfl
  rw [hAuth] at hCallPair
  obtain ⟨cs, cs', hM, hv, hDisp, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCallPair
  obtain ⟨_, resolved, hRes, _, _⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved _ _ _ _ _ _ hProg hCallPair
  change resolveCpiInfos s.mem inv = some resolved at hRes
  have hResLen : 9 ≤ resolved.length := by
    have h1 := resolveCpiInfos_length hRes
    have h2 := decodeCpiMetas_length s.mem inv.metasPtr inv.metasLen.toNat
    have h3 : 9 ≤ (decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat).length := hLen9
    omega
  have hSpecsLen : 9 ≤ (cpiCalleeAccSpecs s.mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hResLen
  have hNd7' : ((cpiCalleeAccSpecs s.mem inv)[7]'(by omega)).isDup = false :=
    hNd7 resolved hRes (by
      change 7 < (cpiCalleeAccSpecs s.mem inv).length
      omega)
  have hR7 : resolved[7]'(by omega) = mi := resolved_at_k hRes (by omega) hMi
  have hSpec7 : (cpiCalleeAccSpecs s.mem inv)[7]'(by omega) = cpiCalleeAccSpec s.mem inv mi := by
    have hSpecOf : cpiCalleeAccSpecs s.mem inv = cpiCalleeAccSpecsOf s.mem inv resolved := by
      unfold cpiCalleeAccSpecs
      rw [hRes]
    rw [← hR7]
    simp only [hSpecOf] at hNd7' ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq s.mem inv resolved (by omega) hNd7'
  have hSz7 : ((cpiCalleeAccSpecs s.mem inv)[7]'(by omega)).dataLen = PflOff.size := by
    rw [hSpec7]
    exact hGeom.miLen
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) + 8) = IxOp.liquidate := by
    have h := marshalCpiCalleeState_ix_byte hM (by rw [hDl]
                                                   decide : 0 < inv.dataLen.toNat)
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] using h
  obtain ⟨hHdr7, hMag7, hDex7, hOwn7P, hCtx7, hCert7⟩ := core_liquidate_slot7_pres (hDl ▸ hv)
    (marshalCpiCalleeState_fields hM).2.2.1 hIx0 hSpecsLen hNd7' hSz7 hDisp
  have hMiMem : mi ∈ inv.infos := mi_mem_of_cpiMetaInfo hMi
  have hMiLens := List.all_eq_true.mp hLens mi hMiMem
  simp only [hAllow7, hOwn7, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMiLens
  have hNe7 (j : Nat) (hj : j < resolved.length) (h7j : 7 < j)
      (hndj : ((cpiCalleeAccSpecs s.mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                    exact hj)).isDup = false) : resolved[j]'hj ≠ mi :=
    fun heq => resolved_ne_of_nonDup_gt hRes hj h7j hndj (heq.trans hR7.symm)
  have hPropData (off : Nat) (hOff : off < PflOff.size.toNat) :
      res.2 (mi.dataPtr + UInt64.ofNat off) =
        cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7) + UInt64.ofNat off) := by
    rw [hPropEq]
    have hOffMi : off < mi.dataLen.toNat := hGeom.miLen.symm ▸ hOff
    have h := commitCpiCalleeWritable_data_byte s.mem inv cs' hRes (i := 7) (by omega) hNd7' (off := off)
      (hR7.symm ▸ hAllow7) (hR7.symm ▸ hOwn7) (hR7.symm ▸ hGeom.miNW) (hR7.symm ▸ hOffMi)
      (hR7.symm ▸ span_not_in8 hGeom.selfLamD hOffMi hGeom.miNW)
      (fun j hj h7j hNdj _ => by
        obtain ⟨hdD, hdO, hdL, hdL8, hdI, _⟩ := hGeom.other (resolved[j]'hj)
          (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) (hNe7 j hj h7j hNdj)
        exact hR7.symm ▸ ⟨span_not_nat hdO hOffMi hGeom.miNW, span_not_nat hdI hOffMi hGeom.miNW,
          span_not_nat hdL8 hOffMi hGeom.miNW, span_not_nat hdD hOffMi hGeom.miNW,
          span_not_in8 hdL hOffMi hGeom.miNW⟩)
    simpa only [hR7] using h
  have hv10 : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 10 := hDl ▸ hv
  have hSl7 := hv10.slotsValid 7 (by omega)
  simp only [ValidAccSlot, hNd7', Bool.false_eq_true, ↓reduceIte] at hSl7
  have h7b := dataPtr_bounds_of_valid hv10 (by omega) hNd7' hSz7
  have h7NW : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7).toNat + 88 ≤ 2 ^ 64 := by
    have h1 := h7b.1.2
    have h2 := h7b.2.1
    omega
  have hPropOwn : memReadPubkey res.2 mi.ownerPtr = percProgId := by
    have hProgEq : memReadPubkey s.mem inv.progKeyPtr = percProgId := by
      rcases percProgId with ⟨w0, w1, w2, w3⟩
      rcases hProg with ⟨e0, e1, e2, e3⟩
      unfold memReadPubkey
      rw [e0, e1, e2, e3]
    have hO7 : readPubkey cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7 + ABI.accOwnerOffset) = percProgId := by
      have h1 := hSl7.2.2.2.2.2.1
      rw [hSpec7] at h1
      exact h1.trans (((memEq32_iff_memReadPubkey s.mem mi.ownerPtr inv.progKeyPtr).mp hOwn7).trans hProgEq)
    rw [← hO7, hPropEq]
    refine memReadPubkey_eq_readPubkey_of_bytes fun k hk => ?_
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hA : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7 + ABI.accOwnerOffset + UInt64.ofNat k).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7).toNat + 40 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h40]
                                         omega), u64_add_toNat_noWrap (by omega), h40]
    have hK7 := hHdr7 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7 + ABI.accOwnerOffset + UInt64.ofNat k)
      ⟨by omega, by have : (88 : UInt64).toNat = 88 := rfl
                    omega⟩
    rw [← hK7]
    exact commit_slot7_byte hRes (by omega) hR7 hNd7'
      (fun j hj h7j hndj cur => by
        obtain ⟨_, _, _, _, _, hdD, hdO, hdL, hdL8, hdI, _⟩ := hGeom.other (resolved[j]'hj)
          (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) (hNe7 j hj h7j hndj)
        exact commitOne_outside (span_not_in8 hdL hk hGeom.ownNW) (span_not_nat hdD hk hGeom.ownNW)
          (span_not_nat hdI hk hGeom.ownNW) (span_not_nat hdL8 hk hGeom.ownNW) (span_not_nat hdO hk hGeom.ownNW))
      (fun cur => commitOne_at_owner hAllow7 hk hGeom.ownNW hGeom.ownLam hGeom.ownLen hGeom.ownInfo hGeom.ownData)
  have hPropLen : memReadU64 res.2 (mi.lamportsPtr + 8) = PflOff.size := by
    have hL7 : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7 + ABI.accDataLenOffset) = PflOff.size := by
      have h1 := hSl7.2.2.2.2.2.2.2.1
      rw [hSz7] at h1
      exact h1
    rw [← hL7, hPropEq]
    refine memReadU64_eq_readU64_of_bytes fun k hk => ?_
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hA : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7 + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7).toNat + 80 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h80]
                                         omega), u64_add_toNat_noWrap (by omega), h80]
    have hK7 := hHdr7 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7 + ABI.accDataLenOffset + UInt64.ofNat k)
      ⟨by omega, by have : (88 : UInt64).toNat = 88 := rfl
                    omega⟩
    rw [← hK7]
    exact commit_slot7_byte hRes (by omega) hR7 hNd7'
      (fun j hj h7j hndj cur => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hdD, hdO, hdL, hdL8, hdI⟩ := hGeom.other (resolved[j]'hj)
          (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) (hNe7 j hj h7j hndj)
        exact commitOne_outside (span_not_in8 hdL hk hGeom.lenNW) (span_not_nat hdD hk hGeom.lenNW)
          (span_not_nat hdI hk hGeom.lenNW) (span_not_nat hdL8 hk hGeom.lenNW) (span_not_nat hdO hk hGeom.lenNW))
      (fun cur => commitOne_at_len hAllow7 hk hGeom.lenNW hGeom.lenLam hGeom.lenData)
  have hMaxLen : cpiWritebackDataLen mi.dataLen (memReadU64 res.2 (mi.infoPtr + 16)) = PflOff.size := by
    rw [hGeom.miLen, hMiLens.1.1.2.trans hPropLen]
    decide
  have hMiWin (x : Ptr) (hCond : x - mi.ownerPtr < 32 ∨ x - (mi.lamportsPtr + 8) < 8 ∨
      x - mi.dataPtr < PflOff.size) : t.mem x = res.2 x := by
    rw [hWb x]
    have hWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = true := by
      unfold cpiAddrWritable
      apply List.any_eq_true.mpr
      refine ⟨mi, hMiMem, ?_⟩
      dsimp only [cpiAccountWritable, cpiWriteWindowOf]
      rw [hAllow7, hOwn7]
      dsimp only [CpiWriteWindow.contains]
      rw [hMaxLen]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.true_or,
        Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      rcases hCond with h | h | h
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    rw [hWr]
    rfl
  have hDataT (off : Nat) (hOff : off < PflOff.size.toNat) :
      t.mem (mi.dataPtr + UInt64.ofNat off) =
        cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7) + UInt64.ofNat off) :=
    (hMiWin _ (Or.inr (Or.inr (sub_lt_of_add hOff)))).trans (hPropData off hOff)
  have hDataCs (off : Nat) (hOff : off < PflOff.size.toNat) :
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7) + UInt64.ofNat off) =
        s.mem (mi.dataPtr + UInt64.ofNat off) := by
    have h := marshalCpiCalleeState_data_byte hM hRes (k := 7) (by omega) hNd7' (off := off)
      (hR7.symm ▸ hGeom.miLen.symm ▸ hOff)
    simpa only [hR7] using h
  have hPkPres (off : Ptr) (hFit : off.toNat + 32 ≤ PflOff.size.toNat)
      (hEq : readPubkey cs' (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7) + off) =
        readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 7) + off)) :
      readPubkey t (mi.dataPtr + off) = readPubkey s (mi.dataPtr + off) :=
    ((readPk_eq_of_off fun k hk => hDataT _ (by omega)).trans hEq).trans
      (readPk_eq_of_off fun k hk => hDataCs _ (by omega))
  refine ⟨hPriv, ?_, ?_, ?_, ?_, hPkPres PflOff.dex (by decide) hDex7,
    hPkPres PflOff.owner (by decide) hOwn7P, hPkPres PflOff.matcherCtx (by decide) hCtx7,
    ⟨cs, cs', hCert7⟩⟩
  · intro x hx
    rw [hWb x]
    have hNotWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = false := by
      apply Bool.eq_false_iff.mpr
      intro hTrue
      obtain ⟨info, hIn, hAcc⟩ := List.any_eq_true.mp hTrue
      unfold cpiAccountWritable cpiWriteWindowOf at hAcc
      cases hAw : cpiMetaAllowsWrite s.mem inv info
      · simp [hAw] at hAcc
      · obtain ⟨hN1, hN2, hN3, hN4, hN5, hNw⟩ := hV0Out info hIn hAw x hx
        simp only [hAw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAcc
        rcases hAcc with ⟨_, h1⟩ | ⟨_, ((h2 | h3) | h4) | h5⟩
        · exact hN1 h1
        · exact hN2 h2
        · exact hN3 h3
        · exact hN4 h4
        · split at h5
          · have hLe := cpiWritebackDataLen_le_add_max info.dataLen (memReadU64 res.2 (info.infoPtr + 16)) hNw
            exact hN5 (UInt64.lt_iff_toNat_lt.mpr (by
              rw [u64_add_toNat_noWrap hNw]
              exact Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h5) hLe))
          · have := UInt64.lt_iff_toNat_lt.mp h5
            have : (0 : UInt64).toNat = 0 := rfl
            omega
    rw [hNotWr]
    rfl
  · rw [← hPropOwn]
    exact (memReadPubkey_eq_readPubkey_of_bytes (mem := res.2) (s := t) (fun k hk =>
      (hMiWin _ (Or.inl (sub_lt_of_add (w := 32) hk))).symm)).symm
  · rw [← hPropLen]
    exact (memReadU64_eq_readU64_of_bytes (mem := res.2) (s := t) (fun k hk =>
      (hMiWin _ (Or.inr (Or.inl (sub_lt_of_add (w := 8) hk)))).symm)).symm
  · exact ((readU32_eq_of_off fun k hk => hDataT _ (by have : PflOff.magic.toNat + 4 ≤ PflOff.size.toNat := by decide
                                                       omega)).trans hMag7).trans
      (readU32_eq_of_off fun k hk => hDataCs _ (by have : PflOff.magic.toNat + 4 ≤ PflOff.size.toNat := by decide
                                                   omega))

end Percolator.Verify.TypedVaultQueueCpiTakeoverAuth

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverAuth."
