import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.Hygiene
/-!
Fast flat-callee bridge for concrete linked-CPI execution witnesses (Issue #150):
equates `marshalCpiCalleeState progId u.mem inv` with a flat `serializeTx` state `flatS`,
enabling O(1)-memory kernel evaluation of `calleeProg` and `cpiDirectDiffValid` while
discharging `sysInvokeSignedC` in `.committed` mode via `CpiCommitAuto.agave_commit_checks_ok`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpFlatCpiBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto
/-- Flat `serializeTx` state augmented with CPI baseline fields matching `marshalCpiCalleeState`. -/
def flatCalleeState (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) : SvmState :=
  let s := serializeTx c metas signers ix progId
  { s with cpiBaselineMem := some s.mem
           cpiBaselineSlots := cpiBaselineSlotsOf (txAccSpecs c metas signers) }
private theorem cpiSlotByte_eq_slotByte {mem : UInt64 → UInt8} {spec : SerializedAccSpec}
    {info : CpiAccountInfo} {data : ByteArray} {off : Nat}
    (hLen : info.dataLen.toNat = data.size)
    (hBytes : ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k) :
    cpiSlotByte mem spec info off = slotByte spec data off := by
  unfold cpiSlotByte slotByte
  cases spec.isDup
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : off == 0
    · simp [h0]
    · by_cases h1 : off == 1
      · simp [h0, h1]
      · by_cases h2 : off == 2
        · simp [h0, h1, h2]
        · by_cases h3 : off == 3
          · simp [h0, h1, h2, h3]
          · by_cases h88 : off < 88
            · simp [h0, h1, h2, h3, h88]
            · simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
                show ¬ off < 8 from by omega, show ¬ off < 40 from by omega,
                show ¬ off < 72 from by omega, show ¬ off < 80 from by omega, h88, hLen]
              split
              · exact hBytes (off - 88) (by omega)
              · rfl
  · rfl

private theorem readCpiAccsMem_eq_readAccsMem {mem : UInt64 → UInt8} {c : Chain} :
    ∀ {resolved : List CpiAccountInfo} {metas : List TxAccMeta} {specs : List SerializedAccSpec}
      (rel : Nat) (hL : resolved.length = metas.length),
      (∀ i (hi : i < resolved.length),
        let info := resolved[i]'hi
        let data := (c.acctOrEmpty (metas[i]'(hL ▸ hi)).key).data
        info.dataLen.toNat = data.size ∧
        ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k) →
      readCpiAccsMem mem rel (resolved.zip specs) = readAccsMem c rel (metas.zip specs)
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], _, _, hL, _ => by cases hL
  | [], _ :: _, _, _, hL, _ => by cases hL
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | info :: rs, m :: ms, spec :: ss, rel, hL, hAll => by
    simp only [List.zip_cons_cons, readCpiAccsMem, readAccsMem]
    have h0 := hAll 0 (Nat.zero_lt_succ _)
    split
    · exact cpiSlotByte_eq_slotByte h0.1 h0.2
    · exact readCpiAccsMem_eq_readAccsMem (rel - spec.stride.toNat) (Nat.succ.inj hL)
        fun i hi => hAll (i + 1) (Nat.succ_lt_succ hi)

/-- Pointwise equality between `marshalCpiCalleeMem` and flat `serializeMem`. -/
theorem marshalCpiCalleeMem_eq_serializeMem {progId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hSpecs : cpiCalleeAccSpecs mem inv = txAccSpecs c metas signers)
    (hLenM : resolved.length = metas.length)
    (hAccs : ∀ i (hi : i < resolved.length),
      let info := resolved[i]'hi
      let data := (c.acctOrEmpty (metas[i]'(hLenM ▸ hi)).key).data
      info.dataLen.toNat = data.size ∧
      ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k)
    (hIxLen : inv.dataLen.toNat = ix.size)
    (hIxBytes : ∀ k, k < ix.size → mem (inv.dataPtr + UInt64.ofNat k) = byteArrayRead ix k) :
    marshalCpiCalleeMem progId mem inv = serializeMem c metas signers ix progId := by
  funext addr
  unfold marshalCpiCalleeMem serializeMem
  rw [hRes, hSpecs]
  simp only [Option.getD_some]
  split
  · rfl
  · split
    · rfl
    · split
      · exact readCpiAccsMem_eq_readAccsMem _ hLenM hAccs
      · split
        · rw [show inv.dataLen = UInt64.ofNat ix.size from by
            apply UInt64.toNat_inj.mp
            rw [hIxLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hIxLen ▸ inv.dataLen.toNat_lt)]]
        · rw [hIxLen]
          split
          · exact hIxBytes _ (by omega)
          · rfl

/-- Exact `SvmState` equality between `marshalCpiCalleeState` and `flatCalleeState`. -/
theorem marshalCpiCalleeState_eq_flat {progId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hBounds : cpiCalleeMarshalBoundsBool mem inv = true)
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hSpecs : cpiCalleeAccSpecs mem inv = txAccSpecs c metas signers)
    (hLenM : resolved.length = metas.length)
    (hAccs : ∀ i (hi : i < resolved.length),
      let info := resolved[i]'hi
      let data := (c.acctOrEmpty (metas[i]'(hLenM ▸ hi)).key).data
      info.dataLen.toNat = data.size ∧
      ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k)
    (hIxLen : inv.dataLen.toNat = ix.size)
    (hIxBytes : ∀ k, k < ix.size → mem (inv.dataPtr + UInt64.ofNat k) = byteArrayRead ix k)
    (hAlloc : inv.txDataAllocated = 0)
    (hSlot : c.slot = 0) (hTs : c.unixTimestamp = 0) (hEs : c.epochStartTimestamp = 0)
    (hEp : c.epoch = 0) (hLs : c.leaderScheduleEpoch = 0) (hRent : c.rent = ({} : RentSysvar)) :
    marshalCpiCalleeState progId mem inv = some (flatCalleeState c metas signers ix progId) := by
  have hMem := marshalCpiCalleeMem_eq_serializeMem (progId := progId) hRes hSpecs hLenM hAccs hIxLen hIxBytes
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith flatCalleeState serializeTx
  simp only [hBounds, ↓reduceIte, hMem, hSpecs, hAlloc, hSlot, hTs, hEs, hEp, hLs, hRent]
  rfl
/-- Decidable byte-range check helper: `all` over `List.range n` implies pointwise equality. -/
theorem range_all_mem_eq {mem : UInt64 → UInt8} {ptr : UInt64} {data : ByteArray}
    (h : (List.range data.size).all
      (fun k => mem (ptr + UInt64.ofNat k) == byteArrayRead data k) = true) :
    ∀ k, k < data.size → mem (ptr + UInt64.ofNat k) = byteArrayRead data k := fun k hk =>
  beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))
private theorem committed_writeback_mem_eq {u : SvmState} {prop : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hInvInfos : inv.infos = resolved) (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true)
    (hMode : cpiModeOf u inv = .committed)
    (hLenEq : memReadU64 prop ((resolved[i]'hi).infoPtr + 16) = (resolved[i]'hi).dataLen)
    (hLenMax : (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    {off : UInt64} (hOff : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) (k : Nat) (hk : k < 8) :
    (if (inv.infos.filterMap
        (cpiWriteWindowOf u.mem prop inv · (cpiModeOf u inv))).any
        (·.contains ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k)) then
      prop ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k)
    else u.mem ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k)) =
    prop ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) := by
  rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf u inv)]
  have hAW : inv.infos.any (cpiAccountWritable u.mem prop inv ·
      ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) (cpiModeOf u inv)) = true := by
    rw [List.any_eq_true]
    refine ⟨resolved[i]'hi, hInvInfos ▸ List.getElem_mem hi, ?_⟩
    unfold cpiAccountWritable cpiWriteWindowOf
    rw [hMode, hW]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, hLenEq]
    have shI := geom.shape i hi
    obtain ⟨_, _, _, hDt, _⟩ := shI.ptrs
    have hAcc := shI.accNW
    have hDp : (resolved[i]'hi).dataPtr.toNat = (views[i]'(geom.lenEq ▸ hi)).toNat + 88 := hDt
    have hAdd1 : ((resolved[i]'hi).dataPtr + off).toNat =
        (resolved[i]'hi).dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hAdd2 : ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k).toNat =
        (resolved[i]'hi).dataPtr.toNat + off.toNat + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hAdd1]
    have hSub : (((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) -
        (resolved[i]'hi).dataPtr).toNat = off.toNat + k := by
      rw [u64_sub_toNat_noWrap (by omega), hAdd2]
      omega
    have hWb : cpiWritebackDataLen (resolved[i]'hi).dataLen (resolved[i]'hi).dataLen =
        (resolved[i]'hi).dataLen := by
      unfold cpiWritebackDataLen cpiCappedDataLen
      have hNotGt : ¬ ((resolved[i]'hi).dataLen > (resolved[i]'hi).dataLen) := fun h =>
        Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h)
      simp only [hNotGt, ↓reduceIte, hLenMax]
    rw [hWb]
    have hLt : ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) - (resolved[i]'hi).dataPtr <
        (resolved[i]'hi).dataLen := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hCm : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
    simp [hLt, hCm]
  rw [hAW]
  rfl
private theorem sysInvokeSignedC_ok_of_checks {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {u : SvmState} {prop : UInt64 → UInt8} {inv : CpiInvocation}
    (hInv : inv = decodeCpiInvocation u.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
      u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch
      u.unixTimestamp u.rent u.callerSlotOrigDataLens)
    (hPtrOk : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = false)
    (hBaseNone : u.cpiBaselineMem = none) (hAlloc0 : u.txDataAllocated = 0)
    (hPriv : cpiPrivilegesValid u.mem inv = true) (hInfosV : cpiAccountInfosValid u.mem inv = true)
    (hHandlerEq : u.cpiHandler u.mem inv = (0, prop))
    (hOk1 : cpiDataLensValid u.mem prop inv inv.infos = true)
    (hOk2 : cpiCommittedWritebackOk u.mem prop inv = true)
    (hInc0 : cpiTotalDataIncrease u.mem prop inv inv.infos = 0) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0
      { u with
        mem := fun a =>
          if (inv.infos.filterMap
              (cpiWriteWindowOf u.mem prop inv · (cpiModeOf u inv))).any (·.contains a) then
            prop a
          else u.mem a
        txDataAllocated := 0
        returnData := (match u.cpiReturnDataHandler u.mem inv with
          | none => ([], [])
          | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).1
        returnDataProgramId := (match u.cpiReturnDataHandler u.mem inv with
          | none => ([], [])
          | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).2
        cpiBaselineMem := none
        cpiTrace := u.cpiTrace ++ [inv] } := by
  subst hInv
  rcases u with ⟨mem, logs, stackSp, slot, es, ep, ls, ts, rent, rd, rdp, cpid, txa, hdl, lcp,
    cbm, cbs, crdh, ctrace, secp, csp⟩
  dsimp only at hBaseNone hAlloc0 hPriv hInfosV hHandlerEq hOk1 hOk2 hInc0 ⊢
  subst hBaseNone hAlloc0
  unfold sysInvokeSignedC
  simp only [hPtrOk, Bool.false_eq_true, ↓reduceIte, hPriv, hInfosV, Bool.not_true, Bool.or_self,
    Option.isSome_none, Bool.false_and, hHandlerEq, bne_self_eq_false, hOk2, Bool.and_false,
    hInc0, hOk1, show (0 : UInt64) + 0 = 0 from rfl,
    show decide ((0 : UInt64) < 0) = false from by decide,
    show decide ((0 : UInt64) > MAX_TX_DATA_ALLOC) = false from by decide]
  cases crdh mem (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen cpid 0 csp) with
  | none => rfl
  | some p =>
    cases p.2.isEmpty
    · rfl
    · rfl
/-- One-shot `.committed`-mode linked-CPI discharge via `flatCalleeState`. -/
theorem sysInvokeSignedC_linked_of_flat {progId : Pubkey} {calleeProg : SvmProgram}
    {fallback : VerifyCpiHandler}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {u : SvmState} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {views : List AccountView}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {flatPost : SvmState}
    (hInv : inv = decodeCpiInvocation u.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
      u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch
      u.unixTimestamp u.rent u.callerSlotOrigDataLens)
    (hHdl : u.cpiHandler = calleeLinkedProgramCpiHandler progId calleeProg fallback)
    (hBaseNone : u.cpiBaselineMem = none) (hAlloc0 : u.txDataAllocated = 0)
    (hPtrOk : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = false)
    (hPriv : cpiPrivilegesValid u.mem inv = true)
    (hInfosV : cpiAccountInfosValid u.mem inv = true)
    (hIsProg : isProgInvBool progId u.mem inv = true)
    (hRes : resolveCpiInfos u.mem inv = some resolved)
    (hInvInfos : inv.infos = resolved)
    (hNd : (resolved.map (cpiInfoKey u.mem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hOrigLen : ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 u.mem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hMarshal : marshalCpiCalleeState progId u.mem inv =
      some (flatCalleeState c metas signers ix progId))
    (hSpecs : cpiCalleeAccSpecs u.mem inv = txAccSpecs c metas signers)
    (hCalleeRun : calleeProg ACC_MEM_LO (flatCalleeState c metas signers ix progId) = .ok () flatPost)
    (hDiff : cpiDirectDiffValid
      (flatPost.cpiBaselineMem.getD (flatCalleeState c metas signers ix progId).mem)
      flatPost.mem (pubkeyToBytes progId)
      (cpiBaselineSlotsOf (txAccSpecs c metas signers)) = true)
    (hUnch : ∀ i (hi : i < resolved.length),
      cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i
      flatPost.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (resolved[i]'hi).lamportsPtr ∧
      flatPost.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        u.mem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k))) :
    ∃ uPost,
      sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 uPost ∧
      uPost.stackSp = u.stackSp ∧ uPost.cpiHandler = u.cpiHandler ∧
      uPost.linkedCalleeProgs = u.linkedCalleeProgs ∧
      uPost.txDataAllocated = 0 ∧ uPost.cpiBaselineMem = none ∧
      (∀ i (hi : i < resolved.length),
        cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true →
        cpiModeOf u inv = .committed →
        ∀ off : UInt64, off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat →
          uPost.readU64 ((resolved[i]'hi).dataPtr + off) =
            flatPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c metas signers) i) + off)) := by
  let prop := commitCpiCalleeWritable u.mem inv flatPost
  have hHandlerEq : u.cpiHandler u.mem inv = (0, prop) := by
    rw [hHdl]
    exact calleeLinkedCpiHandler_callee_succeeds progId (calleeEntryOfProgram calleeProg) fallback
      u.mem inv (flatCalleeState c metas signers ix progId) flatPost
      ((isProgInvBool_eq_true_iff progId u.mem inv).mp hIsProg) hPriv hMarshal
      ((calleeEntryOfProgram_ok0_iff calleeProg _ flatPost).mpr hCalleeRun) hDiff
  have hChecks := agave_commit_checks_ok hRes hInvInfos hNd geom hOrigLen
    (fun i hi hW => hSpecs.symm ▸ hUnch i hi hW)
  refine ⟨_, sysInvokeSignedC_ok_of_checks hInv hPtrOk hBaseNone hAlloc0 hPriv hInfosV hHandlerEq
      hChecks.1 hChecks.2.1 hChecks.2.2, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi hW hMode off hOff
  have hRb := commitCpiCalleeWritable_slot_readback hRes hNd geom (cs' := flatPost) hi hW
  have hInfoLen : memReadU64 prop ((resolved[i]'hi).infoPtr + 16) = (resolved[i]'hi).dataLen := by
    rw [hRb.2.1, hSpecs]
    exact (hUnch i hi hW).2.1
  rw [← memReadU64_eq_readU64, memReadU64_eq_of_8bytes
    (committed_writeback_mem_eq hInvInfos geom hi hW hMode hInfoLen (hOrigLen i hi).2 hOff)]
  have hU64 := commitCpiCalleeWritable_slot_data_u64 hRes hNd geom (cs' := flatPost) hi hW hOff
  rw [hSpecs] at hU64
  exact hU64

#print axioms marshalCpiCalleeMem_eq_serializeMem
#print axioms marshalCpiCalleeState_eq_flat
#print axioms sysInvokeSignedC_linked_of_flat
end Percolator.Verify.TypedVaultLpFlatCpiBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpFlatCpiBridge."
