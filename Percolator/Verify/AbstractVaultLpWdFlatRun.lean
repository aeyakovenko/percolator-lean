import Percolator.Verify.TypedVaultLpFlatCpiCheck
import Percolator.Verify.TypedVaultWithdrawExists
import Percolator.Verify.TypedVaultLpWithdrawPre
import Percolator.Verify.TypedVaultLpWithdrawPreProof
import Percolator.Verify.TypedVaultLpDelta
import LeanSVM.Verify.Hygiene

/-!
Fast flat-callee runner for `TypedVaultWithdrawExists.hwCpi` (`cpiVaultTransfer7` + `pvRequireExitGate`)
under `.committed`-mode `calleeLinkedProgramCpiHandler` (pass + over-cap rejection, Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpWdFlatRun
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpFlatCpiBridge Percolator.Verify.TypedVaultLpFlatCpiCheck
local notation:55 m " >>> " k => m >>= fun _ => k

def hwCpiPrep (a : Accs) (payout mk nm : UInt64) : SolanaM (Ptr × Ptr × UInt64 × Ptr) := do
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 a.dex >>> storeU64 accs7 8 a.vaultPfl >>> storeU64 accs7 16 a.vaultAuthPda >>>
    storeU64 accs7 24 a.destTok >>> storeU64 accs7 32 a.mint >>> storeU64 accs7 40 a.dexVault >>>
    storeU64 accs7 48 a.tokProg
  let bump ← loadU8 (AccountView.dataPtr a.vault) PvOff.pdaBump
  SolanaM.require (nm <= MAX_LEGS) PErr.invalidParams
  let dex ← loadU64 accs7 0
  let vaultPfl ← loadU64 accs7 8
  let owner ← loadU64 accs7 16
  let tokAcc ← loadU64 accs7 24
  let mint ← loadU64 accs7 32
  let dexVault ← loadU64 accs7 40
  let tokProg ← loadU64 accs7 48
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data := buf + 1120
  storeU8 data 0 IxOp.withdrawCollateral >>> storeU64 data 1 payout >>>
    writeMeta metas dex 1 0 >>> writeMeta (metas + 16) vaultPfl 1 0 >>> writeMeta (metas + 32) owner 0 1 >>>
    writeMeta (metas + 48) tokAcc 1 0 >>> writeMeta (metas + 64) mint 0 0 >>>
    writeMeta (metas + 80) dexVault 1 0 >>> writeMeta (metas + 96) tokProg 0 0 >>>
    writeAccountInfo infos dex >>> writeAccountInfo (infos + 56) vaultPfl >>>
    writeAccountInfo (infos + 112) owner >>> writeAccountInfo (infos + 168) tokAcc >>>
    writeAccountInfo (infos + 224) mint >>> writeAccountInfo (infos + 280) dexVault >>>
    writeAccountInfo (infos + 336) tokProg
  let _ ← if nm > 0 then appendTrailReadonlyLoop mk (metas + 112) (infos + 392) 0 nm else pure ()
  let nAccs := 7 + nm
  writeInstruction buf (AccountView.keyPtr a.percProg) metas nAccs data 9
  let signersArr ← writePvPdaSeeds (buf + 1136) (AccountView.keyPtr a.vault) bump
  return (buf, infos, nAccs, signersArr)
private theorem solanaM_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s with | ok _ _ => rfl | err _ _ => rfl
private theorem solanaM_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    ((pure a : SolanaM α) >>= f) = f a := rfl
private theorem hwCpi_eq_prep_bind {a : Accs} {payout mk nm : UInt64} (hPos : payout > 0) :
    hwCpi a payout mk nm = (do
      let (buf, infos, nAccs, signersArr) ← hwCpiPrep a payout mk nm
      let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
      SolanaM.require (rc == 0) rc
      hwGate a payout) := by
  unfold hwCpi hwCpiPrep cpiVaultTransfer7
  by_cases hNm : nm > 0
  all_goals simp only [hPos, hNm, ↓reduceIte, show ((1 : UInt8) != 0) = true from rfl,
    solanaM_bind_assoc, solanaM_pure_bind]
/-- Discharge `hwCpi` (pass case) from `hwCpiPrep`, `sysInvokeSignedC`, and `pvRequireExitGate`. -/
theorem hwCpi_of_prep_ok {a : Accs} {payout mk nm buf infos nAccs signersArr : UInt64} {uB2 u uPost : SvmState}
    (hPos : payout > 0) (hPrep : hwCpiPrep a payout mk nm uB2 = .ok (buf, infos, nAccs, signersArr) u)
    (hInv : sysInvokeSignedC buf infos nAccs signersArr 1 u = .ok 0 uPost)
    (hGate : pvRequireExitGate (AccountView.dataPtr a.vaultPfl) payout uPost = .ok () uPost) :
    hwCpi a payout mk nm uB2 = .ok () uPost := by
  rw [hwCpi_eq_prep_bind hPos]
  simp only [Bind.bind, SolanaM.bind, hPrep, hInv, beq_self_eq_true, SolanaM.require, ↓reduceIte,
    SolanaM.pure, hwGate, hGate]
/-- Evaluate `pvRequireExitGate` to `.ok () s` from concrete `(cap, lock, im)` reads. -/
theorem pvRequireExitGate_ok_of_reads {fData payout cap lock im : UInt64} {s : SvmState}
    (hCap : s.readU64 (fData + PflOff.capital) = cap) (hLock : s.readU64 (fData + PflOff.totalLockedMm) = lock)
    (hIm : s.readU64 (fData + PflOff.totalIm) = im) (hAdd : cap ≤ cap + lock)
    (hOk : (payout == 0 || im == 0 || im <= (cap + lock) / 5) = true) :
    pvRequireExitGate fData payout s = .ok () s := by
  unfold pvRequireExitGate loadU64 rawLoadU64 checkedAdd64 SolanaM.require
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hCap, hLock, hIm, hAdd, decide_true, ↓reduceIte, hOk]
/-- `hwCpiPrep` preserves `SvmState.cpiHandler`. -/
theorem hwCpiPrep_cpiHandler {a : Accs} {payout mk nm buf infos nAccs signersArr : UInt64} {s u : SvmState}
    (h : hwCpiPrep a payout mk nm s = .ok (buf, infos, nAccs, signersArr) u) : u.cpiHandler = s.cpiHandler := by
  have hP : PreservesHdl (hwCpiPrep a payout mk nm) := by
    unfold hwCpiPrep
    repeat
      first
      | with_reducible apply preservesHdl_bind | intro _ | with_reducible apply preservesHdl_ite
      | with_reducible exact preservesHdl_pure _ | with_reducible exact preservesHdl_stackAlloc _
      | with_reducible exact preservesHdl_storeU8 _ _ _ | with_reducible exact preservesHdl_storeU64 _ _ _
      | with_reducible exact preservesHdl_loadU8 _ _ | with_reducible exact preservesHdl_loadU64 _ _
      | with_reducible exact preservesHdl_require _ _ | with_reducible exact preservesHdl_writeMeta _ _ _ _
      | with_reducible exact preservesHdl_writeAccountInfo _ _ | with_reducible exact preservesHdl_appendTrail _ _ _ _ _
      | with_reducible exact preservesHdl_writeInstruction _ _ _ _ _ _
      | with_reducible exact preservesHdl_writePvPdaSeeds _ _ _
  exact hP.run s _ u h
def checkMarshalAccs (mem : UInt64 → UInt8) (c : Chain) (resolved : List CpiAccountInfo)
    (metas : List TxAccMeta) : Bool :=
  (resolved.length == metas.length) && ((List.range resolved.length).all fun i => match resolved[i]?, metas[i]? with
    | some info, some m => let data := (c.acctOrEmpty m.key).data
      (info.dataLen.toNat == data.size) && ((List.range data.size).all fun k =>
        mem (info.dataPtr + UInt64.ofNat k) == byteArrayRead data k)
    | _, _ => false)
theorem marshalAccs_of_check {mem : UInt64 → UInt8} {c : Chain} {resolved : List CpiAccountInfo}
    {metas : List TxAccMeta} (h : checkMarshalAccs mem c resolved metas = true) :
    ∃ hL : resolved.length = metas.length, ∀ i (hi : i < resolved.length), let info := resolved[i]'hi
      let data := (c.acctOrEmpty (metas[i]'(hL ▸ hi)).key).data
      info.dataLen.toNat = data.size ∧ ∀ k, k < data.size →
        mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k := by
  unfold checkMarshalAccs at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hI := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h.1 ▸ hi), Bool.and_eq_true, beq_iff_eq] at hI
  exact ⟨hI.1, range_all_mem_eq hI.2⟩
def checkWithdrawFlat (cfg : TypedVaultLpDelta.VaultLpConfig) (c coreDb : Chain) (metas coreMetas : List TxAccMeta)
    (signers coreSigners : List Pubkey) (ix coreIx : ByteArray) (payout nm : UInt64)
    (views : List AccountView) : Bool :=
  let flatPre := flatCalleeState coreDb coreMetas coreSigners coreIx cfg.w.progId
  let coreSpecs := txAccSpecs coreDb coreMetas coreSigners
  match pvWithdrawPreCpi ACC_MEM_LO (TypedVaultLpDelta.vaultLinkedPre cfg c metas signers ix) with
  | .err _ _ => false
  | .ok (a, p, mk, nm') uB2 => (p == payout) && (nm' == nm) && decide (1265 ≤ uB2.stackSp.toNat) &&
    match hwCpiPrep a p mk nm' uB2 with
    | .err _ _ => false
    | .ok (buf, infos, nAccs, signersArr) u =>
      let inv := decodeCpiInvocation u.mem buf infos nAccs signersArr 1
        u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
        u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch
        u.unixTimestamp u.rent u.callerSlotOrigDataLens
      match resolveCpiInfos u.mem inv with
      | none => false
      | some resolved => u.cpiBaselineMem.isNone && (u.txDataAllocated == 0) &&
        !(buf == 0 || (nAccs != 0 && infos == 0) || nAccs > 255) && cpiPrivilegesValid u.mem inv &&
        cpiAccountInfosValid u.mem inv && isProgInvBool cfg.w.progId u.mem inv && decide (inv.infos = resolved) &&
        decide (resolved.map (cpiInfoKey u.mem)).Nodup && checkCpiSlotsGeom resolved views &&
        checkOrigLens u.mem resolved && cpiCalleeMarshalBoundsBool u.mem inv && (cpiCalleeAccSpecs u.mem inv ==
        coreSpecs) && (resolved.length == coreSpecs.length) && checkMarshalAccs u.mem coreDb resolved coreMetas &&
        (inv.dataLen.toNat == coreIx.size) && ((List.range coreIx.size).all fun k =>
        u.mem (inv.dataPtr + UInt64.ofNat k) == byteArrayRead coreIx k) && (inv.txDataAllocated == 0) &&
        checkUnch u flatPre inv resolved coreSpecs && decide (1 < resolved.length) && match resolved[1]? with
          | none => false
          | some r1 => cpiMetaAllowsWrite u.mem inv r1 && (match cpiModeOf u inv with
            | .committed => true | _ => false) && (r1.dataPtr == AccountView.dataPtr a.vaultPfl) &&
            decide (PflOff.capital.toNat + 8 ≤ r1.dataLen.toNat) && decide (PflOff.totalLockedMm.toNat + 8 ≤
            r1.dataLen.toNat) && decide (PflOff.totalIm.toNat + 8 ≤ r1.dataLen.toNat)
/-- Lift caller-side `checkWithdrawFlat` + symbolic `Core.dispatch` to `hwCpiPrep` + `sysInvokeSignedC`. -/
theorem withdraw_flat_exec {cfg : TypedVaultLpDelta.VaultLpConfig} {c coreDb : Chain}
    {metas coreMetas : List TxAccMeta} {signers coreSigners : List Pubkey} {ix coreIx : ByteArray}
    {payout nm cap lock im : UInt64} {views : List AccountView} {flatPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hSlot : coreDb.slot = 0) (hTs : coreDb.unixTimestamp = 0)
    (hEs : coreDb.epochStartTimestamp = 0) (hEp : coreDb.epoch = 0) (hLs : coreDb.leaderScheduleEpoch = 0)
    (hRent : coreDb.rent = ({} : RentSysvar)) (hCheck : checkWithdrawFlat cfg c coreDb metas coreMetas signers
      coreSigners ix coreIx payout nm views = true) (hFlat : Percolator.Core.dispatch ACC_MEM_LO
      (flatCalleeState coreDb coreMetas coreSigners coreIx cfg.w.progId) = .ok () flatPost)
    (hDiff : cpiDirectDiffValid (flatPost.cpiBaselineMem.getD (flatCalleeState coreDb coreMetas coreSigners coreIx
      cfg.w.progId).mem) flatPost.mem (pubkeyToBytes cfg.w.progId)
      (cpiBaselineSlotsOf (txAccSpecs coreDb coreMetas coreSigners)) = true)
    (hHdrEq : ∀ i, i < (txAccSpecs coreDb coreMetas coreSigners).length →
      let slot := accPtr ACC_MEM_LO (txAccSpecs coreDb coreMetas coreSigners) i
      let flatPre := flatCalleeState coreDb coreMetas coreSigners coreIx cfg.w.progId
      flatPost.readU64 (slot + ABI.accLamportsOffset) = flatPre.readU64 (slot + ABI.accLamportsOffset) ∧
      flatPost.readU64 (slot + ABI.accDataLenOffset) = flatPre.readU64 (slot + ABI.accDataLenOffset) ∧
      ∀ k < 32, flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        flatPre.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k))
    (hCap : flatPost.readU64 (AccountView.dataPtr
      (accPtr ACC_MEM_LO (txAccSpecs coreDb coreMetas coreSigners) 1) + PflOff.capital) = cap)
    (hLock : flatPost.readU64 (AccountView.dataPtr
      (accPtr ACC_MEM_LO (txAccSpecs coreDb coreMetas coreSigners) 1) + PflOff.totalLockedMm) = lock)
    (hIm : flatPost.readU64 (AccountView.dataPtr
      (accPtr ACC_MEM_LO (txAccSpecs coreDb coreMetas coreSigners) 1) + PflOff.totalIm) = im) :
    ∃ a mk uB2 buf infos nAccs signersArr u uPost, pvWithdrawPreCpi ACC_MEM_LO
        (TypedVaultLpDelta.vaultLinkedPre cfg c metas signers ix) = .ok (a, payout, mk, nm) uB2 ∧
      1265 ≤ uB2.stackSp.toNat ∧ hwCpiPrep a payout mk nm uB2 = .ok (buf, infos, nAccs, signersArr) u ∧
      sysInvokeSignedC buf infos nAccs signersArr 1 u = .ok 0 uPost ∧
      uPost.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) = cap ∧
      uPost.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm) = lock ∧
      uPost.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) = im := by
  unfold checkWithdrawFlat at hCheck
  dsimp only at hCheck
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO (TypedVaultLpDelta.vaultLinkedPre cfg c metas signers ix) with
  | err _ _ => simp [hPre] at hCheck
  | ok r uB2 =>
    rcases r with ⟨a, p, mk, nm'⟩
    simp only [hPre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCheck
    rcases hCheck with ⟨⟨⟨rfl, rfl⟩, hSp⟩, hRest⟩
    cases hPrep : hwCpiPrep a p mk nm' uB2 with
    | err _ _ => simp [hPrep] at hRest
    | ok q u =>
      rcases q with ⟨buf, infos, nAccs, signersArr⟩
      simp only [hPrep] at hRest
      cases hRes : resolveCpiInfos u.mem (decodeCpiInvocation u.mem buf infos nAccs signersArr 1
          u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
          u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch
          u.unixTimestamp u.rent u.callerSlotOrigDataLens) with
      | none => simp [hRes] at hRest
      | some resolved =>
        simp only [hRes, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
          Option.isNone_iff_eq_none] at hRest
        rcases hRest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBase, hAlloc⟩, hPtr⟩, hPriv⟩, hInfosV⟩, hIsProg⟩, hInvInfos⟩, hNd⟩,
          hGeom⟩, hOrig⟩, hBnd⟩, hSpecs⟩, hLenEq⟩, hAccs⟩, hIxL⟩, hIxB⟩, hInvAlloc⟩, hUnchPre⟩, hLt1⟩, hR1⟩
        simp only [List.getElem?_eq_getElem hLt1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR1
        rcases hR1 with ⟨⟨⟨⟨⟨hW1, hMode1⟩, hDp1⟩, hOffCap⟩, hOffLock⟩, hOffIm⟩
        obtain ⟨_, _, hP⟩ := TypedVaultLpWithdrawPreProof.pvWithdrawPreCpi_bounds_linked hB hPre
        obtain ⟨hLenM, hAccsP⟩ := marshalAccs_of_check hAccs
        obtain ⟨uPost, hInvOk, _, _, _, _, _, hRead⟩ := sysInvokeSignedC_linked_of_flat (views := views) rfl
          ((hwCpiPrep_cpiHandler hPrep).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hBase hAlloc hPtr
          hPriv hInfosV hIsProg hRes hInvInfos hNd (cpiSlotsGeom_of_check hGeom) (origLens_of_check hOrig)
          (marshalCpiCalleeState_eq_flat (progId := cfg.w.progId) hBnd hRes hSpecs hLenM hAccsP hIxL
            (range_all_mem_eq hIxB) hInvAlloc hSlot hTs hEs hEp hLs hRent) hSpecs hFlat hDiff
          (fun i hi hW => by
            obtain ⟨u1, u2, u3⟩ := unch_of_check hUnchPre i hi hW
            obtain ⟨e1, e2, e3⟩ := hHdrEq i (hLenEq ▸ hi)
            exact ⟨e1.trans u1, e2.trans u2, fun k hk => (e3 k hk).trans (u3 k hk)⟩)
        have hM1 : cpiModeOf u (decodeCpiInvocation u.mem buf infos nAccs signersArr 1
            u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
            u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch
            u.unixTimestamp u.rent u.callerSlotOrigDataLens) = .committed := by
          cases hM : cpiModeOf u _ with
          | committed => rfl
          | direct => exact absurd (hM ▸ hMode1) (by decide)
        exact ⟨a, mk, uB2, buf, infos, nAccs, signersArr, u, uPost, rfl, hSp, hPrep, hInvOk,
          hDp1 ▸ (hRead 1 hLt1 hW1 hM1 PflOff.capital hOffCap).trans hCap, hDp1 ▸ (hRead 1 hLt1 hW1 hM1
          PflOff.totalLockedMm hOffLock).trans hLock, hDp1 ▸ (hRead 1 hLt1 hW1 hM1 PflOff.totalIm hOffIm).trans hIm⟩
end Percolator.Verify.AbstractVaultLpWdFlatRun
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWdFlatRun."