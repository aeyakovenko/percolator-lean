import Percolator.Verify.TypedVaultQueueCpiAuth
import LeanSVM.Verify.Hygiene

/-!
Lifts `authenticCpi_coreCollateral_prop` through `sysInvokeSignedC` (in BOTH `.direct`
and `.committed` writeback modes).
-/

namespace Percolator.Verify.TypedVaultQueueCpiSys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiAuth

theorem cpiWritebackDataLen_le_add_max (old newLen : UInt64)
    (hOld : old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (cpiWritebackDataLen old newLen).toNat ≤ old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have hCap : (cpiCappedDataLen old newLen).toNat ≤ old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    unfold cpiCappedDataLen
    split
    · split
      · rename_i hLe
        have h1 := UInt64.le_iff_toNat_le.mp hLe
        rwa [u64_add_toNat_noWrap hOld] at h1
      · rw [u64_add_toNat_noWrap hOld]
        exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  unfold cpiWritebackDataLen
  split
  · exact hCap
  · rename_i hGt
    have h1 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hGt)
    omega

private theorem sub_not_lt_of_not_inSpan {x p w : UInt64} (hp : p.toNat + w.toNat ≤ 2 ^ 64)
    (hNot : ¬ inSpan p w x) : ¬ (x - p < w) := fun hlt => by
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have hxlt := x.toNat_lt
  by_cases hle : p.toNat ≤ x.toNat
  · have hsub := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr hle)
    exact hNot ⟨hle, by omega⟩
  · have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
      omega
    omega

private theorem sub_not_lt_of_not_inSpanNat {x p : UInt64} {w : UInt64} {cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hw : w.toNat ≤ cap) (hNot : ¬ inSpanNat p cap x) :
    ¬ (x - p < w) := fun hlt => by
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have hxlt := x.toNat_lt
  by_cases hle : p.toNat ≤ x.toNat
  · have hsub := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr hle)
    exact hNot ⟨hle, by omega⟩
  · have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
      omega
    omega

theorem sub_lt_of_add {p : Ptr} {k : Nat} {w : UInt64} (hk : k < w.toNat) :
    (p + UInt64.ofNat k) - p < w := by
  have hSub : (p + UInt64.ofNat k) - p = UInt64.ofNat k := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [hSub, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk w.toNat_lt)]
  exact hk

theorem mi_mem_of_cpiMetaInfo {mem : UInt64 → UInt8} {inv : CpiInvocation} {idx : Nat}
    {mi : CpiAccountInfo} (h : cpiMetaInfo mem inv idx = some mi) : mi ∈ inv.infos := by
  unfold cpiMetaInfo at h
  cases hM : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
  | none => simp [hM] at h
  | some m =>
    simp only [hM, Option.bind_some] at h
    unfold resolveCpiInfo at h
    exact List.mem_of_find?_eq_some h

private theorem sysInvokeSignedC_ok0_parts {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s t : SvmState} (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens
    let res := s.cpiHandler s.mem inv
    cpiPrivilegesValid s.mem inv = true ∧
    res.1 = 0 ∧
    cpiDataLensValid s.mem res.2 inv inv.infos = true ∧
    ∀ x : Ptr, t.mem x =
      if cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) then res.2 x else s.mem x := by
  intro inv res
  unfold sysInvokeSignedC at hCall
  split at hCall
  · cases hCall
  · dsimp only at hCall
    split at hCall
    · cases hCall
    · split at hCall
      · cases hCall
      · split at hCall
        · cases hCall
        · split at hCall
          · cases hCall
          · split at hCall
            · cases hCall
            · split at hCall
              · cases hCall
              · rename_i hPriv _ hRc _ hLens _
                cases hCall
                have hPrivT : cpiPrivilegesValid s.mem inv = true := by
                  cases hP : cpiPrivilegesValid s.mem inv
                  · simp [inv, hP] at hPriv
                  · rfl
                have hRc0 : res.1 = 0 := by
                  cases hEq : (res.1 == 0)
                  · exfalso
                    exact hRc (by simp [res, inv, bne, hEq])
                  · exact beq_iff_eq.mp hEq
                have hLensT : cpiDataLensValid s.mem res.2 inv inv.infos = true := by
                  cases hL : cpiDataLensValid s.mem res.2 inv inv.infos
                  · simp [inv, res, hL] at hLens
                  · rfl
                refine ⟨hPrivT, hRc0, hLensT, fun x => ?_⟩
                dsimp only
                rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf s inv)]
                rfl

/-- Universal `sysInvokeSignedC` collateral CPI postcondition derived directly from `AuthenticCpi`
(works in BOTH `.direct` AND `.committed` writeback modes). -/
theorem authenticCpi_sysInvoke_collateral {percProgId : Pubkey}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s t : SvmState} {mi : CpiAccountInfo}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (isWithdraw : Bool)
    (hWf : WellFormedCorePflCpi s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens))
    (hProg : isProgInv percProgId s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens))
    (hDl : (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).dataLen = 9)
    (hOp : s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).dataPtr =
      if isWithdraw then IxOp.withdrawCollateral else IxOp.depositCollateral)
    (hMi : cpiMetaInfo s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) 1 = some mi)
    (hInfoBounds : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens).infos,
      info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
      (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
      info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      info.dataPtr.toNat + (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) ≤ 2 ^ 64) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens
    cpiPrivilegesValid s.mem inv = true ∧
    mi.dataLen = PflOff.size ∧ cpiMetaAllowsWrite s.mem inv mi = true ∧
    (let amt := s.readU64 (inv.dataPtr + 1)
     let cap := s.readU64 (mi.dataPtr + PflOff.capital)
     if isWithdraw then amt.toNat ≤ cap.toNat ∧ t.readU64 (mi.dataPtr + PflOff.capital) = cap - amt
     else cap.toNat + amt.toNat < 2 ^ 64 ∧ t.readU64 (mi.dataPtr + PflOff.capital) = cap + amt) ∧
    (∀ off : Nat, off < PflOff.size.toNat → (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      t.mem (mi.dataPtr + UInt64.ofNat off) = s.mem (mi.dataPtr + UInt64.ofNat off)) ∧
    readPubkey t mi.ownerPtr = percProgId ∧
    t.readU64 (mi.lamportsPtr + 8) = PflOff.size ∧
    (∀ x : Ptr, (∀ info ∈ inv.infos,
      ¬ inSpan info.lamportsPtr 8 x ∧ ¬ inSpan info.ownerPtr 32 x ∧
      ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x ∧
      ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      t.mem x = s.mem x) := by
  intro inv
  obtain ⟨hPriv, hRc0, hLens, hWb⟩ := sysInvokeSignedC_ok0_parts hCall
  let res := s.cpiHandler s.mem inv
  have hCallPair : s.cpiHandler s.mem inv = (0, res.2) := Prod.ext hRc0 rfl
  obtain ⟨hMiLen, hAllowW, hOwnEq, hCapOp, hDataKeep, hOwnProp, hLenProp⟩ :=
    authenticCpi_coreCollateral_prop hAuth hWf isWithdraw hCallPair hProg hDl hOp hMi
  have hMiMem : mi ∈ inv.infos := mi_mem_of_cpiMetaInfo hMi
  have hMiLens := List.all_eq_true.mp hLens mi hMiMem
  simp only [hAllowW, hOwnEq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMiLens
  have hNewInfoLen : memReadU64 res.2 (mi.infoPtr + 16) = PflOff.size :=
    hMiLens.1.1.2.trans hLenProp
  have hMaxLen : cpiWritebackDataLen mi.dataLen (memReadU64 res.2 (mi.infoPtr + 16)) = PflOff.size := by
    rw [hMiLen, hNewInfoLen]
    decide
  have hMiWin (x : Ptr) (hCond : x - mi.ownerPtr < 32 ∨ x - (mi.lamportsPtr + 8) < 8 ∨
      x - mi.dataPtr < PflOff.size) :
      t.mem x = res.2 x := by
    rw [hWb x]
    have hWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = true := by
      unfold cpiAddrWritable
      apply List.any_eq_true.mpr
      refine ⟨mi, hMiMem, ?_⟩
      dsimp only [cpiAccountWritable, cpiWriteWindowOf]
      rw [hAllowW, hOwnEq]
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
  have hDataHit (off : Nat) (hOff : off < PflOff.size.toNat) :
      t.mem (mi.dataPtr + UInt64.ofNat off) = res.2 (mi.dataPtr + UInt64.ofNat off) :=
    hMiWin _ (Or.inr (Or.inr (sub_lt_of_add hOff)))
  have hCapEq : t.readU64 (mi.dataPtr + PflOff.capital) = memReadU64 res.2 (mi.dataPtr + PflOff.capital) :=
    (memReadU64_eq_readU64_of_bytes (mem := res.2) (s := t) (fun k hk => by
      rw [u64_add_assoc, show PflOff.capital + UInt64.ofNat k = UInt64.ofNat (PflOff.capital.toNat + k) from by
        rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
      exact (hDataHit (PflOff.capital.toNat + k) (by
        have : PflOff.capital.toNat = 88 := rfl
        have : PflOff.size.toNat = 976 := rfl
        omega)).symm)).symm
  refine ⟨hPriv, hMiLen, hAllowW, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hCapEq]
    simpa only [memReadU64_eq_readU64] using hCapOp
  · intro off hOff hOut
    exact (hDataHit off hOff).trans (hDataKeep off hOff hOut)
  · rw [← hOwnProp]
    exact (memReadPubkey_eq_readPubkey_of_bytes (mem := res.2) (s := t) (fun k hk =>
      (hMiWin _ (Or.inl (sub_lt_of_add (w := 32) hk))).symm)).symm
  · rw [← hLenProp]
    exact (memReadU64_eq_readU64_of_bytes (mem := res.2) (s := t) (fun k hk =>
      (hMiWin _ (Or.inr (Or.inl (sub_lt_of_add (w := 8) hk)))).symm)).symm
  · intro x hOut
    rw [hWb x]
    have hNotWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = false := by
      apply Bool.eq_false_iff.mpr
      intro hTrue
      obtain ⟨info, hIn, hAcc⟩ := List.any_eq_true.mp hTrue
      obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := hInfoBounds info hIn
      obtain ⟨hO1, hO2, hO3, hO4, hO5⟩ := hOut info hIn
      unfold cpiAccountWritable cpiWriteWindowOf at hAcc
      cases hAw : cpiMetaAllowsWrite s.mem inv info
      · simp [hAw] at hAcc
      · simp only [hAw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAcc
        have hN1 := sub_not_lt_of_not_inSpan hB1 hO1
        have hN2 := sub_not_lt_of_not_inSpan hB2 hO2
        have hN3 := sub_not_lt_of_not_inSpan hB3 hO3
        have hN4 := sub_not_lt_of_not_inSpan hB4 hO4
        have hN5 : ¬ (x - info.dataPtr <
            if (cpiModeOf s inv == .committed) = true ∨ memEq32 s.mem info.ownerPtr inv.progKeyPtr = true then
              cpiWritebackDataLen info.dataLen (memReadU64 res.2 (info.infoPtr + 16)) else 0) := by
          split
          · exact sub_not_lt_of_not_inSpanNat hB6 (cpiWritebackDataLen_le_add_max info.dataLen _ hB5) hO5
          · intro hlt
            have := UInt64.lt_iff_toNat_lt.mp hlt
            have : (0 : UInt64).toNat = 0 := rfl
            omega
        rcases hAcc with ⟨_, h1⟩ | ⟨_, ((h2 | h3) | h4) | h5⟩
        · exact hN1 h1
        · exact hN2 h2
        · exact hN3 h3
        · exact hN4 h4
        · exact hN5 h5
    rw [hNotWr]
    rfl

#print axioms authenticCpi_sysInvoke_collateral

end Percolator.Verify.TypedVaultQueueCpiSys

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiSys."
