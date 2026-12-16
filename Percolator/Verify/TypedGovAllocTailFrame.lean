import Percolator.Verify.TypedGovAllocFrame

/-!
# Polymorphic `assignWithSeeds` & `allocTail` `SlotBody` Preservation

Proves:
1. `assignWithSeeds_slotBody`: `Token2022.systemAssignWithSeeds` preserves `SlotBody` of every
   non-duplicate slot `j ≠ 1`, and when `accOwner s (slotOf 1) = systemProgId ≠ pid`, certifies
   that slot 1's post-state data bytes are all zero (so `magic = 0`).
2. `allocTail_slotBody_or_zero`: full `GovernanceModule.allocTail` (used by both Gov Op 6 and
   Inc Op 5) preserves `SlotBody` of every non-duplicate slot `j` with `0 < data.size`, and on
   slot 1 guarantees pre-state `data.size = 0` and post-state `byteArrayReadU32 data 0 = 0`.
-/

namespace Percolator.Verify.TypedGovAllocTailFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovOpTailF Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.TypedGovAllocFrame

private theorem memAllZero_byte {mem : UInt64 → UInt8} :
    ∀ {n : Nat} {p : UInt64}, memAllZero mem p n = true →
      ∀ k, k < n → mem (p + UInt64.ofNat k) = 0 := by
  intro n
  induction n with
  | zero =>
    intro p _ k hk
    omega
  | succ m ih =>
    intro p h k hk
    unfold memAllZero at h
    have ⟨h0, hRest⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero =>
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      exact beq_iff_eq.mp h0
    | succ k' =>
      have hAdd : p + UInt64.ofNat (k' + 1) = (p + 1) + UInt64.ofNat k' := by
        rw [show UInt64.ofNat (k' + 1) = 1 + UInt64.ofNat k' from by
          rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm], UInt64.add_assoc]
      rw [hAdd]
      exact ih hRest k' (by omega)

theorem assignWithSeeds_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState} {ownerPtr seeds : Ptr}
    (hB : AgaveTxBounds c metas sg ix) (hPidNeSys : pid ≠ systemProgId)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 168 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : accKey s (slotOf c metas sg 2) = systemProgId)
    (hOwn1 : accOwner s (slotOf c metas sg 1) = systemProgId)
    (hOwnPtrLo : STACK_MEM_HI.toNat ≤ ownerPtr.toNat) (hOwnPtrNW : ownerPtr.toNat + 32 < 2 ^ 64)
    (hOwnVal : readPubkey s ownerPtr = pid)
    (hRun : Token2022.systemAssignWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
      ownerPtr seeds 4 s = .ok () sPost) :
    (1 ≠ j → ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = s.mem x) ∧
    (∀ k, k < 4 → k < (sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset)).toNat →
      sPost.mem (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat k) = 0) := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  unfold Token2022.systemAssignWithSeeds Token2022.writeSignerGroup at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  subst hreq_1
  have hBufHi : buf.toNat + 168 ≤ STACK_MEM_HI.toNat := by omega
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufAdd : ∀ k : UInt64, k.toNat ≤ 168 → (buf + k).toNat = buf.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hBufAdd 40 (by decide)
  have h56 : (buf + 56).toNat = buf.toNat + 56 := hBufAdd 56 (by decide)
  have h112 : (buf + 112).toNat = buf.toNat + 112 := hBufAdd 112 (by decide)
  have h116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    have : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega), h112, this]
  have h152 : (buf + 152).toNat = buf.toNat + 152 := hBufAdd 152 (by decide)
  have h160 : (buf + 152 + 8).toNat = buf.toNat + 160 := by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h152, this]
  have hIxSpec := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hAiSpec := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo
  have hMtSpec := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta
  have hCpHand : s₅.cpiHandler = s₄.cpiHandler := by
    cases hcopy
    rfl
  have hPrepHand : s₈.cpiHandler = defaultCpiHandler := by
    rw [hIxSpec.2.1, hAiSpec.2.1, hMtSpec.2.1, hCpHand, hs₄, hs₃, hs₂, hs₁]
    exact hHand
  have hAbovePrep : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₈.mem x = s.mem x ∧ s₅.mem x = s.mem x :=
    fun x hx => by
      have hO1 : ¬ inSpanNat buf 40 x := fun h => absurd h.2 (by omega)
      have hO2 : ¬ inSpanNat (buf + 56) 51 x := fun h => absurd h.2 (by omega)
      have hO3 : ¬ inSpanNat (buf + 40) 10 x := fun h => absurd h.2 (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hS5 : s₅.mem x = s₄.mem x := hF₅.mem x fun hBad => hBad.elim (by
        have hSp4 : s₄.stackSp = buf := by
          rw [hs₄, hs₃, hs₂, hs₁]
          rfl
        rw [hSp4]
        omega) fun hW => by
          unfold SymExec.WSpan at hW
          rw [h116] at hW
          have hXlt := x.toNat_lt
          have h1 : x.toNat + (2 ^ 64 - (buf.toNat + 116)) = 2 ^ 64 + (x.toNat - (buf.toNat + 116)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hW
          omega
      have hS4 : s₄.mem x = s.mem x := by
        rw [hs₄, u64_add_0, mem_writeU32_outside _ _ _ _ (by omega) (fun h => by
              unfold inSpan at h
              rw [h112] at h
              omega),
          hs₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
              unfold inSpan at h
              rw [h160] at h
              omega),
          hs₂, u64_add_0, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
              unfold inSpan at h
              rw [h152] at h
              omega), hs₁]
        rfl
      have hS5' := hS5.trans hS4
      exact ⟨(hIxSpec.2.2.2.2.2.2.2.2.2 x hO1).trans
        ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x hO2).trans ((hMtSpec.2.2.2.2.2.2.2 x hO3).trans hS5')), hS5'⟩
  obtain ⟨info, hInfos, -, -, hDL, hDP, hOP⟩ :=
    decode_single_info_fields (by omega) hwriteAccountInfo hIxSpec.2.2.2.2.2.2.2.2.2
  obtain ⟨hZero, hProp⟩ := sysInvokeSignedC_ok_elim hcpi
  rw [hPrepHand] at hZero hProp
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + 152) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch
    s₈.unixTimestamp s₈.rent s₈.callerSlotOrigDataLens
  have hProgPtr : inv.progKeyPtr = AccountView.keyPtr (slotOf c metas sg 2) :=
    (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.1
  have hDataPtr : inv.dataPtr = buf + 112 :=
    (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.2.2.2.1
  have hDataLen : inv.dataLen = 36 :=
    (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.2.2.2.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
  have hSysInv : isSystemProgInv s₈.mem inv := by
    unfold isSystemProgInv
    rw [hProgPtr]
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    exact isSystemProg_of_key ((slot_pubkey_eq_of_mem_agree (s1 := s₈) (s2 := s) (by omega)
      fun x h1 h2 => (hAbovePrep x (by omega)).1).trans hSysKey)
  have hOp1 : memReadU32 s₈.mem inv.dataPtr = 1 := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [hDataPtr, memReadU32_eq_readU32]
    have hEq : s₈.readU32 (buf + 112) = s₄.readU32 (buf + 112) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        rcases hx with ⟨hx1, hx2⟩
        have hO1 : ¬ inSpanNat buf 40 x := fun h => absurd h.2 (by omega)
        have hO2 : ¬ inSpanNat (buf + 56) 51 x := fun h => absurd h.2 (by omega)
        have hO3 : ¬ inSpanNat (buf + 40) 10 x := fun h => absurd h.2 (by omega)
        have hSp4 : s₄.stackSp = buf := by
          rw [hs₄, hs₃, hs₂, hs₁]
          rfl
        have hS5 : s₅.mem x = s₄.mem x := hF₅.mem x fun hBad => hBad.elim (by
          rw [hSp4]
          omega) fun hW => by
            unfold SymExec.WSpan at hW
            rw [h116] at hW
            have hXlt := x.toNat_lt
            rw [Nat.mod_eq_of_lt (by omega)] at hW
            omega
        exact (hIxSpec.2.2.2.2.2.2.2.2.2 x hO1).trans
          ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x hO2).trans ((hMtSpec.2.2.2.2.2.2.2 x hO3).trans hS5))
    rw [hEq, hs₄, u64_add_0]
    exact readU32_writeU32_same _ _ _
  have hMLen : inv.metasLen = 1 := (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.2.2.1
  have hMPtr : inv.metasPtr = buf + 40 := (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.2.1
  have hMPtrNe : inv.metasPtr ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat (hMPtr.symm.trans h0)
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMetaKey : memReadU64 s₈.mem inv.metasPtr = info.keyPtr := by
    have hInfoKey : info.keyPtr = memReadU64 s₈.mem (buf + 56) := by
      simp only [decodeCpiInfos, List.cons.injEq, and_true] at hInfos
      rw [← hInfos]
    rw [hMPtr, hInfoKey, memReadU64_eq_readU64, memReadU64_eq_readU64]
    have hEqM : s₈.readU64 (buf + 40) = s₆.readU64 (buf + 40) :=
      slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 =>
        (hIxSpec.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega)).trans (hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x (by
            unfold inSpanNat
            omega))
    have hEqA : s₈.readU64 (buf + 56) = s₇.readU64 (buf + 56) :=
      slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 =>
        hIxSpec.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega)
    rw [hEqM, hEqA, hMtSpec.2.2.2.2.1, hAiSpec.2.2.2.2.1]
  have hResolved : resolveDefaultCpiInfos s₈.mem inv = some [info] :=
    resolveDefaultCpiInfos_metas1 s₈.mem inv info [] hInfos hMLen hMPtrNe
      (hMetaKey.symm ▸ memEq32_self s₈.mem info.keyPtr)
  have hAssignOk := defaultCpiHandler_systemAssign_exact_ok s₈.mem (defaultCpiHandler s₈.mem inv).2
    inv info [] hSysInv (by
      rw [hDataLen]
      decide) hOp1 hResolved (Prod.ext hZero rfl)
  have hO40 : (AccountView.ownerPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have hOwnNe : memEq32 s₈.mem info.ownerPtr (inv.dataPtr + 4) = false := by
    cases hEq : memEq32 s₈.mem info.ownerPtr (inv.dataPtr + 4)
    · rfl
    · exfalso
      have hPk := (memEq32_iff_readPubkey s₈ info.ownerPtr (inv.dataPtr + 4)).mp hEq
      have hLhs : readPubkey s₈ info.ownerPtr = systemProgId := by
        rw [hOP]
        exact (slot_pubkey_eq_of_mem_agree (s1 := s₈) (s2 := s) (by omega)
          fun x h1 h2 => (hAbovePrep x (by omega)).1).trans hOwn1
      have hRhs : readPubkey s₈ (inv.dataPtr + 4) = pid := by
        rw [hDataPtr]
        have hEq8 : readPubkey s₈ (buf + 112 + 4) = readPubkey s₅ (buf + 112 + 4) :=
          slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 =>
            (hIxSpec.2.2.2.2.2.2.2.2.2 x (by
              unfold inSpanNat
              omega)).trans ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x (by
                unfold inSpanNat
                omega)).trans (hMtSpec.2.2.2.2.2.2.2 x (by
                  unfold inSpanNat
                  omega)))
        have hSrc4 : readPubkey s₄ ownerPtr = pid :=
          (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => by
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have h4 : (4 : UInt64).toNat = 4 := rfl
            rw [hs₄, u64_add_0, mem_writeU32_outside _ _ _ _ (by omega) (fun h => by
                  unfold inSpan at h
                  rw [h112] at h
                  omega),
              hs₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
                  unfold inSpan at h
                  rw [h160] at h
                  omega),
              hs₂, u64_add_0, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
                  unfold inSpan at h
                  rw [h152] at h
                  omega), hs₁]
            rfl).trans hOwnVal
        have hDst5 : readPubkey s₅ (buf + 112 + 4) = readPubkey s₄ ownerPtr := by
          have hDj : spansDisjoint (buf + 112 + 4) 32 ownerPtr 32 := by
            have : (32 : UInt64).toNat = 32 := rfl
            unfold spansDisjoint
            left
            omega
          have hEq5 := (pubkeyCopy_ok_iff _ _ _ _ hDj (by omega) (by omega)).mp hcopy
          rw [hEq5]
          exact readPubkey_writePubkey_same _ _ _ (by omega)
        exact hEq8.trans (hDst5.trans hSrc4)
      exact hPidNeSys (hRhs.symm.trans (hPk.symm.trans hLhs))
  rcases hAssignOk with ⟨hEqTrue, -⟩ | ⟨-, -, -, hAllZero, hFr⟩
  · exact absurd (hOwnNe.symm.trans hEqTrue) (by decide)
  · have hOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpanNat info.ownerPtr 32 x → sPost.mem x = s.mem x :=
      fun x hxSt hNotO => (hProp x (hFr (by
        rw [hOP, hO40]
        omega) x hNotO)).trans (hAbovePrep x hxSt).1
    refine ⟨fun h1neJ x hx => hOut x (slotBody_ge_stackHi hInfoJ.1 hx) fun hInO => ?_, ?_⟩
    · rw [hOP] at hInO
      unfold inSpanNat at hInO
      rw [hO40] at hInO
      have hIn1 : inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x :=
        ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt hj h1neJ hnd1 hndj
        (slotBody_sub_inSlotFull hx) hIn1
    · intro k hk4 hk
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hLenNW : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hLenPost : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = info.dataLen := by
        have hPostS : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) =
            s.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) :=
          slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => hOut x (by omega) fun hInO => by
            rw [hOP] at hInO
            unfold inSpanNat at hInO
            rw [hO40] at hInO
            omega
        have hS6 : s₆.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) =
            s.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) :=
          slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 =>
            (hMtSpec.2.2.2.2.2.2.2 x (by
              unfold inSpanNat
              omega)).trans (hAbovePrep x (by omega)).2
        exact hPostS.trans (hS6.symm.trans hDL.symm)
      rw [hLenPost] at hk
      have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
      have hMemEq : sPost.mem (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat k) =
          s₈.mem (info.dataPtr + UInt64.ofNat k) := by
        rw [hDP]
        have hAdd : (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat k).toNat =
            (slotOf c metas sg 1).toNat + 88 + k := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), hPD1]
        exact (hOut _ (by omega) fun hInO => by
          rw [hOP] at hInO
          unfold inSpanNat at hInO
          rw [hO40] at hInO
          omega).trans (hAbovePrep _ (by omega)).1.symm
      rw [hMemEq]
      exact memAllZero_byte hAllZero k hk

end Percolator.Verify.TypedGovAllocTailFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovAllocTailFrame."
