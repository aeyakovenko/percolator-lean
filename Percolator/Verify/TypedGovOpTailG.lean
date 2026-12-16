import Percolator.Verify.TypedGovOpTailF

/-!
# `systemAssignWithSeeds` Escrow Tail Preservation

Proves that `Token2022.systemAssignWithSeeds` (used in `AllocVoteRecord`'s `allocTail`)
leaves `EscrowTail slotJ` byte-for-byte unchanged for any live governance-owned escrow at slot `j`.
-/

namespace Percolator.Verify.TypedGovOpTailG

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB Percolator.Verify.TypedGovOpTailC
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovOpTailD
open Percolator.Verify.TypedGovOpTailE Percolator.Verify.TypedGovOpTailF

theorem assignWithSeeds_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {s sPost : SvmState}
    {ownerPtr seeds : Ptr} (hB : AgaveTxBounds c metas sg ix)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 168 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : accKey s (slotOf c metas sg 2) = systemProgId)
    (hRun : Token2022.systemAssignWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
      ownerPtr seeds 4 s = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = s.mem x := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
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
    rw [u64_add_toNat_noWrap (a := buf + 112) (b := 4) (by omega), h112, this]
  have h152 : (buf + 152).toNat = buf.toNat + 152 := hBufAdd 152 (by decide)
  have h160 : (buf + 152 + 8).toNat = buf.toNat + 160 := by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (a := buf + 152) (b := 8) (by omega), h152, this]
  have hIxSpec := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hAiSpec := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo
  have hMtSpec := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta
  have hCpHand : s₅.cpiHandler = s₄.cpiHandler := by
    cases hcopy
    rfl
  have hPrepHand : s₈.cpiHandler = defaultCpiHandler := by
    rw [hIxSpec.2.1, hAiSpec.2.1, hMtSpec.2.1, hCpHand, hs₄, hs₃, hs₂, hs₁]
    exact hHand
  have hAbovePrep : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₈.mem x = s.mem x := fun x hx => by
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
        have h1 : x.toNat + (2 ^ 64 - (buf.toNat + 116)) =
            2 ^ 64 + (x.toNat - (buf.toNat + 116)) := by omega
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
            omega),
        hs₁]
      rfl
    exact (hIxSpec.2.2.2.2.2.2.2.2.2 x hO1).trans
      ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x hO2).trans
        ((hMtSpec.2.2.2.2.2.2.2 x hO3).trans (hS5.trans hS4)))
  obtain ⟨info, hInfos, -, -, -, -, hOP⟩ :=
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
  have hSysInv : isSystemProgInv s₈.mem inv := by
    unfold isSystemProgInv
    rw [hProgPtr]
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have h8k : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8k]
    exact isSystemProg_of_key ((slot_pubkey_eq_of_mem_agree (s1 := s₈) (s2 := s) (by omega)
      fun x h1 h2 => hAbovePrep x (by omega)).trans hSysKey)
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
            have hMod : (x.toNat + (2 ^ 64 - (buf.toNat + 116))) % 2 ^ 64 =
                x.toNat + (2 ^ 64 - (buf.toNat + 116)) := Nat.mod_eq_of_lt (by omega)
            rw [hMod] at hW
            omega
        exact (hIxSpec.2.2.2.2.2.2.2.2.2 x hO1).trans
          ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x hO2).trans
            ((hMtSpec.2.2.2.2.2.2.2 x hO3).trans hS5))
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
  intro x hx
  have hStX := escrowTail_ge_stackHi hInfoJ.1 hx
  refine (hProp x ?_).trans (hAbovePrep x hStX)
  rcases hAssignOk with ⟨-, hEqM⟩ | ⟨-, -, -, -, hFr⟩
  · exact congrFun hEqM x
  · have hHi1 : (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have hO40 : (AccountView.ownerPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 40 := by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
    refine hFr (by
      rw [hOP, hO40]
      omega) x fun hIn => ?_
    rw [hOP] at hIn
    have hInSpan : inSpan (slotOf c metas sg 1 + ABI.accOwnerOffset) 32 x := by
      have : (32 : UInt64).toNat = 32 := rfl
      unfold inSpanNat AccountView.ownerPtr at hIn
      unfold inSpan
      omega
    exact nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB h1lt hj hnd1 hndj
      (hkj.symm ▸ hE.size) (by decide) hx hInSpan

end Percolator.Verify.TypedGovOpTailG

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailG."
