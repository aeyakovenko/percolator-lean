import Percolator.Verify.TypedIncClaimAllocAux

/-!
# Backward CPI Framing for `systemAssignWithSeeds`

Proves that `Token2022.systemAssignWithSeeds` (the final CPI of Op 5 `AllocRecord`)
under `defaultCpiHandler` leaves all bytes outside `slot 1`'s 32-byte `owner` field
unchanged, and ensures `slot 1` either stays owned by `Pubkey.zero` or has zero data
(`dataLen = 0 ∨ mem (dataPtr (slot 1)) = 0`).
-/

namespace Percolator.Verify.TypedIncClaimAllocAssign

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailF
open Percolator.Verify.TypedIncClaimAllocAux

theorem assignWithSeeds_preserves_others_and_zero {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState}
    {ownerPtr seeds : Ptr} (hB : AgaveTxBounds c metas sg ix) (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 168 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : readPubkey s (AccountView.keyPtr (incSlotOf c metas sg 2)) = systemProgId)
    (hOwn1Zero : readPubkey s (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero)
    (hRun : Token2022.systemAssignWithSeeds (incSlotOf c metas sg 2) (incSlotOf c metas sg 1)
      ownerPtr seeds 4 s = .ok () sPost) :
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr (incSlotOf c metas sg 1)) 32 x →
      sPost.mem x = s.mem x) ∧
    (readPubkey sPost (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero ∨
      sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset) = 0 ∨
      sPost.mem (AccountView.dataPtr (incSlotOf c metas sg 1)) = 0) := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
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
    rw [u64_add_assoc]
    exact hBufAdd 116 (by decide)
  have h152 : (buf + 152).toNat = buf.toNat + 152 := hBufAdd 152 (by decide)
  have h160 : (buf + 152 + 8).toNat = buf.toNat + 160 := by
    rw [u64_add_assoc]
    exact hBufAdd 160 (by decide)
  have hIx := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hAi := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo
  have hMt := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta
  have hCpHand : s₅.cpiHandler = s₄.cpiHandler := by
    cases hcopy
    rfl
  have hPrepHand : s₈.cpiHandler = defaultCpiHandler := by
    rw [hIx.2.1, hAi.2.1, hMt.2.1, hCpHand, hs₄, hs₃, hs₂, hs₁]
    exact hHand
  have hSp4 : s₄.stackSp = buf := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  have hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₈.mem x = s.mem x := fun x hx => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hS5 : s₅.mem x = s₄.mem x := hF₅.mem x fun hBad => hBad.elim (by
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
            omega),
        hs₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            omega),
        hs₂, u64_add_0, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            omega),
        hs₁]
      rfl
    exact (hIx.2.2.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans
      ((hAi.2.2.2.2.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans
        ((hMt.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans (hS5.trans hS4)))
  obtain ⟨info, hInfos, -, -, hDL, hDP, hOP⟩ :=
    decode_single_info_fields (by omega) hwriteAccountInfo hIx.2.2.2.2.2.2.2.2.2
  obtain ⟨hZero, hProp⟩ := sysInvokeSignedC_ok_elim hcpi
  rw [hPrepHand] at hZero hProp
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + 152) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch
    s₈.unixTimestamp s₈.rent s₈.callerSlotOrigDataLens
  have hProgPtr : inv.progKeyPtr = AccountView.keyPtr (incSlotOf c metas sg 2) :=
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.1
  have hDataPtr : inv.dataPtr = buf + 112 :=
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.2.1
  have hDataLen : inv.dataLen = 36 :=
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.2.2.1
  have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hK8 : (AccountView.keyPtr (incSlotOf c metas sg 2)).toNat = (incSlotOf c metas sg 2).toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
  have hSysInv : isSystemProgInv s₈.mem inv := by
    unfold isSystemProgInv
    rw [hProgPtr]
    exact isSystemProg_of_key ((readPubkey_eq_of_memEqRange (s1 := s₈) (s2 := s) (by omega)
      fun x ⟨hx1, _⟩ => hAbove x (by omega)).trans hSysKey)
  have hOp1 : memReadU32 s₈.mem inv.dataPtr = 1 := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [hDataPtr, memReadU32_eq_readU32]
    have hEq : s₈.readU32 (buf + 112) = s₄.readU32 (buf + 112) :=
      readU32_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => by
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
        exact (hIx.2.2.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans
          ((hAi.2.2.2.2.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans
            ((hMt.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans hS5))
    rw [hEq, hs₄, u64_add_0]
    exact readU32_writeU32_same _ _ _
  have hMLen : inv.metasLen = 1 := (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.1
  have hMPtr : inv.metasPtr = buf + 40 := (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.1
  have hMPtrNe : inv.metasPtr ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat (hMPtr.symm.trans h0)
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMetaKey : memReadU64 s₈.mem inv.metasPtr = info.keyPtr := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hInfoKey : info.keyPtr = memReadU64 s₈.mem (buf + 56) := by
      simp only [decodeCpiInfos, List.cons.injEq, and_true] at hInfos
      rw [← hInfos]
    rw [hMPtr, hInfoKey, memReadU64_eq_readU64, memReadU64_eq_readU64]
    have hEqM : s₈.readU64 (buf + 40) = s₆.readU64 (buf + 40) :=
      readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
        (hIx.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega)).trans (hAi.2.2.2.2.2.2.2.2.2.2.2 x (by
            unfold inSpanNat
            omega))
    have hEqA : s₈.readU64 (buf + 56) = s₇.readU64 (buf + 56) :=
      readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
        hIx.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega)
    rw [hEqM, hEqA, hMt.2.2.2.2.1, hAi.2.2.2.2.1]
  have hResolved : resolveDefaultCpiInfos s₈.mem inv = some [info] :=
    resolveDefaultCpiInfos_metas1 s₈.mem inv info [] hInfos hMLen hMPtrNe
      (hMetaKey.symm ▸ memEq32_self s₈.mem info.keyPtr)
  have hAssignOk := defaultCpiHandler_systemAssign_exact_ok s₈.mem (defaultCpiHandler s₈.mem inv).2
    inv info [] hSysInv (by
      rw [hDataLen]
      decide) hOp1 hResolved (Prod.ext hZero rfl)
  have hLo1 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
  have hHi1 : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hO40 : (AccountView.ownerPtr (incSlotOf c metas sg 1)).toNat = (incSlotOf c metas sg 1).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have hL80 : (incSlotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg 1).toNat + 80 := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hPD1 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 1) (by omega)
  rcases hAssignOk with ⟨-, hEqM⟩ | ⟨-, -, -, hAllZ, hFr⟩
  · have hAll : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sPost.mem x = s.mem x := fun x hx =>
      (hProp x (congrFun hEqM x)).trans (hAbove x hx)
    refine ⟨fun x hx _ => hAll x hx, Or.inl ?_⟩
    exact (readPubkey_eq_of_memEqRange (s1 := sPost) (s2 := s) (by omega)
      fun x ⟨hx1, _⟩ => hAll x (by omega)).trans hOwn1Zero
  · have hOut : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.ownerPtr (incSlotOf c metas sg 1)) 32 x →
        sPost.mem x = s.mem x := fun x hx hNot =>
      (hProp x (hFr (by
        rw [hOP, hO40]
        omega) x (hOP ▸ hNot))).trans (hAbove x hx)
    refine ⟨hOut, Or.inr ?_⟩
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLenEq1 : sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset) =
        s.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => hOut x (by omega) fun hIn => by
        unfold inSpanNat at hIn
        omega
    have hLenEq2 : s₆.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset) =
        s.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => by
        have hS8 := hAbove x (by omega)
        have hS7 := hIx.2.2.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))
        have hS6 := hAi.2.2.2.2.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))
        exact hS6.symm.trans (hS7.symm.trans hS8)
    by_cases hZ : info.dataLen = 0
    · left
      rw [hLenEq1, ← hLenEq2, ← hDL, hZ]
    · right
      have hPos : 0 < info.dataLen.toNat := Nat.pos_of_ne_zero fun h => hZ (UInt64.toNat_inj.mp h)
      have hHead := memAllZero_head_zero hPos hAllZ
      rw [hDP] at hHead
      have hEqP := hOut (AccountView.dataPtr (incSlotOf c metas sg 1)) (by omega) fun hIn => by
        unfold inSpanNat at hIn
        omega
      exact hEqP.trans ((hAbove (AccountView.dataPtr (incSlotOf c metas sg 1)) (by omega)).symm.trans hHead)

end Percolator.Verify.TypedIncClaimAllocAssign

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimAllocAssign."
