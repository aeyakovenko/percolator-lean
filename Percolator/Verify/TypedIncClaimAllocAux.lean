import Percolator.Verify.TypedIncClaimFrame
import Percolator.Verify.TypedGovOpTailF

/-!
# Backward CPI Framing for `systemAllocateWithSeeds` and `systemAssignWithSeeds`

Proves generic slot-level preservation and zero-data postconditions for
`Token2022.systemAllocateWithSeeds` and `Token2022.systemAssignWithSeeds` (used in Op 5
`AllocRecord`'s `allocTail`) under `defaultCpiHandler`.
-/

namespace Percolator.Verify.TypedIncClaimAllocAux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailF

theorem memIsZero32_to_pubkey {s : SvmState} {p : Ptr}
    (h : memIsZero32 s.mem p = true) : readPubkey s p = Pubkey.zero :=
  (memIsZero32_iff_readPubkey s p).mp h

theorem memAllZero_head_zero {mem : UInt64 → UInt8} {p : UInt64} {n : Nat}
    (hPos : 0 < n) (hZ : memAllZero mem p n = true) : mem p = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold memAllZero at hZ
    simp only [Bool.and_eq_true, beq_iff_eq] at hZ
    exact hZ.1

theorem allocWithSeeds_preserves_others {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s s2 : SvmState} {size seeds : Ptr}
    (hB : AgaveTxBounds c metas sg ix) (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hSzLe : size.toNat ≤ 10240)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : readPubkey s (AccountView.keyPtr (incSlotOf c metas sg 2)) = systemProgId)
    (hRun : Token2022.systemAllocateWithSeeds (incSlotOf c metas sg 2) (incSlotOf c metas sg 1)
      size seeds 4 s = .ok () s2) :
    s2.cpiHandler = defaultCpiHandler ∧
    (s.stackSp.toNat - 144 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    readPubkey s2 (AccountView.keyPtr (incSlotOf c metas sg 2)) = systemProgId ∧
    readPubkey s (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero ∧
    readPubkey s2 (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSlotFull (incSlotOf c metas sg 1) (c.acctOrEmpty (metas[1]'(by omega)).key).data.size x →
      s2.mem x = s.mem x) := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  unfold Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  subst hreq_1
  have hBufHi : buf.toNat + 144 ≤ STACK_MEM_HI.toNat := by omega
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufAdd : ∀ k : UInt64, k.toNat ≤ 144 → (buf + k).toNat = buf.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hBufAdd 40 (by decide)
  have h56 : (buf + 56).toNat = buf.toNat + 56 := hBufAdd 56 (by decide)
  have h112 : (buf + 112).toNat = buf.toNat + 112 := hBufAdd 112 (by decide)
  have h116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [u64_add_assoc]
    exact hBufAdd 116 (by decide)
  have h128 : (buf + 128).toNat = buf.toNat + 128 := hBufAdd 128 (by decide)
  have h136 : (buf + 128 + 8).toNat = buf.toNat + 136 := by
    rw [u64_add_assoc]
    exact hBufAdd 136 (by decide)
  have hIx := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hAi := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo
  have hMt := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta
  have hPrepHand : s₈.cpiHandler = defaultCpiHandler := by
    rw [hIx.2.1, hAi.2.1, hMt.2.1, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact hHand
  have hS2Hand : s2.cpiHandler = defaultCpiHandler :=
    (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s₈ s2 0 hcpi).2.2.2.2.2.2.2.2.trans hPrepHand
  have hS2Sp : s.stackSp.toNat - 144 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hstack.1
    have h2 := hstack.2
    have hSp8 : s₈.stackSp = buf := by
      rw [hIx.1, hAi.1, hMt.1, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    rw [hSp8] at h1 h2
    omega
  have hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₈.mem x = s.mem x := fun x hx => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hS5 : s₅.mem x = s.mem x := by
      rw [hs₅, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            omega),
        hs₄, u64_add_0, mem_writeU32_outside _ _ _ _ (by omega) (fun h => by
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
        ((hMt.2.2.2.2.2.2.2 x (fun h => absurd h.2 (by omega))).trans hS5))
  obtain ⟨info, hInfos, hIp, hLam, -, hDP, hOP⟩ :=
    decode_single_info_fields (by omega) hwriteAccountInfo hIx.2.2.2.2.2.2.2.2.2
  obtain ⟨hZero, hProp⟩ := sysInvokeSignedC_ok_elim hcpi
  rw [hPrepHand] at hZero hProp
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + 128) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch
    s₈.unixTimestamp s₈.rent s₈.callerSlotOrigDataLens
  have hProgPtr : inv.progKeyPtr = AccountView.keyPtr (incSlotOf c metas sg 2) :=
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.1
  have hDataPtr : inv.dataPtr = buf + 112 :=
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.2.1
  have hDataLen : inv.dataLen = 12 :=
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
  have hDataEq : ∀ x, (buf + 112).toNat ≤ x.toNat → x.toNat < (buf + 112).toNat + 12 →
      s₈.mem x = s₅.mem x := fun x h1 h2 =>
    (hIx.2.2.2.2.2.2.2.2.2 x (fun h => by
      unfold inSpanNat at h
      omega)).trans ((hAi.2.2.2.2.2.2.2.2.2.2.2 x (fun h => by
        unfold inSpanNat at h
        omega)).trans (hMt.2.2.2.2.2.2.2 x (fun h => by
          unfold inSpanNat at h
          omega)))
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hOp8 : memReadU32 s₈.mem inv.dataPtr = 8 := by
    rw [hDataPtr, memReadU32_eq_readU32,
      readU32_eq_of_memEqRange (s1 := s₈) (s2 := s₅) (by omega) fun x ⟨hx1, hx2⟩ =>
        hDataEq x hx1 (by omega)]
    have hEq2 : s₅.readU32 (buf + 112) = s₄.readU32 (buf + 112) :=
      readU32_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => by
        rw [hs₅]
        exact mem_writeU64_outside_span _ _ _ _ (by omega) fun hIn => by
          unfold inSpan at hIn
          omega
    rw [hEq2, hs₄, u64_add_0]
    exact readU32_writeU32_same _ _ _
  have hSpace : memReadU64 s₈.mem (inv.dataPtr + 4) = size := by
    rw [hDataPtr, memReadU64_eq_readU64,
      readU64_eq_of_memEqRange (s1 := s₈) (s2 := s₅) (by omega) fun x ⟨hx1, hx2⟩ =>
        hDataEq x (by omega) (by omega), hs₅]
    exact SvmState.readU64_writeU64_same _ _ _
  have hLo1 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
  have hHi1 : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD1 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 1) (by omega)
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hIp16 : (info.infoPtr + 16).toNat = buf.toNat + 72 := by
    rw [hIp, u64_add_toNat_noWrap (by omega), h56, h16]
  have hL8 : (info.lamportsPtr + 8).toNat = (incSlotOf c metas sg 1).toNat + 80 := by
    rw [hLam, u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), h72]
      omega), u64_add_toNat_noWrap (by omega), h72, h8]
  have hMLen : inv.metasLen = 1 := (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.1
  have hMPtr : inv.metasPtr = buf + 40 := (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.1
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
  obtain ⟨-, -, -, hOwn0, -, -, -, hFr⟩ :=
    defaultCpiHandler_systemAllocate_frame_ok s₈.mem (defaultCpiHandler s₈.mem inv).2 inv info []
      hSysInv (by
        rw [hDataLen]
        decide) hOp8 hResolved (by omega) (by omega) (by
          rw [hDP, hSpace, hPD1]
          omega) (Prod.ext hZero rfl)
  have hO40 : (AccountView.ownerPtr (incSlotOf c metas sg 1)).toNat = (incSlotOf c metas sg 1).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have hOwnPre : readPubkey s (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero := by
    rw [hOP] at hOwn0
    have hZ8 := memIsZero32_to_pubkey hOwn0
    exact (readPubkey_eq_of_memEqRange (s1 := s₈) (s2 := s) (by omega)
      fun x ⟨hx1, _⟩ => hAbove x (by omega)).symm.trans hZ8
  have hOut : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (info.lamportsPtr + 8) 8 x → ¬ inSpanNat info.dataPtr size.toNat x →
      s2.mem x = s.mem x := fun x hxSt hNL hND => by
    refine (hProp x (hFr x fun hIn => ?_)).trans (hAbove x hxSt)
    rcases hIn with hSt1 | hL1 | hD1
    · unfold inSpan at hSt1
      omega
    · exact hNL hL1
    · rw [hSpace] at hD1
      exact hND hD1
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hOwnPost : readPubkey s2 (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero := by
    refine (readPubkey_eq_of_memEqRange (s1 := s2) (s2 := s) (by omega) fun x ⟨hx1, hx2⟩ =>
      hOut x (by omega) (fun hIn => by
        unfold inSpan at hIn
        omega) (fun hIn => by
        rw [hDP] at hIn
        unfold inSpanNat at hIn
        omega)).trans hOwnPre
  have hOutside : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSlotFull (incSlotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x →
      s2.mem x = s.mem x := fun x hxSt hNot1 =>
    hOut x hxSt (fun hIn => hNot1 (by
      unfold inSpan at hIn
      unfold inSlotFull inSpanNat
      omega)) (fun hIn => hNot1 (by
      rw [hDP] at hIn
      unfold inSpanNat at hIn
      unfold inSlotFull inSpanNat
      omega))
  refine ⟨hS2Hand, hS2Sp, ?_, hOwnPre, hOwnPost, hOutside⟩
  exact (readPubkey_eq_of_memEqRange (s1 := s2) (s2 := s) (by omega) fun x ⟨hx1, hx2⟩ =>
    hOutside x (by omega) fun hIn1 => by
      have hIn2 : inSlotFull (incSlotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
        ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2
        hIn2 hIn1).trans hSysKey

end Percolator.Verify.TypedIncClaimAllocAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimAllocAux."
