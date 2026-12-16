import Percolator.Verify.TypedGovOpTailE
import Percolator.Verify.TypedGovCpiDisjoint

/-!
# `systemAllocateWithSeeds` Escrow Tail Preservation

Proves that `Token2022.systemAllocateWithSeeds` (used in `AllocVoteRecord`'s `allocTail`)
preserves `cpiHandler = defaultCpiHandler`, `sysProg`'s key, and `EscrowTail slotJ` byte-for-byte
for any live governance-owned escrow at non-duplicate slot `j`.
-/

namespace Percolator.Verify.TypedGovOpTailF

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB Percolator.Verify.TypedGovOpTailC
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovOpTailD
open Percolator.Verify.TypedGovOpTailE

theorem isSystemProg_of_key {s : SvmState} {p : Ptr}
    (hKey : readPubkey s p = systemProgId) : memIsZero32 s.mem p = true := by
  have h0 : s.readU64 p = 0 := congrArg Pubkey.w0 hKey
  have h1 : s.readU64 (p + 8) = 0 := congrArg Pubkey.w1 hKey
  have h2 : s.readU64 (p + 16) = 0 := congrArg Pubkey.w2 hKey
  have h3 : s.readU64 (p + 24) = 0 := congrArg Pubkey.w3 hKey
  unfold memIsZero32
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64,
    h0, h1, h2, h3]
  rfl

theorem decode_single_info_fields {sA sI : SvmState} {buf : Ptr} {acc : AccountView}
    (hBufHi : buf.toNat + 112 ≤ STACK_MEM_HI.toNat)
    (hInfo : CPI.writeAccountInfo (buf + 56) acc sA = .ok () sI)
    {sPrep : SvmState}
    (hAfter : ∀ x, ¬ inSpanNat buf 40 x → sPrep.mem x = sI.mem x) :
    ∃ info : CpiAccountInfo,
      decodeCpiInfos sPrep.mem (buf + 56) 1 = [info] ∧
      info.infoPtr = buf + 56 ∧
      info.lamportsPtr = acc + ABI.accLamportsOffset ∧
      info.dataLen = sA.readU64 (acc + ABI.accDataLenOffset) ∧
      info.dataPtr = AccountView.dataPtr acc ∧
      info.ownerPtr = AccountView.ownerPtr acc := by
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (by
    have : (56 : UInt64).toNat = 56 := rfl
    omega)
  have hSpec := writeAccountInfo_ok_spec (buf + 56) acc sA sI (by omega) hInfo
  have hU64 : ∀ c : UInt64, c.toNat ≤ 32 → sPrep.readU64 (buf + 56 + c) = sI.readU64 (buf + 56 + c) := by
    intro c hc
    have hC : (buf + 56 + c).toNat = buf.toNat + 56 + c.toNat := by
      rw [u64_add_toNat_noWrap (by omega), h56]
    exact slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => hAfter x (by
      unfold inSpanNat
      omega)
  refine ⟨{
    infoPtr := buf + 56
    keyPtr := memReadU64 sPrep.mem (buf + 56)
    lamportsPtr := memReadU64 sPrep.mem (buf + 56 + 8)
    dataLen := memReadU64 sPrep.mem (buf + 56 + 16)
    dataPtr := memReadU64 sPrep.mem (buf + 56 + 24)
    ownerPtr := memReadU64 sPrep.mem (buf + 56 + 32)
    isSigner := sPrep.mem (buf + 56 + 48) != 0
    isWritable := sPrep.mem (buf + 56 + 49) != 0
  }, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [memReadU64_eq_readU64, hU64 8 (by decide), hSpec.2.2.2.2.2.1]
  · dsimp only
    rw [memReadU64_eq_readU64, hU64 16 (by decide), hSpec.2.2.2.2.2.2.1]
  · dsimp only
    rw [memReadU64_eq_readU64, hU64 24 (by decide), hSpec.2.2.2.2.2.2.2.1]
  · dsimp only
    rw [memReadU64_eq_readU64, hU64 32 (by decide), hSpec.2.2.2.2.2.2.2.2.1]

theorem allocWithSeeds_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {s s2 : SvmState}
    {seeds : Ptr} (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : accKey s (slotOf c metas sg 2) = systemProgId)
    (hJLen : s.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88)
    (hRun : Token2022.systemAllocateWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
      VoteRecord.size seeds 4 s = .ok () s2) :
    s2.cpiHandler = defaultCpiHandler ∧
    (s.stackSp.toNat - 144 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    accKey s2 (slotOf c metas sg 2) = systemProgId ∧
    (∀ x, EscrowTail (slotOf c metas sg j) x → s2.mem x = s.mem x) := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  unfold Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  subst hreq_1
  have hBufHi : buf.toNat + 144 ≤ STACK_MEM_HI.toNat := by omega
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufAdd : ∀ c : UInt64, c.toNat ≤ 144 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hBufAdd 40 (by decide)
  have h56 : (buf + 56).toNat = buf.toNat + 56 := hBufAdd 56 (by decide)
  have h112 : (buf + 112).toNat = buf.toNat + 112 := hBufAdd 112 (by decide)
  have h116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    have : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (a := buf + 112) (b := 4) (by omega), h112, this]
  have h128 : (buf + 128).toNat = buf.toNat + 128 := hBufAdd 128 (by decide)
  have h136 : (buf + 128 + 8).toNat = buf.toNat + 136 := by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (a := buf + 128) (b := 8) (by omega), h128, this]
  have hIxSpec := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hAiSpec := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo
  have hMtSpec := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta
  have hPrepHand : s₈.cpiHandler = defaultCpiHandler := by
    rw [hIxSpec.2.1, hAiSpec.2.1, hMtSpec.2.1, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact hHand
  have hS2Hand : s2.cpiHandler = defaultCpiHandler :=
    (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s₈ s2 0 hcpi).2.2.2.2.2.2.2.2.trans hPrepHand
  have hS2Sp : s.stackSp.toNat - 144 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hstack.1
    have h2 := hstack.2
    have hSp8 : s₈.stackSp = buf := by
      rw [hIxSpec.1, hAiSpec.1, hMtSpec.1, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    rw [hSp8] at h1 h2
    omega
  have hAbovePrep : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      s₈.mem x = s.mem x ∧ s₆.mem x = s.mem x := fun x hx => by
    have hO1 : ¬ inSpanNat buf 40 x := fun h => absurd h.2 (by omega)
    have hO2 : ¬ inSpanNat (buf + 56) 51 x := fun h => absurd h.2 (by omega)
    have hO3 : ¬ inSpanNat (buf + 40) 10 x := fun h => absurd h.2 (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hS5 : s₅.mem x = s.mem x := by
      rw [hs₅, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            rw [h116] at h
            omega),
        hs₄, u64_add_0, mem_writeU32_outside _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            rw [h112] at h
            omega),
        hs₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            rw [h136] at h
            omega),
        hs₂, u64_add_0, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
            unfold inSpan at h
            rw [h128] at h
            omega),
        hs₁]
      rfl
    have hS6 : s₆.mem x = s.mem x := (hMtSpec.2.2.2.2.2.2.2 x hO3).trans hS5
    have hS8 : s₈.mem x = s.mem x := (hIxSpec.2.2.2.2.2.2.2.2.2 x hO1).trans
      ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x hO2).trans hS6)
    exact ⟨hS8, hS6⟩
  obtain ⟨info, hInfos, hIp, hLam, hDL, hDP, -⟩ :=
    decode_single_info_fields (by omega) hwriteAccountInfo hIxSpec.2.2.2.2.2.2.2.2.2
  obtain ⟨hZero, hProp⟩ := sysInvokeSignedC_ok_elim hcpi
  rw [hPrepHand] at hZero hProp
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + 128) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch
    s₈.unixTimestamp s₈.rent s₈.callerSlotOrigDataLens
  have hProgPtr : inv.progKeyPtr = AccountView.keyPtr (slotOf c metas sg 2) :=
    (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.1
  have hDataPtr : inv.dataPtr = buf + 112 :=
    (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.2.2.2.1
  have hDataLen : inv.dataLen = 12 :=
    (memReadU64_eq_readU64 ..).trans hIxSpec.2.2.2.2.2.2.2.2.1
  have hSysInv : isSystemProgInv s₈.mem inv := by
    unfold isSystemProgInv
    rw [hProgPtr]
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
    exact isSystemProg_of_key ((slot_pubkey_eq_of_mem_agree (s1 := s₈) (s2 := s) (by omega)
      fun x h1 h2 => (hAbovePrep x (by omega)).1).trans hSysKey)
  have hDataEq : ∀ x, (buf + 112).toNat ≤ x.toNat → x.toNat < (buf + 112).toNat + 12 →
      s₈.mem x = s₅.mem x := fun x h1 h2 =>
    (hIxSpec.2.2.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      omega)).trans ((hAiSpec.2.2.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hMtSpec.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega)))
  have hOp8 : memReadU32 s₈.mem inv.dataPtr = 8 := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [hDataPtr, memReadU32_eq_readU32,
      readU32_eq_of_memEqRange (s1 := s₈) (s2 := s₅) (by omega) fun x hx => by
        rcases hx with ⟨hx1, hx2⟩
        exact hDataEq x hx1 (by omega)]
    have hEq2 : s₅.readU32 (buf + 112) = s₄.readU32 (buf + 112) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        rcases hx with ⟨hx1, hx2⟩
        rw [hs₅]
        exact mem_writeU64_outside_span _ _ _ _ (by omega) fun hIn => by
          unfold inSpan at hIn
          rw [h116] at hIn
          have : (8 : UInt64).toNat = 8 := rfl
          omega
    rw [hEq2, hs₄, u64_add_0]
    exact readU32_writeU32_same _ _ _
  have hSpace : memReadU64 s₈.mem (inv.dataPtr + 4) = VoteRecord.size := by
    rw [hDataPtr, memReadU64_eq_readU64,
      slot_u64_eq_of_mem_agree (s1 := s₈) (s2 := s₅) (by omega) fun x h1 h2 => hDataEq x (by omega) (by omega), hs₅]
    exact SvmState.readU64_writeU64_same _ _ _
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h80 : VoteRecord.size.toNat = 80 := rfl
  have hInfoNW : (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 := by
    rw [hIp, u64_add_toNat_noWrap (by omega)]
    omega
  have hLamNW : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 := by
    rw [hLam, u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega), u64_add_toNat_noWrap (by omega)]
    omega
  have hDataNW : info.dataPtr.toNat + (memReadU64 s₈.mem (inv.dataPtr + 4)).toNat ≤ 2 ^ 64 := by
    rw [hDP, hSpace, hPD1]
    omega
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
  obtain ⟨-, -, hAccDL0, -, -, -, -, hFr⟩ :=
    defaultCpiHandler_systemAllocate_frame_ok s₈.mem (defaultCpiHandler s₈.mem inv).2 inv info []
      hSysInv (by
        rw [hDataLen]
        decide) hOp8 hResolved hInfoNW hLamNW hDataNW (Prod.ext hZero rfl)
  have h1neJ : 1 ≠ j := by
    intro hEq
    subst hEq
    have h80o : ABI.accDataLenOffset.toNat = 80 := rfl
    have hLenNW : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80o]
    have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
    have hEqLen : s₆.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) =
        s.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) :=
      slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => (hAbovePrep x (by omega)).2
    have hBad : (88 : UInt64) = 0 := hJLen.symm.trans (hEqLen.symm.trans (hDL.symm.trans hAccDL0))
    cases hBad
  have hOutside : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x →
      s2.mem x = s.mem x := fun x hxSt hNot1 => by
    refine (hProp x (hFr x fun hIn => ?_)).trans (hAbovePrep x hxSt).1
    rcases hIn with hSt1 | hL1 | hD1
    · unfold inSpan at hSt1
      rw [hIp, u64_add_toNat_noWrap (by omega)] at hSt1
      omega
    · apply hNot1
      unfold inSpan at hL1
      rw [hLam, u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega), u64_add_toNat_noWrap (by omega)] at hL1
      unfold inSlotFull inSpanNat
      omega
    · apply hNot1
      rw [hDP, hSpace] at hD1
      unfold inSpanNat at hD1
      rw [hPD1] at hD1
      unfold inSlotFull inSpanNat
      omega
  refine ⟨hS2Hand, hS2Sp, ?_, fun x hx => ?_⟩
  · have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have h8k : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8k]
    exact (slot_pubkey_eq_of_mem_agree (s1 := s2) (s2 := s) (by omega) fun x h1 h2 =>
      hOutside x (by omega) fun hIn1 => by
        have hIn2 : inSlotFull (slotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact inSlotFull_disjoint_of_ne c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
          hIn2 hIn1).trans hSysKey
  · exact hOutside x (escrowTail_ge_stackHi hInfoJ.1 hx)
      (nonDup_slot_disj_escrowTail (pid := cfg.govProg) hB h1lt hj h1neJ hnd1 hndj (hkj.symm ▸ hE.size) hx)

end Percolator.Verify.TypedGovOpTailF

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailF."
