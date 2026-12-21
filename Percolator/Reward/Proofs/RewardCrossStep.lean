import Percolator.Reward.Proofs.RewardCrossGuards

/-!
# Percolator.Reward.Proofs.RewardCrossStep

Steps `RewardModule.cpiClaimReward` under `CoreClaimRewardCpi` in `.committed` linked mode,
using `cpiClaimReward_build_prefix` (`RewardCrossPrep`) and `cpiClaimReward_guards`
(`RewardCrossGuards`), and proving exact post-CPI memory (`∀ a, sPost.mem a = prop a`).
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit

private theorem ptr_ne_zero_step {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h

private theorem cpiWriteWindowOf_contains_data {origMem propMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {a : UInt64}
    (hWr : cpiMetaAllowsWrite origMem inv info = true)
    (hLenEq : memReadU64 propMem (info.infoPtr + 16) = info.dataLen)
    (hCap : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hIn : inSpan info.dataPtr info.dataLen a)
    (hNoWrap : info.dataPtr.toNat + info.dataLen.toNat < 2 ^ 64) :
    ∃ w, cpiWriteWindowOf origMem propMem inv info .committed = some w ∧ w.contains a = true := by
  unfold cpiWriteWindowOf
  simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenEq]
  refine ⟨_, rfl, ?_⟩
  unfold CpiWriteWindow.contains cpiWritebackDataLen cpiCappedDataLen
  have hSub : (a - info.dataPtr).toNat = a.toNat - info.dataPtr.toNat :=
    u64_sub_toNat_noWrap hIn.1
  have hLt : a - info.dataPtr < info.dataLen :=
    UInt64.lt_iff_toNat_lt.mpr (by
      rw [hSub]
      have h1 := hIn.1
      have h2 := hIn.2
      omega)
  have hNotGt : ¬ (info.dataLen > info.dataLen) := UInt64.lt_irrefl _
  have hComm : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp only [hComm, Bool.true_or, Bool.or_true, ↓reduceIte, hNotGt, hCap, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (Or.inr hLt)

private theorem decodeCpiInfos_mem_dataLen (mem : UInt64 → UInt8) :
    ∀ (p : Ptr) (n : Nat) (info : CpiAccountInfo),
      info ∈ decodeCpiInfos mem p n → memReadU64 mem (info.infoPtr + 16) = info.dataLen
  | _, 0, _, h => by cases h
  | p, n + 1, info, h => by
    unfold decodeCpiInfos at h
    rcases List.mem_cons.mp h with rfl | hTl
    · rfl
    · exact decodeCpiInfos_mem_dataLen mem (p + 56) n info hTl

private theorem cpiCommittedWriteback_eq_prop_of_four {sBuf : SvmState} {prop : UInt64 → UInt8}
    {inv : CpiInvocation} {i0 i1 i4 i5 : CpiAccountInfo}
    (hMode : cpiModeOf sBuf inv = .committed)
    (hAct0 : i0 ∈ cpiActiveInfos sBuf.mem inv) (hAct1 : i1 ∈ cpiActiveInfos sBuf.mem inv)
    (hAct4 : i4 ∈ cpiActiveInfos sBuf.mem inv) (hAct5 : i5 ∈ cpiActiveInfos sBuf.mem inv)
    (hWr0 : cpiMetaAllowsWrite sBuf.mem inv i0 = true)
    (hWr1 : cpiMetaAllowsWrite sBuf.mem inv i1 = true)
    (hWr4 : cpiMetaAllowsWrite sBuf.mem inv i4 = true)
    (hWr5 : cpiMetaAllowsWrite sBuf.mem inv i5 = true)
    (hLen0 : memReadU64 prop (i0.infoPtr + 16) = i0.dataLen)
    (hLen1 : memReadU64 prop (i1.infoPtr + 16) = i1.dataLen)
    (hLen4 : memReadU64 prop (i4.infoPtr + 16) = i4.dataLen)
    (hLen5 : memReadU64 prop (i5.infoPtr + 16) = i5.dataLen)
    (hDL0 : i0.dataLen = DexOff.size) (hDL1 : i1.dataLen = MktOff.size)
    (hDL4 : i4.dataLen = 165) (hDL5 : i5.dataLen = 165)
    (hSp0 : i0.dataPtr.toNat + DexOff.size.toNat < 2 ^ 64)
    (hSp1 : i1.dataPtr.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSp4 : i4.dataPtr.toNat + 165 < 2 ^ 64)
    (hSp5 : i5.dataPtr.toNat + 165 < 2 ^ 64)
    (hOutProp : ∀ x,
      ¬ inSpan i0.dataPtr DexOff.size x → ¬ inSpan i1.dataPtr MktOff.size x →
      ¬ inSpan i4.dataPtr 165 x → ¬ inSpan i5.dataPtr 165 x →
      prop x = sBuf.mem x) :
    ∀ a, (if ((cpiActiveInfos sBuf.mem inv).filterMap
        (cpiWriteWindowOf sBuf.mem prop inv · (cpiModeOf sBuf inv))).any (·.contains a)
      then prop a else sBuf.mem a) = prop a := by
  intro a
  by_cases hIn :
      inSpan i0.dataPtr DexOff.size a ∨ inSpan i1.dataPtr MktOff.size a ∨
      inSpan i4.dataPtr 165 a ∨ inSpan i5.dataPtr 165 a
  · have hAny : ((cpiActiveInfos sBuf.mem inv).filterMap
        (cpiWriteWindowOf sBuf.mem prop inv · (cpiModeOf sBuf inv))).any (·.contains a) = true := by
      rw [hMode, List.any_eq_true]
      rcases hIn with h0 | h1 | h4 | h5
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr0 hLen0
          (by
            rw [hDL0]
            decide) (hDL0.symm ▸ h0) (by
            rw [hDL0]
            exact hSp0)
        exact ⟨w, List.mem_filterMap.mpr ⟨i0, hAct0, hw⟩, hc⟩
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr1 hLen1
          (by
            rw [hDL1]
            decide) (hDL1.symm ▸ h1) (by
            rw [hDL1]
            exact hSp1)
        exact ⟨w, List.mem_filterMap.mpr ⟨i1, hAct1, hw⟩, hc⟩
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr4 hLen4
          (by
            rw [hDL4]
            decide) (hDL4.symm ▸ h4) (by
            rw [hDL4]
            exact hSp4)
        exact ⟨w, List.mem_filterMap.mpr ⟨i4, hAct4, hw⟩, hc⟩
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr5 hLen5
          (by
            rw [hDL5]
            decide) (hDL5.symm ▸ h5) (by
            rw [hDL5]
            exact hSp5)
        exact ⟨w, List.mem_filterMap.mpr ⟨i5, hAct5, hw⟩, hc⟩
    rw [ite_eq_left hAny]
  · have hEq := hOutProp a
      (fun h => hIn (Or.inl h)) (fun h => hIn (Or.inr (Or.inl h)))
      (fun h => hIn (Or.inr (Or.inr (Or.inl h)))) (fun h => hIn (Or.inr (Or.inr (Or.inr h))))
    split
    · rfl
    · exact hEq.symm

/-- Execute `RewardModule.cpiClaimReward` under `CoreClaimRewardCpi` in `.committed` linked mode,
    returning exact post-CPI memory `∀ a, sPost.mem a = prop a` and exact Core book/SPL deltas. -/
theorem cpiClaimReward_fwd {c : Chain} {rewPid corePid cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct}
    {cpi : VerifyCpiHandler} {accs7Ptr : Ptr} {s : SvmState}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hPre : FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0)
    (hCoreCpi : CoreClaimRewardCpi c cpi rewPid corePid dex mkt rewAuth qMint dexVault qVault
      (Market.readBytes mkt0.data).rewardAccrued)
    (hA0 : s.readU64 accs7Ptr = S.slots.slotPtr 2)
    (hA1 : s.readU64 (accs7Ptr + 8) = S.slots.slotPtr 3)
    (hA2 : s.readU64 (accs7Ptr + 16) = S.slots.slotPtr 4)
    (hA3 : s.readU64 (accs7Ptr + 24) = S.slots.slotPtr 5)
    (hA4 : s.readU64 (accs7Ptr + 32) = S.slots.slotPtr 6)
    (hA5 : s.readU64 (accs7Ptr + 40) = S.slots.slotPtr 7)
    (hA6 : s.readU64 (accs7Ptr + 48) = S.slots.slotPtr 8)
    (hRoom : StackRoom s 633)
    (hAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = S.slots.sPre.mem x)
    (hCpiH : s.cpiHandler = cpi)
    (hLinked : s.linkedCalleeProgs = [pubkeyToBytes corePid])
    (hBaseNone : s.cpiBaselineMem = none)
    (hTxAlloc : s.txDataAllocated = 0)
    (hCaller : s.callerProgramId = pubkeyToBytes rewPid)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrigLens : s.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hSlot : s.slot = c.slot) :
    let avail := (Market.readBytes mkt0.data).rewardAccrued
    ∃ sPost prop,
      cpiClaimReward (S.slots.slotPtr 9) accs7Ptr avail (keyPtr (S.slots.slotPtr 0))
        (rewPdaBump cfg0.data) s = .ok () sPost ∧
      (∀ a, sPost.mem a = prop a) ∧
      (∀ x,
        ¬ inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 6)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
        STACK_MEM_HI.toNat ≤ x.toNat →
        prop x = S.slots.sPre.mem x) ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) - avail ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 6)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 6) + 64) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 6) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 6) + 64) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 7) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) + avail ∧
      sPost.stackSp = s.stackSp - 632 ∧ sPost.slot = c.slot := by
  intro avail
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSlotLo (j : Nat) (hj : j < 10) : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    exact hI.1
  have hSlotHi (j : Nat) (hj : j < 10) : (S.slots.slotPtr j).toNat + 88 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    omega
  have hSlotDP (j : Nat) (hj : j < 10) : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
    have hHi := hSlotHi j hj
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hSlotDataSpan (j : Nat) (hj : j < 10) :
      (dataPtr (S.slots.slotPtr j)).toNat + (S.slots.acct ⟨j, hj⟩).data.size < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    have hDP := hSlotDP j hj
    omega
  let buf := s.stackSp - 632
  have h632 : (632 : UInt64).toNat = 632 := rfl
  have hBufN : buf.toNat = s.stackSp.toNat - 632 := u64_sub_toNat_noWrap (by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    omega)
  have hBufPos : 0 < buf.toNat := by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    omega
  have hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat := by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    have h2 : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRoom.2
    omega
  have hBufLim : buf.toNat + 632 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hOff1 (a : UInt64) (aN : Nat) (hA : a.toNat = aN) (h : aN ≤ 632) :
      (buf + a).toNat = buf.toNat + aN := by
    have h1 := u64_add_toNat_noWrap (a := buf) (b := a) (by omega)
    omega
  have hOff2 (a b : UInt64) (aN bN : Nat) (hA : a.toNat = aN) (hB : b.toNat = bN) (h : aN + bN ≤ 632) :
      (buf + a + b).toNat = buf.toNat + aN + bN := by
    have h1 := hOff1 a aN hA (by omega)
    have h2 := u64_add_toNat_noWrap (a := buf + a) (b := b) (by omega)
    omega
  obtain ⟨sBuf, hRun, hPl, hSpBuf, hOutBuf, hI0, hI1, hI2, hI3, hI4, hD0, hD1,
    hM0, hM1, hM2, hM3, hM4, hM5, hM6, hDecInfos, hTag, hBump,
    hSe0, hSe1, hSe2, hSe3, hSe4, hSe5, hSg0, hSg1⟩ :=
    cpiClaimReward_build_prefix (cfg := S.slots.slotPtr 0) (claimAmt := avail) (bump := rewPdaBump cfg0.data)
      hA0 hA1 hA2 hA3 hA4 hA5 hA6
      ⟨hSlotLo 2 (by decide), hSlotLo 3 (by decide), hSlotLo 4 (by decide), hSlotLo 5 (by decide),
       hSlotLo 6 (by decide), hSlotLo 7 (by decide), hSlotLo 8 (by decide)⟩
      ⟨hSlotHi 2 (by decide), hSlotHi 3 (by decide), hSlotHi 4 (by decide), hSlotHi 5 (by decide),
       hSlotHi 6 (by decide), hSlotHi 7 (by decide), hSlotHi 8 (by decide)⟩
      hRoom
  change ∀ x, ¬ inSpanNat buf 632 x → sBuf.mem x = s.mem x at hOutBuf
  change sBuf.readU64 buf = keyPtr (S.slots.slotPtr 9) at hI0
  change sBuf.readU64 (buf + 8) = buf + 40 at hI1
  change sBuf.readU64 (buf + 16) = 7 at hI2
  change sBuf.readU64 (buf + 24) = buf + 544 at hI3
  change sBuf.readU64 (buf + 32) = 9 at hI4
  change sBuf.mem (buf + 544) = IxOp.claimReward at hD0
  change sBuf.readU64 (buf + 544 + 1) = avail at hD1
  change sBuf.readU64 (buf + 40) = _ ∧ sBuf.mem (buf + 40 + 8) = 1 ∧ sBuf.mem (buf + 40 + 9) = 0 at hM0
  change sBuf.readU64 (buf + 40 + 16) = _ ∧ sBuf.mem (buf + 40 + 24) = 1 ∧ sBuf.mem (buf + 40 + 25) = 0 at hM1
  change sBuf.readU64 (buf + 40 + 32) = _ ∧ sBuf.mem (buf + 40 + 40) = 0 ∧ sBuf.mem (buf + 40 + 41) = 1 at hM2
  change sBuf.readU64 (buf + 40 + 48) = _ ∧ sBuf.mem (buf + 40 + 56) = 0 ∧ sBuf.mem (buf + 40 + 57) = 0 at hM3
  change sBuf.readU64 (buf + 40 + 64) = _ ∧ sBuf.mem (buf + 40 + 72) = 1 ∧ sBuf.mem (buf + 40 + 73) = 0 at hM4
  change sBuf.readU64 (buf + 40 + 80) = _ ∧ sBuf.mem (buf + 40 + 88) = 1 ∧ sBuf.mem (buf + 40 + 89) = 0 at hM5
  change sBuf.readU64 (buf + 40 + 96) = _ ∧ sBuf.mem (buf + 40 + 104) = 0 ∧ sBuf.mem (buf + 40 + 105) = 0 at hM6
  change sBuf.readU32 (buf + 560) = TAG_REW_AUTH at hTag
  change sBuf.mem (buf + 560 + 4) = rewPdaBump cfg0.data at hBump
  change sBuf.readU64 (buf + 560 + 8 + 0) = buf + 560 at hSe0
  change sBuf.readU64 (buf + 560 + 8 + 8) = 4 at hSe1
  change sBuf.readU64 (buf + 560 + 8 + 16) = keyPtr (S.slots.slotPtr 0) at hSe2
  change sBuf.readU64 (buf + 560 + 8 + 24) = 32 at hSe3
  change sBuf.readU64 (buf + 560 + 8 + 32) = buf + 560 + 4 at hSe4
  change sBuf.readU64 (buf + 560 + 8 + 40) = 1 at hSe5
  change sBuf.readU64 (buf + 560 + 56 + 0) = buf + 560 + 8 at hSg0
  change sBuf.readU64 (buf + 560 + 56 + 8) = 3 at hSg1
  have hAboveBuf (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sBuf.mem x = S.slots.sPre.mem x :=
    (hOutBuf x (fun hIn => by
      unfold inSpanNat at hIn
      omega)).trans (hAbove x hx)
  obtain ⟨_, _, hPlEq⟩ := hPl
  have hBufCpi : sBuf.cpiHandler = cpi := hPlEq ▸ hCpiH
  have hBufLinked : sBuf.linkedCalleeProgs = [pubkeyToBytes corePid] := hPlEq ▸ hLinked
  have hBufBase : sBuf.cpiBaselineMem = none := hPlEq ▸ hBaseNone
  have hBufAlloc : sBuf.txDataAllocated = 0 := hPlEq ▸ hTxAlloc
  have hBufCaller : sBuf.callerProgramId = pubkeyToBytes rewPid := hPlEq ▸ hCaller
  have hBufPriv : sBuf.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hPlEq ▸ hPriv
  have hBufOrigLens : sBuf.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := hPlEq ▸ hOrigLens
  have hBufSlot : sBuf.slot = c.slot := hPlEq ▸ hSlot
  let inv := decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
    sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges
    sBuf.slot sBuf.epochStartTimestamp sBuf.epoch sBuf.leaderScheduleEpoch
    sBuf.unixTimestamp sBuf.rent sBuf.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = keyPtr (S.slots.slotPtr 9) := hI0
  have hInvMp : inv.metasPtr = buf + 40 := hI1
  have hInvMl : inv.metasLen = 7 := hI2
  have hInvDp : inv.dataPtr = buf + 544 := hI3
  have hInvDl : inv.dataLen = 9 := hI4
  have hKeyBuf (j : Nat) (hj : j < 10) :
      memReadPubkey sBuf.mem (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
    have hK := (S.facts j hj).key
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hKLo : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hAboveBuf x (by omega)).trans hK
  have hOwnBuf (j : Nat) (hj : j < 10) :
      memReadPubkey sBuf.mem (ownerPtr (S.slots.slotPtr j)) = (S.slots.acct ⟨j, hj⟩).owner := by
    have hO := (S.facts j hj).owner
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hOLo : (ownerPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hAboveBuf x (by omega)).trans hO
  have hDLPre (j : Nat) (hj : j < 10) :
      s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct ⟨j, hj⟩).data.size := by
    have hDL := (S.facts j hj).dataLen
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hDLo : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat =
        (S.slots.slotPtr j).toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hAbove x (by omega)).trans hDL
  have hPreSave := hPre
  rcases hPre with ⟨hNePid, _, _, hLkDex, hLkMkt, hLkDv, hLkQv,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hDexOwn, hDexSz, _, hMktOwn, hMktSz, _,
    _, _, _, _, _, hMintOwn, hMintSz, hDvOwn, hDvSz, _, hQvOwn, hQvSz, _,
    _, _, _, _, _⟩
  have hA2 : S.slots.acct ⟨2, by simp [startEpochMetas]⟩ = dex0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkDex
  have hA3' : S.slots.acct ⟨3, by simp [startEpochMetas]⟩ = mkt0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkMkt
  have hA6' : S.slots.acct ⟨6, by simp [startEpochMetas]⟩ = dv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkDv
  have hA7' : S.slots.acct ⟨7, by simp [startEpochMetas]⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hDL2 : s.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) = DexOff.size := by
    rw [hDLPre 2 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨2, by simp [startEpochMetas]⟩).data.size = DexOff.size
    rw [hA2, hDexSz]
    rfl
  have hDL3 : s.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) = MktOff.size := by
    rw [hDLPre 3 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨3, by simp [startEpochMetas]⟩).data.size = MktOff.size
    rw [hA3', hMktSz]
    rfl
  have hDL5 : s.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = 82 := by
    rw [hDLPre 5 (by decide)]
    change UInt64.ofNat (c.acctOrEmpty qMint).data.size = 82
    rw [hMintSz]
    rfl
  have hDL6 : s.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) = 165 := by
    rw [hDLPre 6 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨6, by simp [startEpochMetas]⟩).data.size = 165
    rw [hA6', hDvSz]
    rfl
  have hDL7 : s.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) = 165 := by
    rw [hDLPre 7 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨7, by simp [startEpochMetas]⟩).data.size = 165
    rw [hA7', hQvSz]
    rfl
  let mkInfo (p : Ptr) (j : Nat) : CpiAccountInfo :=
    { infoPtr := p, keyPtr := keyPtr (S.slots.slotPtr j),
      lamportsPtr := S.slots.slotPtr j + ABI.accLamportsOffset,
      dataLen := s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset),
      dataPtr := dataPtr (S.slots.slotPtr j), ownerPtr := ownerPtr (S.slots.slotPtr j),
      isSigner := s.mem (S.slots.slotPtr j + ABI.accIsSignerOffset) != 0,
      isWritable := s.mem (S.slots.slotPtr j + ABI.accIsWritableOffset) != 0 }
  let i0 := mkInfo (buf + 152) 2
  let i1 := mkInfo (buf + 152 + 56) 3
  let i2 := mkInfo (buf + 152 + 112) 4
  let i3 := mkInfo (buf + 152 + 168) 5
  let i4 := mkInfo (buf + 152 + 224) 6
  let i5 := mkInfo (buf + 152 + 280) 7
  let i6 := mkInfo (buf + 152 + 336) 8
  have hInvInfos : inv.infos = [i0, i1, i2, i3, i4, i5, i6] := by
    show decodeCpiInfos sBuf.mem (buf + 152) (7 : UInt64).toNat = _
    exact hDecInfos
  obtain ⟨hPrivValid, hInfosValid, hMetasRes, ⟨hAct0, hWr0⟩, ⟨hAct1, hWr1⟩, ⟨hAct4, hWr4⟩, ⟨hAct5, hWr5⟩⟩ :=
    cpiClaimReward_guards S hPreSave hBufPos hBufHi hAboveBuf hBufCaller hBufPriv hBufOrigLens
      hInvMp hInvMl rfl rfl rfl rfl rfl hInvInfos
      hM0 hM1 hM2 hM3 hM4 hM5 hM6
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      hTag hBump hSe0 hSe1 hSe2 hSe3 hSe4 hSe5 hSg0 hSg1
  have hByteAgree (j : Nat) (hj : j < 10) (n : Nat) (hSz : (S.slots.acct ⟨j, hj⟩).data.size = n)
      (k : Nat) (hk : k < n) :
      sBuf.mem (dataPtr (S.slots.slotPtr j) + UInt64.ofNat k) =
        byteArrayRead (S.slots.acct ⟨j, hj⟩).data k := by
    have hLo := hSlotLo j hj
    have hDP := hSlotDP j hj
    have hSp := hSlotDataSpan j hj
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hAdd := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := UInt64.ofNat k) (by omega)
    rw [hAboveBuf _ (by omega)]
    have hR := (S.facts j hj).readU8 (UInt64.ofNat k) (by omega)
    rw [hK] at hR
    exact hR
  have hNotReent : isIndirectReentrancy inv [rewPid] corePid = false := by
    unfold isIndirectReentrancy
    simp [hNePid.symm]
  obtain ⟨prop, hCpiCall, hCommOk, hLensOk, hInc0, hOutProp, hDexOut, hDexVb, hDexTr,
    hMktOut, hMktRew, hDvOut, hDvAmt, hQvOut, hQvAmt⟩ :=
    hCoreCpi sBuf.mem inv i0 i1 i2 i3 i4 i5 i6
      hBufCaller hNotReent
      (by
        rw [hInvProg]
        exact hKeyBuf 9 (by decide))
      hInvDl
      (by
        rw [hInvDp]
        exact hD0)
      (by
        rw [hInvDp]
        exact hD1)
      hPrivValid hInfosValid hMetasRes hInvInfos hInvMl
      ⟨by
        rw [hInvMp]
        exact hM0.1,
       by
        rw [hInvMp]
        exact hM0.2.1,
       by
        rw [hInvMp]
        exact hM0.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM1.1,
       by
        rw [hInvMp]
        exact hM1.2.1,
       by
        rw [hInvMp]
        exact hM1.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM2.1,
       by
        rw [hInvMp]
        exact hM2.2.1,
       by
        rw [hInvMp]
        exact hM2.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM3.1,
       by
        rw [hInvMp]
        exact hM3.2.1,
       by
        rw [hInvMp]
        exact hM3.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM4.1,
       by
        rw [hInvMp]
        exact hM4.2.1,
       by
        rw [hInvMp]
        exact hM4.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM5.1,
       by
        rw [hInvMp]
        exact hM5.2.1,
       by
        rw [hInvMp]
        exact hM5.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM6.1,
       by
        rw [hInvMp]
        exact hM6.2.1,
       by
        rw [hInvMp]
        exact hM6.2.2⟩
      (hKeyBuf 2 (by decide)) (hKeyBuf 3 (by decide)) (hKeyBuf 4 (by decide)) (hKeyBuf 5 (by decide))
      (hKeyBuf 6 (by decide)) (hKeyBuf 7 (by decide)) (hKeyBuf 8 (by decide))
      ((hOwnBuf 2 (by decide)).trans (hA2 ▸ hDexOwn)) ((hOwnBuf 3 (by decide)).trans (hA3' ▸ hMktOwn))
      ((hOwnBuf 5 (by decide)).trans hMintOwn) ((hOwnBuf 6 (by decide)).trans (hA6' ▸ hDvOwn))
      ((hOwnBuf 7 (by decide)).trans (hA7' ▸ hQvOwn))
      hDL2 hDL3 hDL5 hDL6 hDL7
      (fun k hk => hByteAgree 2 (by decide) DexOff.size.toNat (hA2 ▸ hDexSz) k hk)
      (fun k hk => hByteAgree 3 (by decide) MktOff.size.toNat (hA3' ▸ hMktSz) k hk)
      (fun k hk => hByteAgree 5 (by decide) 82 hMintSz k hk)
      (fun k hk => hByteAgree 6 (by decide) 165 (hA6' ▸ hDvSz) k hk)
      (fun k hk => hByteAgree 7 (by decide) 165 (hA7' ▸ hQvSz) k hk)
      (by
        change sBuf.txDataAllocated ≤ MAX_TX_DATA_ALLOC
        rw [hBufAlloc]
        exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  have hModeComm : cpiModeOf sBuf inv = .committed := by
    simp only [cpiModeOf, hBufLinked]
    have hLo9 := hSlotLo 9 (by decide)
    have hHi9 := hSlotHi 9 (by decide)
    have hK9 : (keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hMB : memReadBytes sBuf.mem inv.progKeyPtr 32 = pubkeyToBytes corePid := by
      rw [hInvProg, memReadBytes_32_eq_pubkeyToBytes sBuf (keyPtr (S.slots.slotPtr 9))]
      exact congrArg pubkeyToBytes (hKeyBuf 9 (by decide))
    simp [hMB]
  have hSys := sysInvokeSignedC_succeeds buf (buf + 152) 7 (buf + 560 + 56) 1 sBuf inv prop
    (ptr_ne_zero_step hBufPos) (.inr (ptr_ne_zero_step (by
      rw [hOff1 152 152 rfl (by decide)]
      omega)))
    (by decide) rfl hPrivValid hInfosValid (by simp [hBufBase])
    (by
      rw [hBufCpi]
      exact hCpiCall)
    (fun _ => hCommOk) hLensOk
    (by
      rw [hInc0, UInt64.add_zero]
      exact UInt64.le_refl _)
    (by
      rw [hInc0, UInt64.add_zero, hBufAlloc]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  have hCallOk : cpiClaimReward (S.slots.slotPtr 9) accs7Ptr avail (keyPtr (S.slots.slotPtr 0))
      (rewPdaBump cfg0.data) s = .ok () _ :=
    (hRun _ rfl).trans (bind_ok hSys (f := fun rc => SolanaM.require (rc == 0) rc))
  have hRead64Eq {m1 m2 : UInt64 → UInt8} {p : Ptr} (hFit : p.toNat + 8 < 2 ^ 64)
      (hEq : ∀ x, inSpanNat p 8 x → m1 x = m2 x) : memReadU64 m1 p = memReadU64 m2 p := by
    have h1 : ({ mem := m1 } : SvmState).readU64 p = ({ mem := m2 } : SvmState).readU64 p :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (by
        unfold inSpan at hx
        unfold inSpanNat
        exact hx)
    exact h1
  have hInfoLenUnch (info : CpiAccountInfo) (hHiI : info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat)
      (hMemI : info ∈ decodeCpiInfos sBuf.mem (buf + 152) 7) :
      memReadU64 prop (info.infoPtr + 16) = info.dataLen := by
    have hLenB := decodeCpiInfos_mem_dataLen sBuf.mem (buf + 152) 7 info hMemI
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hAdd := u64_add_toNat_noWrap (a := info.infoPtr) (b := 16) (by omega)
    have hEq := hRead64Eq (m1 := prop) (m2 := sBuf.mem) (p := info.infoPtr + 16) (by omega)
      (fun x hx => by
        unfold inSpanNat at hx
        apply hOutProp x
        · intro h
          have hLo := hSlotLo 2 (by decide)
          have hDP := hSlotDP 2 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x at h
          unfold inSpan at h
          omega
        · intro h
          have hLo := hSlotLo 3 (by decide)
          have hDP := hSlotDP 3 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x at h
          unfold inSpan at h
          omega
        · intro h
          have hLo := hSlotLo 6 (by decide)
          have hDP := hSlotDP 6 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 6)) 165 x at h
          unfold inSpan at h
          omega
        · intro h
          have hLo := hSlotLo 7 (by decide)
          have hDP := hSlotDP 7 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 7)) 165 x at h
          unfold inSpan at h
          omega)
    exact hEq.trans hLenB
  have hMemEqProp := cpiCommittedWriteback_eq_prop_of_four hModeComm hAct0 hAct1 hAct4 hAct5
    hWr0 hWr1 hWr4 hWr5
    (hInfoLenUnch i0 (by
      rw [hOff1 152 152 rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_self ..))
    (hInfoLenUnch i1 (by
      rw [hOff2 152 56 152 56 rfl rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (hInfoLenUnch i4 (by
      rw [hOff2 152 224 152 224 rfl rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    (hInfoLenUnch i5 (by
      rw [hOff2 152 280 152 280 rfl rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    hDL2 hDL3 hDL6 hDL7
    (by
      have h := hSlotDataSpan 2 (by decide)
      rw [hA2, hDexSz] at h
      exact h)
    (by
      have h := hSlotDataSpan 3 (by decide)
      rw [hA3', hMktSz] at h
      exact h)
    (by
      have h := hSlotDataSpan 6 (by decide)
      rw [hA6', hDvSz] at h
      exact h)
    (by
      have h := hSlotDataSpan 7 (by decide)
      rw [hA7', hQvSz] at h
      exact h)
    hOutProp
  have hPre64 (j : Nat) (hj : j < 10) (o : UInt64) (ho : o.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) :
      memReadU64 sBuf.mem (dataPtr (S.slots.slotPtr j) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr j) + o) := by
    have hLo := hSlotLo j hj
    have hDP := hSlotDP j hj
    have hSp := hSlotDataSpan j hj
    have hAdd := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := o) (by omega)
    exact hRead64Eq (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hAboveBuf x (by omega)
  refine ⟨_, prop, hCallOk, hMemEqProp,
    fun x h0 h1 h4 h5 hAb => (hOutProp x h0 h1 h4 h5).trans (hAboveBuf x hAb),
    fun x hIn h1 h2 => (hDexOut x hIn h1 h2).trans (hAboveBuf x (by
      have hLo := hSlotLo 2 (by decide)
      have hDP := hSlotDP 2 (by decide)
      unfold inSpan at hIn
      omega)),
    hDexVb.trans (congrArg (· - avail) (hPre64 2 (by decide) DexOff.vaultBalance (by
      rw [hA2, hDexSz]
      decide))),
    hDexTr.trans (congrArg (· - avail) (hPre64 2 (by decide) DexOff.totalRewards (by
      rw [hA2, hDexSz]
      decide))),
    fun x hIn h1 => (hMktOut x hIn h1).trans (hAboveBuf x (by
      have hLo := hSlotLo 3 (by decide)
      have hDP := hSlotDP 3 (by decide)
      unfold inSpan at hIn
      omega)),
    hMktRew.trans (congrArg (· - avail) (hPre64 3 (by decide) MktOff.rewardAccrued (by
      rw [hA3', hMktSz]
      decide))),
    fun x hIn h1 => (hDvOut x hIn h1).trans (hAboveBuf x (by
      have hLo := hSlotLo 6 (by decide)
      have hDP := hSlotDP 6 (by decide)
      unfold inSpan at hIn
      omega)),
    hDvAmt.trans (congrArg (· - avail) (hPre64 6 (by decide) 64 (by
      rw [hA6', hDvSz]
      decide))),
    fun x hIn h1 => (hQvOut x hIn h1).trans (hAboveBuf x (by
      have hLo := hSlotLo 7 (by decide)
      have hDP := hSlotDP 7 (by decide)
      unfold inSpan at hIn
      omega)),
    hQvAmt.trans (congrArg (· + avail) (hPre64 7 (by decide) 64 (by
      rw [hA7', hQvSz]
      decide))),
    hSpBuf, hBufSlot⟩

end Percolator.Reward.Proofs
