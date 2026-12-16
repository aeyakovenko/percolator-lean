import Percolator.Verify.TypedIncClaimCpiBackAux

/-!
# Backward CPI Frame for `CPI.tokenMintToSigned`

Composes `mintToBody_stage_elim` and `defaultCpiHandler_splMintTo_back` to prove that
`CPI.tokenMintToSigned` (Op 3 `ClaimEpoch`) preserves `owner`/`dataLen` of every non-duplicate
slot and preserves `SlotBody` of every non-duplicate slot owned by `prog ≠ splTokenProgId`.
-/

namespace Percolator.Verify.TypedIncClaimCpiBack

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedIncClaimCpiBackAux
open Percolator.Verify.TypedGovEscrowCpiFrame

theorem cfgFrozen_of_frozen {cfg : IncPoolCfg} {c c' : Chain}
    (hCfg : IncCfgLive cfg c)
    (hEx : (c'.accts cfg.cfgKey).isSome = true)
    (hOwn : (c'.acctOrEmpty cfg.cfgKey).owner = cfg.incProg)
    (hSz : (c'.acctOrEmpty cfg.cfgKey).data.size = IncentiveConfig.size.toNat)
    (hMag : (cfgRecord c' cfg.cfgKey).magic = INC_CFG_MAGIC)
    (hF : Frozen (cfgRecord c cfg.cfgKey) (cfgRecord c' cfg.cfgKey)) :
    IncCfgLive cfg c' ∧
    cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
    (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint := by
  obtain ⟨hB, hM, -, -, -, -, hT, hL, hG, -, -⟩ := hF
  refine ⟨{
    exists_ := hEx
    ownerProg := hOwn
    size := hSz
    magic := hMag
    bump := hB.trans hCfg.bump
    mint := hM.trans hCfg.mint
    epochLenGe2 := hL ▸ hCfg.epochLenGe2
    claimOpenFit := by
      unfold cfgClaimOpenSlot
      rw [hG, hL]
      exact hCfg.claimOpenFit
  }, ?_, hT⟩
  unfold cfgClaimOpenSlot
  rw [hG, hL]

theorem slot_dataSub_misses_body_or_hdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {off w : UInt64} (hOff : off.toNat + w.toNat ≤ 165)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {x : Ptr}
    (hCase : (k ≠ j ∧ SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) ∨
      (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
       ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 88))) :
    ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg k) + off) w x := by
  intro hIn
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHiK : (incSlotOf c metas sg k).toNat + 88 +
      (c.acctOrEmpty (metas[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPDK := dataPtr_toNat_of_lt (a := incSlotOf c metas sg k) (by omega)
  have hAdd : (AccountView.dataPtr (incSlotOf c metas sg k) + off).toNat =
      (incSlotOf c metas sg k).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPDK]
  unfold inSpan at hIn
  rw [hAdd] at hIn
  have hFullK : inSlotFull (incSlotOf c metas sg k)
      (c.acctOrEmpty (metas[k]'hk).key).data.size x := by
    unfold inSlotFull inSpanNat
    omega
  rcases hCase with ⟨hne, hBody⟩ | hHdr
  · have hFullJ : inSlotFull (incSlotOf c metas sg j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hBody with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hk hj hne hndk hndj hFullJ hFullK
  · by_cases hEq : k = j
    · subst hEq
      rcases hHdr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    · have hFullJ : inSlotFull (incSlotOf c metas sg j)
          (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat
        rcases hHdr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals omega
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hk hj hEq hndk hndj hFullJ hFullK

/-- Backward CPI frame for `CPI.tokenMintToSigned` (Op 3 `ClaimEpoch`):
    under `defaultCpiHandler`, preserves `owner`/`dataLen` of EVERY non-duplicate slot and
    preserves `SlotBody` of EVERY non-duplicate slot owned by `prog ≠ splTokenProgId`. -/
theorem tokenMintToSigned_preserves_inc {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    (hLen8 : 8 ≤ metas.length)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd7 : ((txAccSpecs c metas sg)[7]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    {s1 s2 : SvmState} {amt : UInt64} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (hHand : s1.cpiHandler = defaultCpiHandler)
    (hSpLo : 368 ≤ s1.stackSp.toNat) (hSpHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokKey : readPubkey s1 (AccountView.keyPtr (incSlotOf c metas sg 7)) = splTokenProgId)
    (hRun : CPI.tokenMintToSigned (incSlotOf c metas sg 7) (incSlotOf c metas sg 4)
        (incSlotOf c metas sg 5) (incSlotOf c metas sg 6) amt tag seed bump s1 = .ok () s2) :
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      ∀ x, (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧
            x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
          ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧
            x.toNat < (incSlotOf c metas sg j).toNat + 88)) →
        s2.mem x = s1.mem x) ∧
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      readPubkey s1 (AccountView.ownerPtr (incSlotOf c metas sg j)) ≠ splTokenProgId →
      ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        s2.mem x = s1.mem x) := by
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  have hInfo4 := serializeTx_slot_info c metas sg ix pid hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix pid hB h5lt hnd5
  have hInfo7 := serializeTx_slot_info c metas sg ix pid hB h7lt hnd7
  obtain ⟨buf, sPrep, rc, hBufHi, hPrepHand, hcpi, hAbove, hProgPtr, hDataPtr, hDataLen, hOp7,
      hMDP, hMOP, hDDP, hDOP, hMPtr, hMLen, hM0K, hM1K, hM2K⟩ :=
    mintToBody_stage_elim hHand hSpLo hSpHi hRun
  obtain ⟨hZero, hProp⟩ := sysInvokeSignedC_ok_elim hcpi
  rw [hPrepHand] at hZero hProp
  let inv := decodeCpiInvocation sPrep.mem buf (buf + 88) 3 (s1.stackSp - 96 + 80) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  have hLo7 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 7).toNat := hInfo7.1
  have hHi7 : (incSlotOf c metas sg 7).toNat + 88 +
      (c.acctOrEmpty (metas[7]'h7lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
  have hK7 : (AccountView.keyPtr (incSlotOf c metas sg 7)).toNat = (incSlotOf c metas sg 7).toNat + 8 := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
  have hTokPrep : readPubkey sPrep (AccountView.keyPtr (incSlotOf c metas sg 7)) = splTokenProgId :=
    (readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s1) (by omega)
      fun x ⟨hx1, _⟩ => hAbove x (by omega)).trans hTokKey
  have hSplInv : isSplTokenV1Inv sPrep.mem inv := by
    unfold isSplTokenV1Inv
    have hPP : inv.progKeyPtr = AccountView.keyPtr (incSlotOf c metas sg 7) := hProgPtr
    rw [hPP]
    exact isSplTokenV1Inv_of_key hTokPrep
  cases hRes : defaultCpiHandler sPrep.mem inv with
  | mk r mem' =>
    rw [hRes] at hZero hProp
    dsimp only at hZero hProp
    subst hZero
    have hInfosEq : inv.infos = [
        { infoPtr := buf + 88, keyPtr := memReadU64 sPrep.mem (buf + 88),
          lamportsPtr := memReadU64 sPrep.mem (buf + 88 + 8),
          dataLen := memReadU64 sPrep.mem (buf + 88 + 16),
          dataPtr := memReadU64 sPrep.mem (buf + 88 + 24),
          ownerPtr := memReadU64 sPrep.mem (buf + 88 + 32),
          isSigner := sPrep.mem (buf + 88 + 48) != 0,
          isWritable := sPrep.mem (buf + 88 + 49) != 0 },
        { infoPtr := buf + 88 + 56, keyPtr := memReadU64 sPrep.mem (buf + 88 + 56),
          lamportsPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 8),
          dataLen := memReadU64 sPrep.mem (buf + 88 + 56 + 16),
          dataPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 24),
          ownerPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 32),
          isSigner := sPrep.mem (buf + 88 + 56 + 48) != 0,
          isWritable := sPrep.mem (buf + 88 + 56 + 49) != 0 },
        { infoPtr := buf + 88 + 56 + 56, keyPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 56),
          lamportsPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 56 + 8),
          dataLen := memReadU64 sPrep.mem (buf + 88 + 56 + 56 + 16),
          dataPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 56 + 24),
          ownerPtr := memReadU64 sPrep.mem (buf + 88 + 56 + 56 + 32),
          isSigner := sPrep.mem (buf + 88 + 56 + 56 + 48) != 0,
          isWritable := sPrep.mem (buf + 88 + 56 + 56 + 49) != 0 }] := rfl
    have hDL : inv.dataLen ≥ 9 := by
      have hL : inv.dataLen = 9 := hDataLen
      rw [hL]
      decide
    have hOp : sPrep.mem inv.dataPtr = 7 := by
      have hDP : inv.dataPtr = buf + 256 := hDataPtr
      rw [hDP]
      exact hOp7
    have hMPtrNe : inv.metasPtr ≠ 0 := by
      have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have h40n : (40 : UInt64).toNat = 40 := rfl
      have h40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
      have hMp : inv.metasPtr = buf + 40 := hMPtr
      intro h0
      have := congrArg UInt64.toNat (hMp.symm.trans h0)
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    have hM0' : memReadU64 sPrep.mem inv.metasPtr = memReadU64 sPrep.mem (buf + 88) := by
      have hMp : inv.metasPtr = buf + 40 := hMPtr
      rw [hMp]
      exact hM0K
    have hM1' : memReadU64 sPrep.mem (inv.metasPtr + 16) = memReadU64 sPrep.mem (buf + 88 + 56) := by
      have hMp : inv.metasPtr = buf + 40 := hMPtr
      rw [hMp]
      exact hM1K
    have hM2' : memReadU64 sPrep.mem (inv.metasPtr + 16 + 16) =
        memReadU64 sPrep.mem (buf + 88 + 56 + 56) := by
      have hMp : inv.metasPtr = buf + 40 := hMPtr
      rw [hMp]
      exact hM2K
    obtain ⟨hOwn4, hOwn5, -, -, hFrame⟩ :=
      defaultCpiHandler_splMintTo_back sPrep.mem mem' inv _ _ _ hSplInv hDL hOp hInfosEq
        hMLen hMPtrNe hM0' hM1' hM2' hRes
    dsimp only at hOwn4 hOwn5 hFrame
    rw [hMOP] at hOwn4
    rw [hDOP] at hOwn5
    rw [hMDP, hDDP] at hFrame
    have hHi4 : (incSlotOf c metas sg 4).toNat + 88 +
        (c.acctOrEmpty (metas[4]'h4lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo4.2.1
    have hHi5 : (incSlotOf c metas sg 5).toNat + 88 +
        (c.acctOrEmpty (metas[5]'h5lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hPD4 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 4) (by omega)
    have hPD5 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 5) (by omega)
    have hMW : (AccountView.dataPtr (incSlotOf c metas sg 4) + 36).toNat + 8 ≤ 2 ^ 64 := by
      have : (36 : UInt64).toNat = 36 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPD4]
      omega
    have hDW : (AccountView.dataPtr (incSlotOf c metas sg 5) + 64).toNat + 8 ≤ 2 ^ 64 := by
      have : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPD5]
      omega
    have hOwnEq : ∀ (k : Nat) (hk : k < metas.length)
        (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
        memEq32 sPrep.mem (AccountView.ownerPtr (incSlotOf c metas sg k)) inv.progKeyPtr = true →
        readPubkey s1 (AccountView.ownerPtr (incSlotOf c metas sg k)) = splTokenProgId := by
      intro k hk hndk hEq
      have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
      have hLoK : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg k).toNat := hInfoK.1
      have hHiK : (incSlotOf c metas sg k).toNat + 88 +
          (c.acctOrEmpty (metas[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
      have hPK : (AccountView.ownerPtr (incSlotOf c metas sg k)).toNat = (incSlotOf c metas sg k).toNat + 40 := by
        have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
        rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40]
      have hPP : inv.progKeyPtr = AccountView.keyPtr (incSlotOf c metas sg 7) := hProgPtr
      rw [← readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s1) (by omega)
        fun x ⟨hx1, _⟩ => hAbove x (by omega), pubkey_eq_of_memEq32 hEq, hPP]
      exact hTokPrep
    have hOwn4Eq := hOwnEq 4 h4lt hnd4 hOwn4
    have hOwn5Eq := hOwnEq 5 h5lt hnd5 hOwn5
    refine ⟨fun j hj hndj x hx => ?_, fun j hj hndj hNotSpl x hx => ?_⟩
    · have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
        (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega
      exact (hProp x (hFrame hMW hDW x
        (slot_dataSub_misses_body_or_hdr (pid := pid) hB h4lt hnd4 (by decide) hj hndj (Or.inr hx))
        (slot_dataSub_misses_body_or_hdr (pid := pid) hB h5lt hnd5 (by decide) hj hndj (Or.inr hx)))).trans
        (hAbove x hxLo)
    · have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
        (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega
      have hne4 : 4 ≠ j := fun h => hNotSpl (h ▸ hOwn4Eq)
      have hne5 : 5 ≠ j := fun h => hNotSpl (h ▸ hOwn5Eq)
      exact (hProp x (hFrame hMW hDW x
        (slot_dataSub_misses_body_or_hdr (pid := pid) hB h4lt hnd4 (by decide) hj hndj (Or.inl ⟨hne4, hx⟩))
        (slot_dataSub_misses_body_or_hdr (pid := pid) hB h5lt hnd5 (by decide) hj hndj (Or.inl ⟨hne5, hx⟩)))).trans
        (hAbove x hxLo)

end Percolator.Verify.TypedIncClaimCpiBack

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimCpiBack."
