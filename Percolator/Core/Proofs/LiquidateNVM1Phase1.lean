import Percolator.Core.Proofs.LiquidateNVM1Helpers
import LeanSVM.Verify.SplExitAuto

/-!
# Percolator.Core.Proofs.LiquidateNVM1Phase1

Phase 1 of the Mode-1 takeover concrete non-vacuity witness (`m1_phase1_cpi`): executes
`handleLiquidate` on `m1Chain` from `S.slots.sPre` through `settleAndRefreshLeg`,
`checkAllLegsFreshLoop`, fee deduction (`50_000`), and the SPL Token PDA fee transfer
`CPI.tokenTransferCheckedSigned`, returning the clean post-CPI state `sCpi` with its
exact stack/frame invariants for `LiquidateNV.lean`.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
open Percolator.Verify.PromiseCoreKernelFwd

/-- Mode-1 continuation of `handleLiquidate` immediately after `tokenTransferCheckedSigned`. -/
def m1TailProg (S : LocalTxSetup m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid) (fc : Ptr) :
    SolanaM Unit := do
  let dData := AccountView.dataPtr (S.slots.slotPtr 0)
  let mData := AccountView.dataPtr (S.slots.slotPtr 1)
  let fData := AccountView.dataPtr (S.slots.slotPtr 2)
  let tokProg := S.slots.slotPtr 6
  SolanaM.require ((0 : UInt64) == 0) PErr.insufficientMargin
  SolanaM.require (UInt64.ofNat m1Metas.length >= 9) Err.notEnoughAccountKeys
  let liqPfl ← AccountView.nextCursor tokProg
  let liqOwner ← AccountView.nextCursor liqPfl
  requireNonDup liqPfl PErr.aliasedAccounts
  requireNonDup liqOwner PErr.aliasedAccounts
  requireSigner liqOwner
  requireWritable liqPfl
  requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
  checkOwnedMagic liqPfl S.slots.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  let lData := AccountView.dataPtr liqPfl
  PortfolioHeader.require_dex lData (AccountView.keyPtr (S.slots.slotPtr 0)) PErr.dexMismatch
  PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
  let oiSide ← if SIDE_LONG == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr (S.slots.slotPtr 1)) 0
  let liqLp := legPtrAt lData liqSlot
  let liqSide ← Leg.get_side liqLp
  SolanaM.require (liqSide == SIDE_FLAT || liqSide == SIDE_LONG) PErr.invalidSide
  let _ ← settleAndRefreshLeg dData mData lData liqSlot 1 false
  creditLegRaw mData lData liqSlot SIDE_LONG 1_000_000 1
  requirePortfolioIm lData fc 1
  debitLegRaw mData fData 0 1_000_000 1
  freeLegIfEmpty fData 0

private theorem liqBaseUnpack_plain (inp : Ptr) : PlainPres (LiquidateBaseAccs.unpack inp) := by
  plain_pres []

private theorem checkDexVaultAndMint_plain (d m v t : UInt64) : PlainPres (checkDexVaultAndMint d m v t) := by
  plain_pres []

private theorem checkOracleFresh_plain (m c : UInt64) : PlainPres (checkOracleFresh m c) := by
  plain_pres []

private theorem cpi_stack_above_sp
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 pda
        storeU32 (sbuf + 32) 0 tagU32
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 keySeedPtr
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        SplTokenSpecs.mirrorExecTransferChecked tokProg sbuf amt dec (sbuf + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨hSb, hSbHi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩
  have hs2 : s2 = s1.writeU64 (a + 0) src := by
    cases hW0
    rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩
  have hs3 : s3 = s2.writeU64 (a + 8) mint := by
    cases hW1
    rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩
  have hs4 : s4 = s3.writeU64 (a + 16) dst := by
    cases hW2
    rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩
  have hsA0 : sA0 = s4.writeU64 (a + 24) pda := by
    cases hW3
    rfl
  have ha32 := SplTokenSpecs.ptr_add (b := a) 32 32 (by omega)
  have h40 : a + 40 = a + 32 + 8 := by
    rw [u64_add_assoc]
    rfl
  have h88 : a + 88 = a + 32 + 56 := by
    rw [u64_add_assoc]
    rfl
  rw [h40, h88] at hOk
  obtain ⟨sA, hASp, hAH, _, _, _, _, _, hPdaOut, hExec⟩ := SplTokenSpecs.pda3_stores_bind_ok (by omega) hOk
  have hsA0Eq : sA0 = writePubkey s1 a ⟨src, mint, dst, pda⟩ := by
    rw [hsA0, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := SplTokenSpecs.store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst)
    (v3 := pda) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨(by
          unfold inSpanNat at hin
          omega), (by
          unfold inSpanNat at hin
          omega)⟩),
      hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, (by
            unfold inSpanNat at hin
            omega)⟩), hs1]
  have hAbvA := SplTokenSpecs.stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by
        unfold inSpan at hx
        unfold inSpanNat at hin
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have hASpEq : sA.stackSp = a := by
    rw [hASp, hsA0Eq, hs1]
    rfl
  have hACah : sA.cpiHandler = hCpi := by
    rw [hAH, hsA0Eq, hs1]
    exact hHand
  have hTokA : accKey sA tokProg = splTokenProgId := by
    have := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accKey
    exact (SplTokenSpecs.pk_eq_abv _ (by omega) (by omega) hAbvA).trans hTokId
  have hA1 : sA.readU64 (a + 8) = mint := by
    have hp := SplTokenSpecs.ptr_add (b := a) 8 8 (by omega)
    rw [hEq0 (a + 8) (by
          rw [hp]
          omega), hsA0Eq]
    exact hS4.2.1
  have hA2 : sA.readU64 (a + 16) = dst := by
    have hp := SplTokenSpecs.ptr_add (b := a) 16 16 (by omega)
    rw [hEq0 (a + 16) (by
          rw [hp]
          omega), hsA0Eq]
    exact hS4.2.2.1
  have hA3 : sA.readU64 (a + 24) = pda := by
    have hp := SplTokenSpecs.ptr_add (b := a) 24 24 (by omega)
    rw [hEq0 (a + 24) (by
          rw [hp]
          omega), hsA0Eq]
    exact hS4.2.2.2.1
  obtain ⟨sPrep, _, _, proposedMem, _, _, hPrepOut, _, _, _, _, _, _, _, _, _,
    _, hInvDP, hInvDL, hOp12, _, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, hMemPost⟩ :=
    SplTokenSpecs.mirrorExecTransferChecked_base hPol hACah (by
          rw [hASpEq]
          omega) (by
          rw [hASpEq]
          omega)
      (by
            rw [hEq0 a (by omega), hsA0Eq]
            exact hS4.1) hA1 hA2 hA3
      hTokLo hTokNW hTokA hSrcOk.1 (by
            have := hSrcOk.2
            omega) hDstOk.1 (by
            have := hDstOk.2
            omega) hExec
  have hSgB : (a + 32 + 56 == 0) = false := beq_false_of_ne fun h => by
    have := congrArg UInt64.toNat h
    rw [SplTokenSpecs.ptr_add 56 56 (by omega), ha32] at this
    change a.toNat + 88 = 0 at this
    omega
  simp only [hSgB, Bool.false_eq_true, ↓reduceIte] at hInvMPtr hInvMLen hMPtrNe0 hInvDP hInvDL
  simp only [hSgB, Bool.false_eq_true, ↓reduceIte] at hInvInfos hProgSpl hDefOk hMemPost
  have hSrcLenEq : sA.readU64 (src + ABI.accDataLenOffset) = s.readU64 (src + ABI.accDataLenOffset) := by
    have h80 := SplTokenSpecs.ptr_add (b := src) ABI.accDataLenOffset 80 (by omega)
    exact SplTokenSpecs.u64_eq_abv _ (by omega) (by omega) hAbvA
  have hDstLenEq : sA.readU64 (dst + ABI.accDataLenOffset) = s.readU64 (dst + ABI.accDataLenOffset) := by
    have h80 := SplTokenSpecs.ptr_add (b := dst) ABI.accDataLenOffset 80 (by omega)
    exact SplTokenSpecs.u64_eq_abv _ (by omega) (by omega) hAbvA
  let inv := decodeCpiInvocation sPrep.mem (sA.stackSp - 344) (sA.stackSp - 344 + 104) 4 (a + 32 + 56) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  obtain ⟨dst', auth', hDstOr, _, _, _, _, hInvRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem inv _ _ _ _
      hProgSpl (by
            rw [hInvDL]
            decide) (by
            rw [hInvDP]
            exact hOp12) hInvInfos
      hInvMLen hMPtrNe0 (by
            rw [hInvMPtr]
            exact hMR0) (by
            rw [hInvMPtr]
            exact hMR1)
      (by
            rw [hInvMPtr]
            exact hMR2) (by
            rw [hInvMPtr]
            exact hMR3) hDefOk
  rcases defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem inv _ _ dst' auth' []
      hProgSpl (by
            rw [hInvDL]
            decide) (by
            rw [hInvDP]
            exact hOp12) hInvRes hDefOk with
    ⟨_, _, _, _, _, _, hSrcSz, hDstSz, _, _, _, _, _, _, _, _, hSelfEq, _⟩
  dsimp only at hSrcSz
  rw [hSrcLenEq] at hSrcSz
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSrcNW165 : src.toNat + 88 + 165 < 2 ^ 64 := by
    have := hSrcOk.2
    rwa [hSrcSz, h165] at this
  have hSpEq : sA.stackSp - 344 = s.stackSp - 448 := by
    rw [hASpEq]
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  intro x hxLo hxHi
  have hPrepS : sPrep.mem x = s.mem x := by
    have hB : (sA.stackSp - 344).toNat + 344 ≤ s.stackSp.toNat := by
      have : (448 : UInt64).toNat = 448 := rfl
      rw [hSpEq, u64_sub_toNat_noWrap (by omega)]
      omega
    exact (hPrepOut x (fun hin => (by
          unfold inSpanNat at hin
          omega))).trans
      (hAOut x (fun hin => (by
            unfold inSpanNat at hin
            omega)))
  rw [hMemPost x]
  split
  · rcases hDstOr with rfl | rfl
    · rw [hSelfEq (memEq32_self sPrep.mem (AccountView.keyPtr src))]
      exact hPrepS
    · dsimp only at hDstSz
      rw [hDstLenEq] at hDstSz
      have hDstNW165 : dst.toNat + 88 + 165 < 2 ^ 64 := by
        have := hDstOk.2
        rwa [hDstSz, h165] at this
      have hGF := defaultCpiHandler_splTransferChecked_general_frame sPrep.mem proposedMem inv _ _ _ auth' []
        hProgSpl (by
              rw [hInvDL]
              decide) (by
              rw [hInvDP]
              exact hOp12) hInvRes hDefOk
        (by
              dsimp only
              rw [SplTokenSpecs.ptr_add 64 64 (by omega), hSrcD]
              omega)
        (by
              dsimp only
              rw [SplTokenSpecs.ptr_add 64 64 (by omega), hDstD]
              omega)
        (by
              dsimp only
              rw [SplTokenSpecs.ptr_add ABI.accLamportsOffset 72 (by omega)]
              omega)
        (by
              dsimp only
              rw [SplTokenSpecs.ptr_add ABI.accLamportsOffset 72 (by omega)]
              omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have hS64 := SplTokenSpecs.ptr_add (b := AccountView.dataPtr src) 64 64 (by omega)
      have hD64 := SplTokenSpecs.ptr_add (b := AccountView.dataPtr dst) 64 64 (by omega)
      have hS72 := SplTokenSpecs.ptr_add (b := src) ABI.accLamportsOffset 72 (by omega)
      have hD72 := SplTokenSpecs.ptr_add (b := dst) ABI.accLamportsOffset 72 (by omega)
      exact (hGF.2.2 x
        (fun h => (by
              dsimp only at h
              have := h.1
              omega))
        (fun h => (by
              dsimp only at h
              have := h.1
              omega))
        (fun h => (by
              dsimp only at h
              have := h.1
              omega))
        (fun h => (by
              dsimp only at h
              have := h.1
              omega))).trans hPrepS
  · exact hPrepS

theorem m1_phase1_cpi :
    let S := m1_localSetup [lLiqOwnK]
    let D0 := Dex.read S.slots.sPre (S.slots.dataPtr 0)
    let M0 := Market.read S.slots.sPre (S.slots.dataPtr 1)
    let H0 := PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2)
    let L0 := Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0)
    ∃ (sCpi : SvmState) (fc mktArr : Ptr),
      Percolator.Core.dispatch ACC_MEM_LO (serializeTx m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid) =
        m1TailProg S fc sCpi ∧
      MemStackOr S.slots.sPre sCpi (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5]) ∧
      StackRoom sCpi 280 ∧
      sCpi.stackSp.toNat ≤ fc.toNat ∧
      fc.toNat + 48 ≤ STACK_MEM_HI.toNat ∧
      mktArr.toNat = fc.toNat + 40 ∧
      fc ≠ 0 ∧
      sCpi.readU64 (fc + FreshCtx.progIdOff) = S.slots.progIdPtr ∧
      sCpi.readU64 (fc + FreshCtx.mktArrOff) = mktArr ∧
      sCpi.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sCpi.readU64 (mktArr + 0) = S.slots.slotPtr 1 ∧
      Dex.read sCpi (S.slots.dataPtr 0) = { D0 with totalCapital := 750_000, vaultBalance := 950_000 } ∧
      Market.read sCpi (S.slots.dataPtr 1) = M0 ∧
      PortfolioHeader.read sCpi (S.slots.dataPtr 2) = { H0 with totalLockedMm := 150_000 } ∧
      Leg.read sCpi (legPtrAt (S.slots.dataPtr 2) 0) = { L0 with lockedMm := 150_000 } := by
  let S := m1_localSetup [lLiqOwnK]
  have hDisp := dispatch_op12_eq (pid := lPid) S.bounds (by decide) rfl
  have hA0 : S.slots.acct ⟨0, by decide⟩ = Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000 := rfl
  have hA1 : S.slots.acct ⟨1, by decide⟩ = Core.Abi.mkLiqMktAcct 1_000_000 200_000 := rfl
  have hA2 : S.slots.acct ⟨2, by decide⟩ = Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000 := rfl
  have hA3 : S.slots.acct ⟨3, by decide⟩ = Core.Abi.mkTokAcct lDestK lLiqOwnK 0 := rfl
  have hA4 : S.slots.acct ⟨4, by decide⟩ = Core.Abi.abiMintAcct := rfl
  have hA5 : S.slots.acct ⟨5, by decide⟩ = Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000 := rfl
  obtain ⟨⟨hSz0, hDMag, hDDec, hDBump, hDMint, hDVault, hDVBal, hDCap, hDBuf, _⟩,
          ⟨hSz1, hMMag, hMSt, hMDex, hMMark, hMLast, hMStale, hMIm, hMMm, hMLiqFee,
           hMOiL, hMOiS, hMRawL, hMRawS, hMAdlL, hMAdlS, hMKL, hMKS, hMActL, hMMin, hMBuf, hMId⟩,
          ⟨hSz2, hPMag, hPDex, hPOwn, hHCap, hHLk, hHMm, hHIm,
           hLAct, hLSide, hLPo, hLBm, hLMId, hLMkt, hLRaw, hLEntK, hLPnl, hLCmm, hLCim, hLLr, hLLk, hIdle2⟩,
          _, hSplR⟩ := m1_data_props
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    rw [hA0, hSz0]
    exact Nat.le_refl _
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    rw [hA1, hSz1]
    exact Nat.le_refl _
  have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by decide⟩).data.size := by
    rw [hA2, hSz2]
    exact Nat.le_refl _
  have hRdD0 := (Dex.readBytes_eq_read_pre S.slots (S.nonDup ⟨0, by decide⟩) hFitD).symm
  have hRdM0 := (Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨1, by decide⟩) hFitM).symm
  have hRdH0 := (PortfolioHeader.readBytes_eq_read_pre S.slots (S.nonDup ⟨2, by decide⟩)
    (Nat.le_trans (by decide) hFitP)).symm
  have hRdL0 : Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) =
      legAt (S.slots.acct ⟨2, by decide⟩).data 0 :=
    ((portfolioLayout.readBytes_pre S.slots (i := ⟨2, by decide⟩)
      (S.nonDup ⟨2, by decide⟩) hFitP).2.1 0 (by decide)).symm
  rw [hA0] at hRdD0
  rw [hA1] at hRdM0
  rw [hA2] at hRdH0 hRdL0
  let D0 := Dex.read S.slots.sPre (S.slots.dataPtr 0)
  let M0 := Market.read S.slots.sPre (S.slots.dataPtr 1)
  let H0 := PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2)
  let L0 := Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0)
  rw [← hRdD0] at hDMag hDDec hDBump hDMint hDVault hDVBal hDCap hDBuf
  rw [← hRdM0] at hMMag hMSt hMDex hMMark hMLast hMStale hMIm hMMm hMLiqFee hMOiL hMOiS hMRawL hMRawS
  rw [← hRdM0] at hMAdlL hMAdlS hMKL hMKS hMActL hMMin hMBuf hMId
  rw [← hRdH0] at hPMag hPDex hPOwn hHCap hHLk hHMm hHIm
  rw [← hRdL0] at hLAct hLSide hLPo hLBm hLMId hLMkt hLRaw hLEntK hLPnl hLCmm hLCim hLLr hLLk
  obtain ⟨sClk, hClkSp, hClkMem, _, cClk, hPre⟩ := liq_prefix_fwd S (by decide) (mode := 1) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (by
          rw [hA0]
          rfl) (by
          rw [hA1]
          rfl) (by
          rw [hA2]
          rfl)
    (by
          rw [hA4]
          rfl) (by
          rw [hA5]
          rfl) rfl (by decide)
    (by
          rw [hA0]
          exact hSz0) (by
          rw [hA1]
          exact hSz1) (by
          rw [hA2]
          exact hSz2)
    (by
          rw [hA0]
          exact hRdD0.symm) (by
          rw [hA1]
          exact hRdM0.symm)
    (by
          rw [hA2]
          exact hRdH0.symm) (by
          rw [hA2]
          exact hRdL0.symm)
    ⟨hDMag, hDMint, hDVault, hMMag, hMDex, hMSt, hMLast, hMStale, hMId, hMOiL,
      hPMag, hPDex, hLAct, hLMId, hLMkt, hLSide, hLRaw⟩
  have hClkRoom : StackRoom sClk 3900 := by
    have hSp0 : S.slots.sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime ..).1
    rw [StackRoom, hClkSp, hSp0]
    decide
  have hClkPlain : PlainState S.slots.sPre sClk := by
    have hPr := hPre (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => pure ())
    refine (?_ : PlainPres _) S.slots.sPre () sClk hPr
    plain_pres [liqBaseUnpack_plain _, checkDexVaultAndMint_plain _ _ _ _,
      checkOracleFresh_plain _ _]
  have pf := mk_pframe S (by decide) hFitD hFitM hFitP
  have f0 := pf.leg (i := 0) (by decide)
  have hWallInDirty : ∀ x, Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x → S.slots.inDirtyDataSlots [0, 1, 2] x := by
    intro x hx
    have sdOf (j : Fin 9) (hj : j.val ∈ [0, 1, 2]) {sz : UInt64}
        (hFit : sz.toNat ≤ (S.slots.acct j).data.size) (h : inSpan (S.slots.dataPtr j.val) sz x) :=
      Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup j) hj hFit h
    rcases hx with h | h | h | h
    · exact sdOf ⟨0, by decide⟩ (by decide) hFitD (inFieldSpans_inSpan pf.vd (by decide) h)
    · exact sdOf ⟨1, by decide⟩ (by decide) hFitM (inFieldSpans_inSpan pf.vm (by decide) h)
    · exact sdOf ⟨2, by decide⟩ (by decide) (Nat.le_trans (by decide) hFitP) (inFieldSpans_inSpan f0.vp (by decide) h)
    · exact sdOf ⟨2, by decide⟩ (by decide) hFitP
        (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide)
          ((legLayout_ptr _ 0).symm ▸ inFieldSpans_inSpan f0.vl (by decide) h))
  -- Victim `settleAndRefreshLeg`
  have hVicEff : effNat L0 M0 = 1_000_000 := by
    unfold effNat
    rw [hLSide, hLRaw, hMOiL, hMRawL]
    simp only [↓reduceIte]
    decide
  have hVicMm : newMarginNat L0 M0 M0.mmBps = 280_000 := by
    unfold newMarginNat
    rw [hVicEff, hLSide, hLRaw, hMMark, hMMm, hMMin, hMOiL, hMRawL]
    unfold marginAdlFloorNat marginReqNat adlDustNat
    simp only [↓reduceIte]
    decide
  have hVicIm : newMarginNat L0 M0 M0.imBps = 500_000 := by
    unfold newMarginNat
    rw [hVicEff, hLSide, hLRaw, hMMark, hMIm, hMMin, hMOiL, hMRawL]
    unfold marginAdlFloorNat marginReqNat adlDustNat
    simp only [↓reduceIte]
    decide
  have hVicSync : SyncFits L0 M0 H0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hVicEff, hMMark]
      decide
    · intro b hb
      rcases hb with hEq | hEq
      · rw [hEq, hVicEff]
        unfold marginReqNat adlDustNat oiOf rawOf
        rw [hLSide, hMMark, hMMm, hMOiL, hMRawL]
        simp only [↓reduceIte]
        decide
      · rw [hEq, hVicEff]
        unfold marginReqNat adlDustNat oiOf rawOf
        rw [hLSide, hMMark, hMIm, hMOiL, hMRawL]
        simp only [↓reduceIte]
        decide
    · rw [hVicMm, hHMm, hLCmm]
      decide
    · rw [hVicIm, hHIm, hLCim]
      decide
    · rw [hHLk, hLLk]
      decide
    · rw [hHCap, hHLk]
      decide
  obtain ⟨sSet, hSetOk, nM0, nI0, hStSet, hNM0, hNI0, cSetRaw, _⟩ := settleAndRefreshLeg_fwd pf (by decide) 1 false cClk
    ⟨Nat.le_trans (by decide) hClkRoom.1, hClkRoom.2⟩ hVicSync
    (fun _ _ => (by
          unfold Specs.kSideOf
          rw [hLSide, hLEntK, hMKL]
          rfl)) hLPnl
  have hSetPlain : PlainState sClk sSet := settleAndRefreshLeg_plain hSetOk
  have hSyMmEq : nM0 = 280_000 := UInt64.toNat_inj.mp (hNM0.trans hVicMm)
  have hSyImEq : nI0 = 500_000 := UInt64.toNat_inj.mp (hNI0.trans hVicIm)
  have hH0Sy : syncHdr H0 L0 nM0 nI0 = H0 := by
    rw [hSyMmEq, hSyImEq]
    have hGen : ∀ (h : PortfolioHeader) (l : Leg),
        h.capital = 0 → h.totalLockedMm = 200_000 → h.totalMm = 280_000 → h.totalIm = 500_000 →
        l.cachedMm = 280_000 → l.cachedIm = 500_000 → l.lockedMm = 200_000 →
        syncHdr h l 280_000 500_000 = h := by
      intro h l hc hlk hmm him hcm hci hll
      unfold syncHdr lockRebal
      rw [hc, hlk, hmm, him, hcm, hci, hll]
      cases h
      simp only at hc hlk hmm him ⊢
      subst hc hlk hmm him
      rfl
    exact hGen H0 L0 hHCap hHLk hHMm hHIm hLCmm hLCim hLLk
  have hL0Sy : syncLeg H0 L0 M0 1 nM0 nI0 = L0 := by
    rw [hSyMmEq, hSyImEq]
    have hGen : ∀ (h : PortfolioHeader) (l : Leg) (m : Market),
        h.capital = 0 → h.totalLockedMm = 200_000 → m.lastOracleSlot = 1 →
        l.cachedMm = 280_000 → l.cachedIm = 500_000 → l.lastRefreshSlot = 1 →
        l.bankruptMark = 0 → l.postOracle = 1 → l.lockedMm = 200_000 →
        syncLeg h l m 1 280_000 500_000 = l := by
      intro h l m hc hlk hmo hcm hci hlr hbm hpo hll
      unfold syncLeg lockRebal
      rw [hc, hlk, hmo, hll]
      cases l
      simp only [beq_self_eq_true, ↓reduceIte] at hcm hci hlr hbm hpo hll ⊢
      subst hcm hci hlr hbm hpo hll
      rfl
    exact hGen H0 L0 M0 hHCap hHLk hMLast hLCmm hLCim hLLr hLBm hLPo hLLk
  have cSet : Ctx S.slots.sPre sSet (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D0 M0 H0 L0 := by
    rw [hH0Sy, hL0Sy] at cSetRaw
    exact cSetRaw
  have hRoomSet : StackRoom sSet 900 :=
    ⟨(by
          have := hClkRoom.1
          have := hStSet.1
          omega), Nat.le_trans hStSet.2 hClkRoom.2⟩
  -- Stack-alloc `mktArr` + `freshCtx`, Mode-1 `nextCursor` on slots 6 & 7, and victim `checkAllLegsFreshLoop`
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  let sA1 := ({ sSet with stackSp := mktArr }).writeU64 (mktArr + 0) (S.slots.slotPtr 1)
  obtain ⟨sFc, hAlloc1, hBuildFc, hSpFc, hFcNat, hFcNe0, hStkMem, hFcPid, hFcArr, hFcNArr, hArr0⟩ :=
    liq_build_freshCtx S (by decide) ⟨Nat.le_trans (by decide) hRoomSet.1, hRoomSet.2⟩
  have hMktNat : mktArr.toNat = sSet.stackSp.toNat - 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h := UInt64.toNat_sub_of_le sSet.stackSp 8 (UInt64.le_iff_toNat_le.mpr (by
          have := hRoomSet.1
          omega))
    rw [h8] at h
    exact h
  have cFc : Ctx S.slots.sPre sFc (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D0 M0 H0 L0 := cSet.stackOnly f0 hStkMem
  have hFcDirty : MemStackOr S.slots.sPre sFc (S.slots.inDirtyDataSlots [0, 1, 2]) :=
    cFc.w.weaken hWallInDirty
  have hA1Dirty : MemStackOr S.slots.sPre sA1 (S.slots.inDirtyDataSlots [0, 1, 2]) := by
    have hW1 : MemStackOr sSet sA1 (fun _ => False) := by
      intro x hx
      have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
      have h0 : (mktArr + 0).toNat = mktArr.toNat := by rw [UInt64.add_zero]
      exact mem_writeU64_outside_span _ _ x _ (by
            have := hRoomSet.2
            have := STACK_MEM_HI.toNat_lt
            omega)
        fun hIn => by
          have h1 : (mktArr + 0).toNat ≤ x.toNat ∧ x.toNat < (mktArr + 0).toNat + 8 := hIn
          have := hMktNat
          have := hRoomSet.1
          have := hRoomSet.2
          omega
    exact (cSet.w.weaken hWallInDirty).trans_same (hW1.weaken fun _ h => False.elim h)
  have hNcA1 (j : Fin 9) (hj : j.val < 8) :
      AccountView.nextCursor (S.slots.slotPtr j.val) sA1 = .ok (S.slots.slotPtr (j.val + 1)) sA1 := by
    have hLen9 : m1Metas.length = 9 := rfl
    have hHdr := S.slots.hdr_unchanged_of_inDirtyDataSlots hA1Dirty (S.nonDup j)
    have hSpV := AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup j)
    have hDup : sA1.mem (S.slots.slotPtr j.val) = S.slots.sPre.mem (S.slots.slotPtr j.val) := by
      have h1 := (hHdr.readU8 hSpV (off := 0) (by decide)).symm
      simpa only [SvmState.readU8, UInt64.add_zero] using h1
    have hLenEq : sA1.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
      (hHdr.readU64 hSpV (off := ABI.accDataLenOffset) (by decide)).symm
    exact LinkedCpiAuto.nextCursor_of_hdr_agree hDup (fun _ => hLenEq)
      (S.slots.nextCursor_at (i := j.val) (by omega))
  have hHdr1 := S.slots.hdr_unchanged_of_inDirtyDataSlots hFcDirty (S.nonDup ⟨1, by decide⟩)
  have hIdle2Fc : ∀ j : Nat, 1 ≤ j → j < 8 →
      (Leg.read sFc (legPtrAt (S.slots.dataPtr 2) (UInt64.ofNat j))).active = 0 := by
    intro j hGe hLt
    have hLPre := ((portfolioLayout.readBytes_pre S.slots (i := ⟨2, by decide⟩)
      (S.nonDup ⟨2, by decide⟩) hFitP).2.1 j hLt).symm
    have hEq := cFc.other_leg pf (by decide) (by
          rw [u64_ofNat_small_nv j (by omega)]
          exact hLt)
      (by
        intro h0
        have h0N : (0 : UInt64).toNat = 0 := rfl
        have hJ := congrArg UInt64.toNat h0
        rw [u64_ofNat_small_nv j (by omega), h0N] at hJ
        omega)
    have hAct := hIdle2 ⟨j - 1, by omega⟩
    have hIdx : j - 1 + 1 = j := by omega
    rw [hIdx] at hAct
    have hEq2 : (Leg.read sFc (legPtrAt (S.slots.dataPtr 2) (UInt64.ofNat j))).active =
        (legAt (S.slots.acct ⟨2, by decide⟩).data j).active :=
      (congrArg Leg.active hEq).trans (congrArg Leg.active hLPre)
    rw [hEq2, hA2]
    exact hAct
  have hMktKeyFc : readPubkey sFc (AccountView.keyPtr (S.slots.slotPtr 1)) = L0.market := by
    have h1 := (hHdr1.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 1 (by decide)).key
    exact h1.trans hLMkt.symm
  have hMktOwnFc : readPubkey sFc (AccountView.ownerPtr (S.slots.slotPtr 1)) =
      readPubkey sFc S.slots.progIdPtr := by
    have h1 := (hHdr1.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accOwnerOffset) (by decide)).symm.trans ((S.facts 1 (by decide)).owned (by
            rw [hA1]
            rfl))
    exact h1.trans (liq_progId_eq_of_dirty S hFcDirty).symm
  have hMktLenFc : sFc.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
    have h1 := (hHdr1.readU64 (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accDataLenOffset) (by decide)).symm.trans (S.facts 1 (by decide)).dataLen
    rw [hA1, hSz1, UInt64.ofNat_toNat] at h1
    exact h1
  have hRoomFc : StackRoom sFc 800 :=
    ⟨(by
          have := hRoomSet.1
          rw [hSpFc]
          omega), (by
          have := hRoomSet.2
          rw [hSpFc]
          omega)⟩
  obtain ⟨sFr, hFreshRun, hStFr, hMemFr⟩ := liq_fresh_one_fwd S (by decide) (pSlot := ⟨2, by decide⟩) hFitP
    cFc.rm cFc.rl hIdle2Fc hFcPid hFcArr hFcNArr hFcNe0 hArr0
    hMktKeyFc hMktOwnFc hMktLenFc ⟨Nat.le_trans (by decide) hRoomFc.1, hRoomFc.2⟩
    ⟨hLAct, hLSide, hLLr, hLBm, hLPo, hLRaw, hLEntK.trans hMKL.symm, hLCmm, hLCim,
     hMMag, hMLast, hMOiL, hMRawL, hMMark, hMMm, hMIm, hMMin⟩
    (rl := false) (fun h => nomatch h)
  have cFr := cFc.stackOnly f0 hMemFr
  have hRoomFr : StackRoom sFr 760 :=
    ⟨(by
          have := hRoomFc.1
          have := hStFr.1
          omega), Nat.le_trans hStFr.2 hRoomFc.2⟩
  -- Fee = 50_000 deduction
  let lp2 := legPtrAt (S.slots.dataPtr 2) 0
  let sF1 := sFr.writeU64 (lp2 + Leg.lockedMmOff) 150_000
  have hRF1 := Leg.read_after_set_lockedMm lp2 150_000 sFr sF1 f0.vl rfl
  have cF1 := cFr.wL f0 (by decide) (by decide) (hRF1.1.trans (by rw [cFr.rl])) hRF1.2
  have hSubTotLk : (PortfolioHeader.sub_totalLockedMm (S.slots.dataPtr 2) 50_000) sF1 =
      .ok 150_000 (sF1.writeU64 (S.slots.dataPtr 2 + PortfolioHeader.totalLockedMmOff) 150_000) := by
    unfold PortfolioHeader.sub_totalLockedMm
    exact subU64At_exact (d := 50_000) (by
      change (PortfolioHeader.read sF1 (S.slots.dataPtr 2)).totalLockedMm = 200_000
      rw [cF1.rh, hHLk]) (by decide)
  let sF2 := sF1.writeU64 (S.slots.dataPtr 2 + PortfolioHeader.totalLockedMmOff) 150_000
  have hRF2 := PortfolioHeader.read_after_set_totalLockedMm (S.slots.dataPtr 2) 150_000 sF1 sF2 f0.vp rfl
  have cF2 := cF1.wH f0 (by decide) (by decide) (hRF2.1.trans (by rw [cF1.rh])) hRF2.2
  have hSubDCap : (Dex.sub_totalCapital (S.slots.dataPtr 0) 50_000) sF2 =
      .ok 750_000 (sF2.writeU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) 750_000) := by
    unfold Dex.sub_totalCapital
    exact subU64At_exact (d := 50_000) (by
      change (Dex.read sF2 (S.slots.dataPtr 0)).totalCapital = 800_000
      rw [cF2.rd, hDCap]) (by decide)
  let sF3 := sF2.writeU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) 750_000
  have hRF3 := Dex.read_after_set_totalCapital (S.slots.dataPtr 0) 750_000 sF2 sF3 f0.vd rfl
  have cF3 := cF2.wD f0 (by decide) (by decide) (hRF3.1.trans (by rw [cF2.rd])) hRF3.2
  have hSubVBal : (Dex.sub_vaultBalance (S.slots.dataPtr 0) 50_000) sF3 =
      .ok 950_000 (sF3.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 950_000) := by
    unfold Dex.sub_vaultBalance
    exact subU64At_exact (d := 50_000) (by
      change (Dex.read sF3 (S.slots.dataPtr 0)).vaultBalance = 1_000_000
      rw [cF3.rd, hDVBal]) (by decide)
  let sFee := sF3.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 950_000
  have hRF4 := Dex.read_after_set_vaultBalance (S.slots.dataPtr 0) 950_000 sF3 sFee f0.vd rfl
  have cFee := cF3.wD f0 (by decide) (by decide) (hRF4.1.trans (by rw [cF3.rd])) hRF4.2
  have hFeeDirty : MemStackOr S.slots.sPre sFee (S.slots.inDirtyDataSlots [0, 1, 2]) :=
    cFee.w.weaken hWallInDirty
  have hFeeDirtyFin : MemStackOr S.slots.sPre sFee
      (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) := hFeeDirty
  obtain ⟨_, sFc0, hAlloc2, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc1, hSt0, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc2, hSt1, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc3, hSt2, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc4, hSt3, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc5, hSt4, hPureFc⟩ := (bind_ok_iff ..).mp hBuildFc
  cases hPureFc
  have hFcPlain : PlainState sSet sFc := by
    have hP0 : PlainState sSet sA1 := PlainState.refl _
    have hP1 : PlainState sA1 sFc0 := PlainPres.alloc _ _ _ _ hAlloc2
    have hP2 : PlainState sFc0 sFc1 := PlainPres.store64 _ _ _ _ _ _ hSt0
    have hP3 : PlainState sFc1 sFc2 := PlainPres.store64 _ _ _ _ _ _ hSt1
    have hP4 : PlainState sFc2 sFc3 := PlainPres.store64 _ _ _ _ _ _ hSt2
    have hP5 : PlainState sFc3 sFc4 := PlainPres.store64 _ _ _ _ _ _ hSt3
    have hP6 : PlainState sFc4 sFc := PlainPres.store64 _ _ _ _ _ _ hSt4
    exact (((((hP0.trans hP1).trans hP2).trans hP3).trans hP4).trans hP5).trans hP6
  have hFeePlain : PlainState S.slots.sPre sFee :=
    (((hClkPlain.trans hSetPlain).trans hFcPlain).trans (checkAllLegsFreshLoop_plain hFreshRun)).trans
      (PlainState.refl _)
  -- SPL Token PDA Transfer (`50_000` from `vault` slot 5 to `liqTok` slot 3)
  have hI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl)
    (by
          rw [hA5, hA4, hA3]
          exact hSplR)
  have hJ := transferInputs_after S hI (by
        rw [hA5]
        rfl) (by
        rw [hA3]
        rfl) hFeePlain hFeeDirtyFin (by simp)
  have hSeedFee : readPubkey sFee (AccountView.keyPtr (S.slots.slotPtr 0)) = lDexK :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFeeDirty (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans (S.facts 0 (by decide)).key
  have hAuthFee : accKey sFee (S.slots.slotPtr 5) = lVaultK :=
    key_after S hFeeDirtyFin (i := ⟨5, by decide⟩) (by simp)
  have hCallerFee : sFee.callerProgramId = pubkeyToBytes lPid :=
    (congrArg SvmState.callerProgramId hFeePlain).trans
      (serializeTx_resets_runtime m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid).2.2.2.2
  have hRoomFee : StackRoom sFee 760 := hRoomFr
  obtain ⟨⟨⟩, sCpi, hCpiExec, _⟩ := ConstructiveAuto.tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ ⟨Nat.le_trans (by decide) hRoomFee.1, hRoomFee.2⟩
    ⟨(S.facts 0 (by decide)).keySpan.1, (S.facts 0 (by decide)).keySpan.2⟩
    (hCallerFee ▸ (rfl : (pubkeyToBytes lPid).length = 32))
    (by
      rw [hSeedFee, hCallerFee, hAuthFee]
      exact concreteTypedWorld.hVaultDerived)
    (hAuthFee.symm ▸ concreteTypedWorld.hVaultOff)
  have hCpiSigner : Percolator.Verify.AbstractToken2022VaultCpi.VaultSigner
      defaultCpiHandler concreteTypedWorld.progId
      S.slots.sPre.callerSlotPrivileges S.slots.sPre.callerSlotOrigDataLens sFee := by
    have hRt := serializeTx_resets_runtime m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid
    exact ⟨defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId,
      (congrArg SvmState.cpiHandler hFeePlain).trans hRt.2.2.1,
      hCallerFee,
      by rw [hFeePlain],
      by rw [hFeePlain],
      Nat.le_trans (by decide) hRoomFee.1, hRoomFee.2⟩
  obtain ⟨_, hSpCpi⟩ := xfer_frame (w := concreteTypedWorld) S.slots (by decide) (fun j _ => S.nonDup j)
    (Or.inl rfl) hFeeDirty hCpiSigner hCpiExec.run
  have hRoomCpi : StackRoom sCpi 280 := by
    have h448 : (448 : UInt64).toNat = 448 := rfl
    have hLe : (448 : UInt64).toNat ≤ sFee.stackSp.toNat := by
      have := hRoomFee.1
      omega
    have hEq : sCpi.stackSp.toNat = sFee.stackSp.toNat - 448 := by
      rw [hSpCpi, u64_sub_toNat hLe, h448]
    exact ⟨(by
          have := hRoomFee.1
          omega), (by
          have := hRoomFee.2
          omega)⟩
  have hSz5 : (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000).data.size = 165 := by decide +kernel
  have hSz3 : (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).data.size = 165 := by decide +kernel
  have hCpiIn35 : ∀ x, ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr 5) (S.slots.slotPtr 3) x →
      S.slots.inDirtyDataSlots [3, 5] x := by
    intro x hx
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have h5Sz : (S.slots.acct ⟨5, by decide⟩).data.size = 165 := by
      rw [hA5]
      exact hSz5
    have h3Sz : (S.slots.acct ⟨3, by decide⟩).data.size = 165 := by
      rw [hA3]
      exact hSz3
    rcases hx with h5 | h3
    · refine Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup ⟨5, by decide⟩) (by decide)
        (sz := 165) (by
              rw [h5Sz, h165]
              exact Nat.le_refl _) ?_
      have hI5 := (S.slots.slot_info (S.nonDup ⟨5, by decide⟩)).2.1
      rw [h5Sz] at hI5
      have hS5 : (S.slots.slotPtr 5).toNat + 88 + 165 < 2 ^ 64 := by
        change (S.slots.slotPtr 5).toNat + 88 + 165 + _ < 2 ^ 64 at hI5
        omega
      have hD5 := dataPtr_toNat_of_lt (a := S.slots.slotPtr 5) (by omega)
      change (S.slots.dataPtr 5).toNat = (S.slots.slotPtr 5).toNat + 88 at hD5
      have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 5) (b := 64) (by omega)
      change inSpan (S.slots.dataPtr 5 + 64) 8 x at h5
      have := h5.1
      have := h5.2
      show inSpan (S.slots.dataPtr 5) 165 x
      exact ⟨by omega, by omega⟩
    · refine Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup ⟨3, by decide⟩) (by decide)
        (sz := 165) (by
              rw [h3Sz, h165]
              exact Nat.le_refl _) ?_
      have hI3 := (S.slots.slot_info (S.nonDup ⟨3, by decide⟩)).2.1
      rw [h3Sz] at hI3
      have hS3 : (S.slots.slotPtr 3).toNat + 88 + 165 < 2 ^ 64 := by
        change (S.slots.slotPtr 3).toNat + 88 + 165 + _ < 2 ^ 64 at hI3
        omega
      have hD3 := dataPtr_toNat_of_lt (a := S.slots.slotPtr 3) (by omega)
      change (S.slots.dataPtr 3).toNat = (S.slots.slotPtr 3).toNat + 88 at hD3
      have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 3) (b := 64) (by omega)
      change inSpan (S.slots.dataPtr 3 + 64) 8 x at h3
      have := h3.1
      have := h3.2
      show inSpan (S.slots.dataPtr 3) 165 x
      exact ⟨by omega, by omega⟩
  have hCpiDirty : MemStackOr S.slots.sPre sCpi (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5]) :=
    (hFeeDirty.weaken fun _ ⟨j, hj, hIn⟩ => ⟨j, (by
          simp at hj ⊢
          omega), hIn⟩).trans_same
      (hCpiExec.mem.weaken fun x hx => by
        obtain ⟨j, hj, hIn⟩ := hCpiIn35 x hx
        exact ⟨j, (by
              simp at hj ⊢
              omega), hIn⟩)
  -- Show `[fc, fc + 48)` is preserved across `sFc → sFr → sFee → sCpi`
  have hFrF := (Percolator.Verify.PromiseCoreKernelFootprints.checkAllLegsFreshLoop_foot
    (S.slots.dataPtr 2) fc 1 0 false sFc sFr (by
          have := hRoomFc.1
          omega) hFreshRun).1
  have hFeeSpLeFc : sFee.stackSp.toNat ≤ fc.toNat := by
    have hSpFr : sFr.stackSp.toNat ≤ sFc.stackSp.toNat := hFrF.spLe
    change sFr.stackSp.toNat ≤ fc.toNat
    rw [hSpFc] at hSpFr
    exact hSpFr
  have hCpiSpLeFc : sCpi.stackSp.toNat ≤ fc.toNat := by
    have h448 : (448 : UInt64).toNat = 448 := rfl
    have hLe : (448 : UInt64).toNat ≤ sFee.stackSp.toNat := by
      have := hRoomFee.1
      omega
    have hEq : sCpi.stackSp.toNat = sFee.stackSp.toNat - 448 := by
      rw [hSpCpi, u64_sub_toNat hLe, h448]
    omega
  have hCpiStkPres : ∀ x : Ptr, sFee.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat →
      sCpi.mem x = sFee.mem x := by
    have hInfo6 := S.slots.slot_info (S.nonDup ⟨6, by decide⟩)
    have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by decide⟩)
    have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by decide⟩)
    have hTokKeyFee : accKey sFee (S.slots.slotPtr 6) = splTokenProgId :=
      key_after S hFeeDirtyFin (i := ⟨6, by decide⟩) (by simp)
    have hLen5Fee : sFee.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = 165 := by
      have h1 := ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFeeDirty (S.nonDup ⟨5, by decide⟩)).readU64
        (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨5, by decide⟩))
        (off := ABI.accDataLenOffset) (by decide)).symm.trans (S.facts 5 (by decide)).dataLen
      rw [hA5, hSz5] at h1
      exact h1
    have hLen3Fee : sFee.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
      have h1 := ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFeeDirty (S.nonDup ⟨3, by decide⟩)).readU64
        (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨3, by decide⟩))
        (off := ABI.accDataLenOffset) (by decide)).symm.trans (S.facts 3 (by decide)).dataLen
      rw [hA3, hSz3] at h1
      exact h1
    have h5Sz : (S.slots.acct ⟨5, by decide⟩).data.size = 165 := by
      rw [hA5]
      exact hSz5
    have h3Sz : (S.slots.acct ⟨3, by decide⟩).data.size = 165 := by
      rw [hA3]
      exact hSz3
    have hI5 := hInfo5.2.1
    rw [h5Sz] at hI5
    have hI3 := hInfo3.2.1
    rw [h3Sz] at hI3
    have h165 : (165 : UInt64).toNat = 165 := rfl
    exact cpi_stack_above_sp hCpiSigner.1 hCpiSigner.2.1
      (Nat.le_trans (by decide) hRoomFee.1) hRoomFee.2
      hInfo6.1 (by omega) hTokKeyFee
      ⟨hInfo5.1, (by
            rw [hLen5Fee, h165]
            omega)⟩
      ⟨hInfo3.1, (by
            rw [hLen3Fee, h165]
            omega)⟩
      hCpiExec.run
  have hFcMemCpi : ∀ x : Ptr, fc.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → sCpi.mem x = sFc.mem x := by
    intro x hLo hHi
    have h1 : sFr.mem x = sFc.mem x := hFrF.mem x (not_or.mpr ⟨Nat.not_lt.mpr (by
          rw [hSpFc]
          exact hLo), id⟩)
    have hOutAcc (a v : UInt64) (st : SvmState) (ha : STACK_MEM_HI.toNat ≤ a.toNat) (hNW : a.toNat + 8 ≤ 2 ^ 64) :
        (st.writeU64 a v).mem x = st.mem x :=
      mem_writeU64_outside_span st a x v hNW fun hIn => by
        have := hIn.1
        omega
    have h2 : sFee.mem x = sFr.mem x := by
      have hL1 : STACK_MEM_HI.toNat ≤ lp2.toNat := f0.vl.1
      have hL2 : lp2.toNat + Leg.size.toNat < 2 ^ 64 := f0.vl.2
      have hP1 := f0.vp.1
      have hP2 := f0.vp.2
      have hD1 := f0.vd.1
      have hD2 := f0.vd.2
      have hOffL : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat := by decide
      have hOffP : PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ PortfolioHeader.size.toNat := by decide
      have hOffC : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
      have hOffV : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
      have hA_L := u64_add_toNat_noWrap (a := lp2) (b := Leg.lockedMmOff) (by omega)
      have hA_P := u64_add_toNat_noWrap (a := S.slots.dataPtr 2) (b := PortfolioHeader.totalLockedMmOff) (by omega)
      have hA_C := u64_add_toNat_noWrap (a := S.slots.dataPtr 0) (b := Dex.totalCapitalOff) (by omega)
      have hA_V := u64_add_toNat_noWrap (a := S.slots.dataPtr 0) (b := Dex.vaultBalanceOff) (by omega)
      dsimp only [sFee, sF3, sF2, sF1]
      rw [hOutAcc _ _ _ (by omega) (by omega), hOutAcc _ _ _ (by omega) (by omega),
        hOutAcc _ _ _ (by omega) (by omega), hOutAcc _ _ _ (by omega) (by omega)]
    have h3 : sCpi.mem x = sFee.mem x := hCpiStkPres x (Nat.le_trans hFeeSpLeFc hLo) hHi
    rw [h3, h2, h1]
  have hFcN : fc.toNat = sSet.stackSp.toNat - 48 := hFcNat
  have hFcRdCpi (off : UInt64) (hoff : off.toNat + 8 ≤ 48) :
      sCpi.readU64 (fc + off) = sFc.readU64 (fc + off) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (fc + off).toNat = fc.toNat + off.toNat :=
      u64_add_toNat_noWrap (by
            have := hRoomSet.1
            have := hRoomSet.2
            have := STACK_MEM_HI.toNat_lt
            omega)
    exact readU64_eq_of_memEqRange
      (by
            have := hRoomSet.1
            have := hRoomSet.2
            have := STACK_MEM_HI.toNat_lt
            omega)
      fun x hx => hFcMemCpi x (by
            have := hx.1
            omega)
        (by
              have := hx.2
              have := hRoomSet.1
              have := hRoomSet.2
              omega)
  have hMktArrCpi : sCpi.readU64 (mktArr + 0) = sFc.readU64 (mktArr + 0) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h0 : (mktArr + 0).toNat = mktArr.toNat := by rw [UInt64.add_zero]
    exact readU64_eq_of_memEqRange
      (by
            have := hMktNat
            have := hRoomSet.1
            have := hRoomSet.2
            have := STACK_MEM_HI.toNat_lt
            omega)
      fun x hx => hFcMemCpi x (by
            have := hx.1
            have := hMktNat
            have := hRoomSet.1
            omega)
        (by
              have := hx.2
              have := hMktNat
              have := hRoomSet.1
              have := hRoomSet.2
              omega)
  -- Post-CPI struct reads for slots 0, 1, 2
  have hCpiOut (k : Fin 9) (hk : k.val ∉ [3, 5]) {sz : UInt64} (hFit : sz.toNat ≤ (S.slots.acct k).data.size) :
      ∀ x, inSpan (S.slots.dataPtr k.val) sz x → sCpi.mem x = sFee.mem x := by
    have hFr35 : MemStackOr sFee sCpi (S.slots.inDirtySlots [3, 5]) :=
      hCpiExec.mem.weaken fun x hx => S.slots.inDirtyDataSlots_sub_inDirtySlots (hCpiIn35 x hx)
    have hUnch := S.slots.slot_unchanged_of_memStackOr hFr35 (S.nonDup k) hk
    intro x hx
    have hInfo := S.slots.slot_info (S.nonDup k)
    have hDNat := dataPtr_toNat_of_lt (a := S.slots.slotPtr k.val) (by omega)
    have h88 : (UInt64.ofNat (88 + (S.slots.acct k).data.size)).toNat = 88 + (S.slots.acct k).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDpt : S.slots.dataPtr k.val = AccountView.dataPtr (S.slots.slotPtr k.val) := rfl
    rw [hDpt] at hx
    exact (hUnch.1 x ⟨(by
          have := hx.1
          omega), (by
          have := hx.2
          omega)⟩).symm
  have hDFeeEq : ∀ d : Dex,
      ({ ({ d with totalCapital := 750_000 }) with vaultBalance := 950_000 }) =
      { d with totalCapital := 750_000, vaultBalance := 950_000 } := fun d => by
    cases d
    rfl
  have hRdD_Cpi : Dex.read sCpi (S.slots.dataPtr 0) = { D0 with totalCapital := 750_000, vaultBalance := 950_000 } := by
    have h1 : Dex.read sCpi (S.slots.dataPtr 0) = Dex.read sFee (S.slots.dataPtr 0) :=
      Dex.read_eq_of_mem_agree pf.vd fun x hx => (hCpiOut ⟨0, by decide⟩ (by decide) hFitD x hx).symm
    have h2 : Dex.read sFee (S.slots.dataPtr 0) =
        { ({ D0 with totalCapital := 750_000 }) with vaultBalance := 950_000 } := cFee.rd
    exact h1.trans (h2.trans (hDFeeEq D0))
  have hRdM_Cpi : Market.read sCpi (S.slots.dataPtr 1) = M0 := by
    have h1 : Market.read sCpi (S.slots.dataPtr 1) = Market.read sFee (S.slots.dataPtr 1) :=
      Market.read_eq_of_mem_agree pf.vm fun x hx => (hCpiOut ⟨1, by decide⟩ (by decide) hFitM x hx).symm
    exact h1.trans cFee.rm
  have hRdH_Cpi : PortfolioHeader.read sCpi (S.slots.dataPtr 2) = { H0 with totalLockedMm := 150_000 } := by
    have h1 : PortfolioHeader.read sCpi (S.slots.dataPtr 2) = PortfolioHeader.read sFee (S.slots.dataPtr 2) :=
      PortfolioHeader.read_eq_of_mem_agree f0.vp fun x hx =>
        (hCpiOut ⟨2, by decide⟩ (by decide) (Nat.le_trans (by decide) hFitP) x hx).symm
    exact h1.trans cFee.rh
  have hRdL_Cpi : Leg.read sCpi (legPtrAt (S.slots.dataPtr 2) 0) = { L0 with lockedMm := 150_000 } := by
    have h1 : Leg.read sCpi (legPtrAt (S.slots.dataPtr 2) 0) = Leg.read sFee (legPtrAt (S.slots.dataPtr 2) 0) :=
      Leg.read_eq_of_mem_agree f0.vl fun x hx =>
        (hCpiOut ⟨2, by decide⟩ (by decide) hFitP x
          (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide) ((legLayout_ptr _ 0).symm ▸ hx))).symm
    exact h1.trans cFee.rl
  -- Stitch `dispatch` through `tokenTransferCheckedSigned`
  have hGCap : PortfolioHeader.get_capital (AccountView.dataPtr (S.slots.slotPtr 2)) sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet (S.slots.dataPtr 2)).capital sSet = _
    rw [cSet.rh, hHCap]
  have hGLk : Leg.get_lockedMm (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sSet = .ok 200_000 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (S.slots.dataPtr 2) 0)).lockedMm sSet = _
    rw [cSet.rl, hLLk]
  have hGMm : Leg.get_cachedMm (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sSet = .ok 280_000 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (S.slots.dataPtr 2) 0)).cachedMm sSet = _
    rw [cSet.rl, hLCmm]
  have hGPnl : Leg.get_posPnl (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (S.slots.dataPtr 2) 0)).posPnl sSet = _
    rw [cSet.rl, hLPnl]
  have hMkP : Market.get_markPrice (AccountView.dataPtr (S.slots.slotPtr 1)) sFr = .ok 1_000_000 sFr := by
    change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).markPrice sFr = _
    rw [cFr.rm, hMMark]
  have hSideEff : Kernels.sideEffQty (AccountView.dataPtr (S.slots.slotPtr 1)) SIDE_LONG 1_000_000 sFr =
      .ok 1_000_000 sFr := by
    unfold Kernels.sideEffQty effQtyCeil
    have hOi : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.oiLongOff sFr = .ok 2_000_000 sFr := by
      change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).oiLong sFr = _
      rw [cFr.rm, hMOiL]
    have hRw : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.rawBasisLongOff sFr = .ok 2_000_000 sFr := by
      change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).rawBasisLong sFr = _
      rw [cFr.rm, hMRawL]
    rw [ite_eq_left (by decide), bind_ok_nv hOi, ite_eq_left (by decide), bind_ok_nv hRw,
      ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have hFeeBps : Market.get_liqFeeBps (AccountView.dataPtr (S.slots.slotPtr 1)) sFr = .ok 500 sFr := by
    change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).liqFeeBps sFr = _
    rw [cFr.rm, hMLiqFee]
  have hGetDec : Dex.get_decimals (AccountView.dataPtr (S.slots.slotPtr 0)) sFee = .ok 6 sFee := by
    have hRd : Dex.read sFee (S.slots.dataPtr 0) =
        { ({ D0 with totalCapital := 750_000 }) with vaultBalance := 950_000 } := cFee.rd
    have hDecEq : ∀ d : Dex, ({ ({ d with totalCapital := 750_000 }) with vaultBalance := 950_000 }).decimals =
        d.decimals := fun _ => rfl
    have hD : (Dex.read sFee (S.slots.dataPtr 0)).decimals = 6 :=
      ((congrArg Dex.decimals hRd).trans (hDecEq D0)).trans hDDec
    revert hD
    generalize sFee = st
    intro hD
    exact congrArg (fun x => SvmStep.ok x st) hD
  have hGetBump : Dex.get_vaultBump (AccountView.dataPtr (S.slots.slotPtr 0)) sFee = .ok 255 sFee := by
    have hRd : Dex.read sFee (S.slots.dataPtr 0) =
        { ({ D0 with totalCapital := 750_000 }) with vaultBalance := 950_000 } := cFee.rd
    have hBumpEq : ∀ d : Dex, ({ ({ d with totalCapital := 750_000 }) with vaultBalance := 950_000 }).vaultBump =
        d.vaultBump := fun _ => rfl
    have hB : (Dex.read sFee (S.slots.dataPtr 0)).vaultBump = 255 :=
      ((congrArg Dex.vaultBump hRd).trans (hBumpEq D0)).trans hDBump
    revert hB
    generalize sFee = st
    intro hB
    exact congrArg (fun x => SvmStep.ok x st) hB
  have hSetOk' : settleAndRefreshLeg (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.dataPtr (S.slots.slotPtr 2)) 0 1
      ((1 : UInt8) == 0) sClk = .ok 0 sSet := hSetOk
  have hFreshRun' : checkAllLegsFreshLoop (AccountView.dataPtr (S.slots.slotPtr 2)) fc 1 0 false sFc =
      .ok () sFr := hFreshRun
  have hSetLk' : Leg.set_lockedMm (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) 150_000 sFr =
      .ok () sF1 := rfl
  have hSubTotLk' : (PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr (S.slots.slotPtr 2)) 50_000) sF1 =
      .ok 150_000 sF2 := hSubTotLk
  have hSubDCap' : (Dex.sub_totalCapital (AccountView.dataPtr (S.slots.slotPtr 0)) 50_000) sF2 =
      .ok 750_000 sF3 := hSubDCap
  have hSubVBal' : (Dex.sub_vaultBalance (AccountView.dataPtr (S.slots.slotPtr 0)) 50_000) sF3 =
      .ok 950_000 sFee := hSubVBal
  have hPreGoal := hPre (fun dex mkt pfl liqTok mint vaultPda tokProg progId n mode reqQty
      curSlot mid slotIdx side rawB => do
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    let lp := legPtrAt fData slotIdx
    let shortfall ← settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
    let freeCap ← PortfolioHeader.get_capital fData
    let legLock ← Leg.get_lockedMm lp
    let legMm ← Leg.get_cachedMm lp
    let posPnl ← Leg.get_posPnl lp
    let rawClose :=
      if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB
      then rawB else reqQty
    let remRaw := rawB - rawClose
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let (trailStart, trailCnt) ← if mode == 1 then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg
        let loTmp ← AccountView.nextCursor lpTmp
        let tc := if n > 9 then n - 9 else 0
        let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
        pure (ts, tc)
      else do
        let tc := if n > 7 then n - 7 else 0
        let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
        pure (ts, tc)
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0 progId
    storeU64 freshCtx 8 mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 trailStart
    storeU64 freshCtx 32 trailCnt
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false
    let availCap ← checkedAdd64 freeCap legLock
    let eq ← checkedAdd64 availCap posPnl
    SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
    SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
    let markP ← Market.get_markPrice mData
    let closeEff ← Kernels.sideEffQty mData side rawClose
    let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
    let maxFee ← Math.mulDiv64 notional (← Market.get_liqFeeBps mData) BPS_DEN
    let liqFee := if maxFee < availCap then maxFee else availCap
    if remRaw > 0 then
      let minMm ← Market.get_minMm mData
      let mmBps ← Market.get_mmBps mData
      let isLong := side == SIDE_LONG
      let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
      let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
      let remEff ← effQtyCeil remRaw oiSide rawSide
      let remCap ← legCloseCap remRaw oiSide rawSide
      let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
      let postAvail := availCap - liqFee
      let postEq ← checkedAdd64 postAvail posPnl
      SolanaM.require
        (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
        PErr.invalidParams
    if liqFee > 0 then
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      if feeFree > 0 then
        PortfolioHeader.set_capital fData (freeCap - feeFree)
      if feeLock > 0 then
        Leg.set_lockedMm lp (legLock - feeLock)
        let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
      let _ ← Dex.sub_totalCapital dData liqFee
      let _ ← Dex.sub_vaultBalance dData liqFee
      let dec ← Dex.get_decimals dData
      let bump ← Dex.get_vaultBump dData
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump
    if mode == 1 then
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor tokProg
      let liqOwner ← AccountView.nextCursor liqPfl
      requireNonDup liqPfl PErr.aliasedAccounts
      requireNonDup liqOwner PErr.aliasedAccounts
      requireSigner liqOwner
      requireWritable liqPfl
      requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
      let lData := AccountView.dataPtr liqPfl
      PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
      let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
      let liqLp := legPtrAt lData liqSlot
      let liqSide ← Leg.get_side liqLp
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
      creditLegRaw mData lData liqSlot side rawClose curSlot
      requirePortfolioIm lData freshCtx curSlot
    else
      if (← Market.get_status mData) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else
        let oiL ← Market.get_oiLong mData
        let oiS ← Market.get_oiShort mData
        let rL ← Market.get_rawBasisLong mData
        let rS ← Market.get_rawBasisShort mData
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
        let eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        let remOi := minOi - eff
        let sameSideRem := if side == SIDE_LONG then rL' else rS'
        let belowFloor :=
          (eff == minOi && sameSideRem > 0) ||
          (eff < minOi &&
           ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
            (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
        if belowFloor then
          Market.set_status mData STATUS_WINDDOWN
          if side == SIDE_LONG then
            closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
          else
            closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
        else
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          Market.set_oiLong mData oiL'
          Market.set_oiShort mData oiS'
          Market.set_rawBasisLong mData rL'
          Market.set_rawBasisShort mData rS'
          Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
          Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
    debitLegRaw mData fData slotIdx rawClose curSlot
    freeLegIfEmpty fData slotIdx)
  refine ⟨sCpi, fc, mktArr, ?_, hCpiDirty, hRoomCpi, hCpiSpLeFc,
    (by
          have := hFcN
          have := hRoomSet.1
          have := hRoomSet.2
          omega),
    (by
          have := hFcN
          have := hMktNat
          have := hRoomSet.1
          omega), hFcNe0,
    (hFcRdCpi FreshCtx.progIdOff (by decide)).trans hFcPid,
    (hFcRdCpi FreshCtx.mktArrOff (by decide)).trans hFcArr,
    (hFcRdCpi FreshCtx.nArrOff (by decide)).trans hFcNArr,
    hMktArrCpi.trans hArr0, hRdD_Cpi, hRdM_Cpi, hRdH_Cpi, hRdL_Cpi⟩
  rw [hDisp]
  change handleLiquidate ACC_MEM_LO S.slots.sPre = m1TailProg S fc sCpi
  unfold handleLiquidate
  rw [hPreGoal]
  dsimp only
  rw [bind_ok_nv hSetOk', bind_ok_nv hGCap, bind_ok_nv hGLk, bind_ok_nv hGMm, bind_ok_nv hGPnl,
    bind_ok_nv hAlloc1, bind_ok_nv (rfl : storeU64 mktArr 0 (S.slots.slotPtr 1) _ = .ok () sA1),
    ite_eq_left (by decide),
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv (hNcA1 ⟨6, by decide⟩ (by decide)),
    bind_ok_nv (hNcA1 ⟨7, by decide⟩ (by decide)),
    ite_eq_right (by decide),
    bind_ok_nv (rfl : (pure 0 : SolanaM Ptr) sA1 = .ok 0 sA1),
    ite_eq_right (by decide),
    bind_ok_nv (rfl : (pure (0, 0) : SolanaM (Ptr × UInt64)) sA1 = .ok (0, 0) sA1)]
  dsimp only
  rw [bind_ok_nv hAlloc2, bind_ok_nv hSt0, bind_ok_nv hSt1, bind_ok_nv hSt2,
    bind_ok_nv hSt3, bind_ok_nv hSt4, bind_ok_nv hFreshRun',
    bind_ok_nv (checkedAdd64_succeeds 0 200_000 sFr (by decide)),
    show ((0 : UInt64) + 200_000) = 200_000 from rfl,
    bind_ok_nv (checkedAdd64_succeeds 200_000 0 sFr (by decide)),
    show ((200_000 : UInt64) + 0) = 200_000 from rfl,
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv hMkP]
  simp only [show (decide ((0 : UInt64) > 0) || (0 : UInt64) == 0 && (200_000 : UInt64) == 0 ||
      (0 : UInt64) == 0 || decide ((0 : UInt64) ≥ 1_000_000)) = true from by decide, ↓reduceIte]
  rw [bind_ok_nv hSideEff, bind_ok_nv (mulDiv64Ceil_1m_1m_ok sFr),
    bind_ok_nv hFeeBps, bind_ok_nv (mulDiv64_1m_500_ok sFr),
    ite_eq_right (by decide),
    show (if (50_000 : UInt64) < 200_000 then (50_000 : UInt64) else 200_000) = 50_000 from by decide,
    ite_eq_left (by decide),
    show (if (50_000 : UInt64) < 0 then (50_000 : UInt64) else 0) = 0 from by decide,
    show ((50_000 : UInt64) - 0) = 50_000 from rfl,
    ite_eq_right (by decide), ite_eq_left (by decide),
    show ((200_000 : UInt64) - 50_000) = 150_000 from rfl,
    bind_ok_nv hSetLk',
    bind_ok_nv hSubTotLk', bind_ok_nv hSubDCap', bind_ok_nv hSubVBal',
    bind_ok_nv hGetDec, bind_ok_nv hGetBump,
    bind_ok_nv hCpiExec.run,
    ite_eq_left (by decide)]
  rfl

end Percolator.Core.Proofs
