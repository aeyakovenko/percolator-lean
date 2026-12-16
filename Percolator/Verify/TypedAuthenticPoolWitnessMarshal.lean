import Percolator.Verify.TypedAuthenticPoolWitnessSpecs

/-!
Executes the concrete 7-account `.committed`-mode Core CPI (`sysInvokeSignedC = .ok 0 sAfter`)
under `AuthenticCpi` and delivers compiled `InsuranceModule.dispatch ACC_MEM_LO witInitState =
.ok () post` with all 5 post-memory balances (`4100`, `4100`, `900`, `600`, `600`) and dataLens.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessMarshal

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAuthenticPoolWitnessPre Percolator.Verify.TypedAuthenticPoolWitnessWrites
open Percolator.Verify.TypedAuthenticPoolWitnessCpi Percolator.Verify.TypedAuthenticPoolWitnessPriv
open Percolator.Verify.TypedAuthenticPoolWitnessSpecs
open ConstructiveAuto TxForward SymExec FrameAuto

theorem wit_dispatch_ok :
    ∃ post : SvmState,
      InsuranceModule.dispatch ACC_MEM_LO witInitState = .ok () post ∧
      post.readU64 (dataPtr (witA 3) + Dex.vaultBalanceOff) = 4100 ∧
      post.readU64 (dataPtr (witA 7) + 64) = 4100 ∧
      post.readU64 (dataPtr (witA 5) + 64) = 900 ∧
      post.readU64 (dataPtr (witA 4) + Market.insuranceOff) = 600 ∧
      post.readU64 (dataPtr (witA 0) + InsPoolOff.totalShares) = 600 ∧
      post.readU64 (witA 3 + ABI.accDataLenOffset) = 136 ∧
      post.readU64 (witA 7 + ABI.accDataLenOffset) = 165 ∧
      post.readU64 (witA 5 + ABI.accDataLenOffset) = 165 ∧
      post.readU64 (witA 4 + ABI.accDataLenOffset) = 464 ∧
      post.readU64 (witA 0 + ABI.accDataLenOffset) = 168 := by
  obtain ⟨sW, sPre, hPreProg, hMW, hMPre, hTotPre, hWire, hHdr, hBr,
      hBl, hTx, hCpi, hLk, hPid, hPrv⟩ := wit_preProg_ok
  have hInvEq := witInv_eq_of_pre hMW hWire hHdr hTx hPid hPrv
  obtain ⟨hRes, hPriv, hWAll, _⟩ := wit_resolve_priv_wr hMPre hWire hInvEq
  obtain ⟨hSpecs, _⟩ := wit_callee_specs hMPre hWire hInvEq
  have hMarshal := wit_marshal_eq hMPre hWire hBr hInvEq
  obtain ⟨u, hCoreDisp, hVlt, _, hIns, hSrc, hDst, hUMem, hDiff⟩ := witCore_dispatch_ok
  have hProgPk : memReadPubkey sPre.mem (witA 9).keyPtr = concreteTypedWorld.progId :=
    (mem_ge_readPubkey hMPre (witA 9).keyPtr (by decide) (by decide)).trans (by decide)
  have hProg : isProgInv concreteTypedWorld.progId sPre.mem witInv :=
    (isProgInv_iff_readPubkey concreteTypedWorld.progId sPre witInv).mpr hProgPk
  have hHandler : witCpi sPre.mem witInv = (0, commitCpiCalleeWritable sPre.mem witInv u) :=
    calleeLinkedCpiHandler_callee_succeeds concreteTypedWorld.progId
      (calleeEntryOfProgram Core.dispatch) defaultCpiHandler sPre.mem witInv witCoreCs u
      hProg hPriv hMarshal
      ((calleeEntryOfProgram_ok0_iff Core.dispatch witCoreCs u).mpr hCoreDisp) hDiff
  let prop := commitCpiCalleeWritable sPre.mem witInv u
  have hUKeep (p : Ptr) (v : UInt64) (hOff : witCoreOff p 8 = true)
      (hB : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + 8 < 2 ^ 64) (hv : witCoreCs.readU64 p = v) :
      u.readU64 p = v := (hUMem.readU64_disjoint hB (witCore_av hOff)).trans hv
  have hUL0 := hUKeep (witCoreA 0 + ABI.accDataLenOffset) 136 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hUL1 := hUKeep (witCoreA 1 + ABI.accDataLenOffset) 464 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hUL3 := hUKeep (witCoreA 3 + ABI.accDataLenOffset) 165 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hUL5 := hUKeep (witCoreA 5 + ABI.accDataLenOffset) 165 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hNd7 : ∀ i : Fin 7, (witCoreSpecs[i.val]'i.isLt).isDup = false := by decide
  obtain ⟨hR0, hR1, hR3, hR5, hOut⟩ := cpi7_writeback_summary (origMem := sPre.mem) (inv := witInv)
    (cs' := u) (cs2' := u) (cSpecs := witCoreSpecs) rfl hRes rfl hSpecs rfl hNd7 hWAll (by decide)
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨⟨hUL0, by decide⟩, ⟨hUL1, by decide⟩, ⟨hUL3, by decide⟩, ⟨hUL5, by decide⟩⟩
  have hMode : cpiModeOf sPre witInv = .committed := by
    unfold cpiModeOf
    rw [hLk]
    have hBy : memReadBytes sPre.mem witInv.progKeyPtr 32 =
        pubkeyToBytes concreteTypedWorld.progId := by
      rw [← hProgPk]
      exact memReadBytes_32_eq_pubkeyToBytes sPre witInv.progKeyPtr
    simp [hBy]
  have hLamPre (j : Nat) (hLj : (witA 2).toNat ≤ (witA j + ABI.accLamportsOffset).toNat)
      (hHj : (witA j + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
      (hModL : memReadU64 witModMem (witA j + ABI.accLamportsOffset) = 1000) :
      memReadU64 sPre.mem (witA j + ABI.accLamportsOffset) = 1000 :=
    (mem_ge_readU64 hMPre _ hLj hHj).trans hModL
  have hLP3 := hLamPre 3 (by decide) (by decide) (by decide)
  have hLP4 := hLamPre 4 (by decide) (by decide) (by decide)
  have hLP5 := hLamPre 5 (by decide) (by decide) (by decide)
  have hLP7 := hLamPre 7 (by decide) (by decide) (by decide)
  have hLam3 : memReadU64 prop (witA 3 + ABI.accLamportsOffset) = 1000 :=
    hR0.2.1.trans (hUKeep _ 1000 (by decide) ⟨by decide, by decide⟩ (by decide))
  have hLam4 : memReadU64 prop (witA 4 + ABI.accLamportsOffset) = 1000 :=
    hR1.2.1.trans (hUKeep _ 1000 (by decide) ⟨by decide, by decide⟩ (by decide))
  have hLam5 : memReadU64 prop (witA 5 + ABI.accLamportsOffset) = 1000 :=
    hR3.2.1.trans (hUKeep _ 1000 (by decide) ⟨by decide, by decide⟩ (by decide))
  have hLam7 : memReadU64 prop (witA 7 + ABI.accLamportsOffset) = 1000 :=
    hR5.2.1.trans (hUKeep _ 1000 (by decide) ⟨by decide, by decide⟩ (by decide))
  have hOwnOk (j i : Nat) (hLo : (witA 2).toNat ≤ (ownerPtr (witA j)).toNat)
      (hHi : (ownerPtr (witA j)).toNat + 32 ≤ 2 ^ 64)
      (hRp : ∀ d, d < 32 → prop (ownerPtr (witA j) + UInt64.ofNat d) =
        u.mem (witCoreA i + ABI.accOwnerOffset + UInt64.ofNat d))
      (hCOff : witCoreOff (witCoreA i + ABI.accOwnerOffset) 32 = true)
      (hCB : STACK_MEM_HI.toNat ≤ (witCoreA i + ABI.accOwnerOffset).toNat ∧
        (witCoreA i + ABI.accOwnerOffset).toNat + 32 < 2 ^ 64)
      (hEq : ∀ d : Fin 32, witCoreMem (witCoreA i + ABI.accOwnerOffset + UInt64.ofNat d.val) =
        witModMem (ownerPtr (witA j) + UInt64.ofNat d.val)) :
      memEq32Across prop sPre.mem (ownerPtr (witA j)) (ownerPtr (witA j)) = true :=
    eq32Across_of_bytes fun d hd => by
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hA1 : (witCoreA i + ABI.accOwnerOffset + UInt64.ofNat d).toNat =
          (witCoreA i + ABI.accOwnerOffset).toNat + d := u64_add_ofNat_toNat_noWrap (by omega)
      have hA2 : (ownerPtr (witA j) + UInt64.ofNat d).toNat = (ownerPtr (witA j)).toNat + d :=
        u64_add_ofNat_toNat_noWrap (by omega)
      have hU : u.mem (witCoreA i + ABI.accOwnerOffset + UInt64.ofNat d) =
          witCoreMem (witCoreA i + ABI.accOwnerOffset + UInt64.ofNat d) :=
        hUMem _ fun hBad => by
          rcases hBad with hSt | hW
          · omega
          · exact witCore_av hCOff _ ⟨by omega, by omega⟩ hW
      have hM2 := mem_ge_witA2 hMPre (ownerPtr (witA j) + UInt64.ofNat d) (by omega)
      exact (hRp d hd).trans (hU.trans ((hEq ⟨d, hd⟩).trans hM2.symm))
  have hOwn3 := hOwnOk 3 0 (by decide) (by decide) hR0.1 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hOwn4 := hOwnOk 4 1 (by decide) (by decide) hR1.1 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hOwn5 := hOwnOk 5 3 (by decide) (by decide) hR3.1 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hOwn7 := hOwnOk 7 5 (by decide) (by decide) hR5.1 (by decide) ⟨by decide, by decide⟩ (by decide)
  have hInfos : witInv.infos = witInvInfos := rfl
  have hCmtOk : cpiCommittedWritebackOk sPre.mem prop witInv = true := by
    unfold cpiCommittedWritebackOk
    rw [hInfos]
    dsimp only [witInvInfos, cpiLamportsSumDedup, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil]
    simp only [hWAll.1, hWAll.2.1, hWAll.2.2.1, hWAll.2.2.2.1, hWAll.2.2.2.2.1,
      hWAll.2.2.2.2.2.1, hWAll.2.2.2.2.2.2]
    dsimp only [mkInfo]
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
      Bool.or_false, ↓reduceIte, hLP3, hLP4, hLP5, hLP7, hLam3, hLam4, hLam5, hLam7,
      hOwn3, hOwn4, hOwn5, hOwn7, Bool.true_or, Bool.or_true, Bool.and_true]
    decide
  have hLen0I : memReadU64 prop (witInfos + 16) = 136 := (u64_of_bytes hR0.2.2.2.1).trans hUL0
  have hLen0S : memReadU64 prop (witA 3 + ABI.accLamportsOffset + 8) = 136 :=
    (u64_of_bytes hR0.2.2.1).trans hUL0
  have hLen1I : memReadU64 prop (witInfos + 56 + 16) = 464 := (u64_of_bytes hR1.2.2.2.1).trans hUL1
  have hLen1S : memReadU64 prop (witA 4 + ABI.accLamportsOffset + 8) = 464 :=
    (u64_of_bytes hR1.2.2.1).trans hUL1
  have hLen3I : memReadU64 prop (witInfos + 56 + 56 + 56 + 16) = 165 :=
    (u64_of_bytes hR3.2.2.2.1).trans hUL3
  have hLen3S : memReadU64 prop (witA 5 + ABI.accLamportsOffset + 8) = 165 :=
    (u64_of_bytes hR3.2.2.1).trans hUL3
  have hLen5I : memReadU64 prop (witInfos + 56 + 56 + 56 + 56 + 56 + 16) = 165 :=
    (u64_of_bytes hR5.2.2.2.1).trans hUL5
  have hLen5S : memReadU64 prop (witA 7 + ABI.accLamportsOffset + 8) = 165 :=
    (u64_of_bytes hR5.2.2.1).trans hUL5
  have hOLen0 : memReadU64 sPre.mem (witA 3 + ABI.accLamportsOffset + 8) = 136 :=
    (mem_ge_readU64 hMPre _ (by decide) (by decide)).trans (by decide)
  have hOLen1 : memReadU64 sPre.mem (witA 4 + ABI.accLamportsOffset + 8) = 464 :=
    (mem_ge_readU64 hMPre _ (by decide) (by decide)).trans (by decide)
  have hOwnEq (j : Nat) (pk : Pubkey) (b : Bool)
      (hLo : (witA 2).toNat ≤ (ownerPtr (witA j)).toNat)
      (hHi : (ownerPtr (witA j)).toNat + 32 ≤ 2 ^ 64)
      (hP : memReadPubkey witModMem (ownerPtr (witA j)) = pk)
      (hB : decide (pk = concreteTypedWorld.progId) = b) :
      memEq32 sPre.mem (ownerPtr (witA j)) witInv.progKeyPtr = b := by
    rw [memEq32_eq_decide_pk, show witInv.progKeyPtr = (witA 9).keyPtr from rfl, hProgPk,
      (mem_ge_readPubkey hMPre _ hLo hHi).trans hP]
    exact hB
  have hOwnEq3 := hOwnEq 3 concreteTypedWorld.progId true (by decide) (by decide) (by decide) (by decide)
  have hOwnEq4 := hOwnEq 4 concreteTypedWorld.progId true (by decide) (by decide) (by decide) (by decide)
  have hOwnNe5 := hOwnEq 5 splTokenProgId false (by decide) (by decide) (by decide) (by decide)
  have hOwnNe7 := hOwnEq 7 splTokenProgId false (by decide) (by decide) (by decide) (by decide)
  have hGrowth : cpiTotalDataIncrease sPre.mem prop witInv witInv.infos = 0 := by
    rw [hInfos]
    dsimp only [witInvInfos]
    simp only [cpiTotalDataIncrease, hWAll.1, hWAll.2.1, hWAll.2.2.1, hWAll.2.2.2.1,
      hWAll.2.2.2.2.1, hWAll.2.2.2.2.2.1, hWAll.2.2.2.2.2.2]
    dsimp only [mkInfo]
    simp only [hOwnEq3, hOwnEq4, hOwnNe5, hOwnNe7, hLen0I, hLen1I, Bool.not_true,
      Bool.not_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    decide
  have hLensValid : cpiDataLensValid sPre.mem prop witInv witInv.infos = true := by
    unfold cpiDataLensValid
    rw [hInfos]
    dsimp only [witInvInfos, List.all_cons, List.all_nil]
    simp only [hWAll.1, hWAll.2.1, hWAll.2.2.1, hWAll.2.2.2.1, hWAll.2.2.2.2.1,
      hWAll.2.2.2.2.2.1, hWAll.2.2.2.2.2.2]
    dsimp only [mkInfo]
    simp only [hOwnEq3, hOwnEq4, hOwnNe5, hOwnNe7, hLen0I, hLen0S, hLen1I, hLen1S, hOLen0,
      hOLen1, Bool.not_true, Bool.not_false, Bool.true_or, Bool.or_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    decide
  have hSys : ∃ sAfter, sysInvokeSignedC witBuf witInfos 7 0 0 sPre = .ok 0 sAfter ∧
      (∀ a, sAfter.mem a =
        if cpiAddrWritable sPre.mem prop witInv a .committed then prop a else sPre.mem a) := by
    unfold sysInvokeSignedC
    have hBad : (witBuf == 0 || ((7 : UInt64) != 0 && witInfos == 0) || (7 : UInt64) > 255) =
        false := by decide
    have hDec : decodeCpiInvocation sPre.mem witBuf witInfos 7 0 0 sPre.callerProgramId
        sPre.txDataAllocated sPre.callerSlotPrivileges
        sPre.slot sPre.epochStartTimestamp sPre.epoch sPre.leaderScheduleEpoch
        sPre.unixTimestamp sPre.rent sPre.callerSlotOrigDataLens = witInv := by
      rw [← hInvEq]
      unfold witCpiLayout metasFirstLayout CpiBufLayout.call CpiCallArgs.inv
      dsimp only [witCpiEntries, witCpiViews, List.length_cons, List.length_nil]
      rw [show (witBuf + UInt64.ofNat (40 + 16 * 7) : Ptr) = witInfos by decide]
      rfl
    have hMax : ((0 : UInt64) + 0 < 0 || (0 : UInt64) + 0 > MAX_TX_DATA_ALLOC) = false := by decide
    have hH : sPre.14 sPre.mem witInv = (0, prop) := by
      change sPre.cpiHandler sPre.mem witInv = (0, prop)
      rw [hCpi]
      exact hHandler
    simp only [hBad, Bool.false_eq_true, ↓reduceIte]
    rw [hDec]
    simp only [hPriv, wit_acctInfosValid, hBl, hH, hMode, hCmtOk, hGrowth, hTx, hLensValid,
      Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Option.isSome_none,
      Bool.false_and, bne_self_eq_false, hMax]
    refine ⟨_, rfl, fun a => ?_⟩
    exact congrArg (fun b => if b = true then prop a else sPre.mem a)
      (filterMap_any_contains_eq_cpiAddrWritable sPre.mem prop witInv witInv.infos a .committed)
  obtain ⟨sAfter, hSysOk, hAfterMem⟩ := hSys
  have hLog : ∃ post, InsuranceModule.dispatch ACC_MEM_LO witInitState = .ok () post ∧
      post.mem = sAfter.mem := by
    have hD := dispatch_from_pre hPreProg hSysOk
    unfold sysLog64 at hD
    exact ⟨_, hD, rfl⟩
  obtain ⟨post, hDisp, hPMem⟩ := hLog
  have hRdPost (j i : Nat) (off : Ptr) (len val : UInt64) (info : CpiAccountInfo)
      (hMemI : info ∈ witInv.infos) (hW : cpiMetaAllowsWrite sPre.mem witInv info = true)
      (hLI : memReadU64 prop (info.infoPtr + 16) = info.dataLen)
      (hMx : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
      (hCont : ∀ d : Fin 8, (dataPtr (witA j) + off + UInt64.ofNat d.val) - info.dataPtr < info.dataLen)
      (hA1 : ∀ d : Fin 8, dataPtr (witA j) + off + UInt64.ofNat d.val =
        dataPtr (witA j) + UInt64.ofNat (off.toNat + d.val))
      (hA2 : ∀ d : Fin 8, dataPtr (witCoreA i) + off + UInt64.ofNat d.val =
        dataPtr (witCoreA i) + UInt64.ofNat (off.toNat + d.val))
      (hPr : ∀ d, d < len.toNat → prop (dataPtr (witA j) + UInt64.ofNat d) =
        u.mem (dataPtr (witCoreA i) + UInt64.ofNat d))
      (hBd : off.toNat + 8 ≤ len.toNat) (hU : u.readU64 (dataPtr (witCoreA i) + off) = val) :
      post.readU64 (dataPtr (witA j) + off) = val :=
    (u64_of_bytes fun d hd => by
      rw [hPMem, hAfterMem, cpiAddrWritable_data hMemI hW hLI hMx _ (hCont ⟨d, hd⟩)]
      simp only [↓reduceIte, hA1 ⟨d, hd⟩, hA2 ⟨d, hd⟩]
      exact hPr (off.toNat + d) (by omega)).trans hU
  have hRdLen (j : Nat) (val : UInt64) (info : CpiAccountInfo)
      (hMemI : info ∈ witInv.infos) (hW : cpiMetaAllowsWrite sPre.mem witInv info = true)
      (hCont : ∀ d : Fin 8,
        (witA j + ABI.accDataLenOffset + UInt64.ofNat d.val) - (info.lamportsPtr + 8) < 8)
      (hPr : memReadU64 prop (witA j + ABI.accDataLenOffset) = val) :
      post.readU64 (witA j + ABI.accDataLenOffset) = val :=
    (u64_of_bytes fun d hd => by
      rw [hPMem, hAfterMem, cpiAddrWritable_dlen hMemI hW _ (hCont ⟨d, hd⟩)]
      rfl).trans hPr
  have hP3 := hRdPost 3 0 Dex.vaultBalanceOff 136 4100 _ (by simp [witInv, witInvInfos]) hWAll.1
    hLen0I (by decide) (by decide) (by decide) (by decide) hR0.2.2.2.2 (by decide) hVlt
  have hP7 := hRdPost 7 5 64 165 4100 _ (by simp [witInv, witInvInfos]) hWAll.2.2.2.2.2.1
    hLen5I (by decide) (by decide) (by decide) (by decide) hR5.2.2.2.2 (by decide) hDst
  have hP5 := hRdPost 5 3 64 165 900 _ (by simp [witInv, witInvInfos]) hWAll.2.2.2.1
    hLen3I (by decide) (by decide) (by decide) (by decide) hR3.2.2.2.2 (by decide) hSrc
  have hP4 := hRdPost 4 1 Market.insuranceOff 464 600 _ (by simp [witInv, witInvInfos]) hWAll.2.1
    hLen1I (by decide) (by decide) (by decide) (by decide) hR1.2.2.2.2 (by decide) hIns
  have hP0 : post.readU64 (dataPtr (witA 0) + InsPoolOff.totalShares) = 600 :=
    (u64_of_bytes fun d hd => by
      rw [hPMem, hAfterMem, hOut _ (by decide +revert) (by decide +revert) (by decide +revert)
        (by decide +revert) (by decide +revert)]
      rfl).trans hTotPre
  have hPL3 := hRdLen 3 136 _ (by simp [witInv, witInvInfos]) hWAll.1 (by decide) hLen0S
  have hPL7 := hRdLen 7 165 _ (by simp [witInv, witInvInfos]) hWAll.2.2.2.2.2.1 (by decide) hLen5S
  have hPL5 := hRdLen 5 165 _ (by simp [witInv, witInvInfos]) hWAll.2.2.2.1 (by decide) hLen3S
  have hPL4 := hRdLen 4 464 _ (by simp [witInv, witInvInfos]) hWAll.2.1 (by decide) hLen1S
  have hPL0 : post.readU64 (witA 0 + ABI.accDataLenOffset) = 168 := by
    have hPre0 : memReadU64 sPre.mem (witA 0 + ABI.accDataLenOffset) = 168 :=
      (u64_of_bytes fun d hd => hMPre _ fun hBad => by
        have hA : (witA 0 + ABI.accDataLenOffset + UInt64.ofNat d).toNat =
            (witA 0 + ABI.accDataLenOffset).toNat + d :=
          u64_add_ofNat_toNat_noWrap (by
            have h0 : (witA 0 + ABI.accDataLenOffset).toNat < 2 ^ 63 := by decide
            omega)
        rcases hBad with hSt | hW
        · have hLo : STACK_MEM_HI.toNat ≤ (witA 0 + ABI.accDataLenOffset).toNat := by decide
          omega
        · unfold witPreWrite inSpan at hW
          have hD0 : (witA 0 + ABI.accDataLenOffset).toNat + 8 ≤ ((witA 0).dataPtr + 16).toNat := by
            decide
          have hD1 : (witA 0 + ABI.accDataLenOffset).toNat + 8 ≤ (witA 1).dataPtr.toNat := by decide
          rcases hW with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · omega).trans (by decide)
    exact (u64_of_bytes fun d hd => by
      rw [hPMem, hAfterMem, hOut _ (by decide +revert) (by decide +revert) (by decide +revert)
        (by decide +revert) (by decide +revert)]
      rfl).trans hPre0
  exact ⟨post, hDisp, hP3, hP7, hP5, hP4, hP0, hPL3, hPL7, hPL5, hPL4, hPL0⟩

end Percolator.Verify.TypedAuthenticPoolWitnessMarshal
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessMarshal."
