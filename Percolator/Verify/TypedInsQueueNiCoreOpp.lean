import Percolator.Verify.TypedInsQueueNiCoreVm
import Percolator.Verify.TypedAuthenticCorePoolCpi
import LeanSVM.Verify.Hygiene

/-!
# Opposite-Pool Market Byte Preservation for Authentic Core Pool CPI

Lifts `deposit_vm_opp_byte` / `withdraw_vm_opp_byte` through `AuthenticCpi` and
`sysInvokeSignedC` to preserve every opposite-pool market byte on `mi.dataPtr`.
-/

namespace Percolator.Verify.TypedInsQueueNiCoreOpp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedInsQueueNiCoreVm

private theorem findKeyIdx_some_of_mem {k : Pubkey} : ∀ {ks : List Pubkey}, k ∈ ks →
    ∃ j, findKeyIdx k ks = some j
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    by_cases hxk : x == k
    · exact ⟨0, by simp [findKeyIdx, hxk]⟩
    · have hne : k ≠ x := fun heq => hxk (beq_iff_eq.mpr heq.symm)
      obtain ⟨j, hj⟩ := findKeyIdx_some_of_mem ((List.mem_cons.mp h).resolve_left hne)
      exact ⟨j + 1, by simp [findKeyIdx, hxk, hj]⟩

private theorem commit_slot1_byte {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs : SvmState} (cs' : SvmState) {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hM : marshalCpiCalleeState pid mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved) (hMi : cpiMetaInfo mem inv 1 = some mi)
    (hProg : isProgInv pid mem inv) (hDl : inv.dataLen = 9)
    (hSz : MktOff.size.toNat ≤ mi.dataLen.toNat) (hWf : WellFormedCorePoolCpi mem inv)
    (hLen : 7 ≤ (cpiCalleeAccSpecs mem inv).length)
    (hNd1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isDup = false)
    (hW1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isWritable ≠ 0)
    (hO1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).owner =
      readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 9))
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hByteEq : cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) +
        UInt64.ofNat bOff) =
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) +
        UInt64.ofNat bOff)) :
    commitCpiCalleeWritable mem inv cs' (mi.dataPtr + UInt64.ofNat bOff) =
      mem (mi.dataPtr + UInt64.ofNat bOff) := by
  have hResLen : 7 ≤ resolved.length := (cpiCalleeAccSpecs_length hRes) ▸ hLen
  have hR1 : resolved[1]'(by omega) = mi := by
    have hML := decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat
    have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
      have := resolveCpiInfos_length hRes
      omega
    have hGe := resolveCpiInfos_getElem hRes hm (by omega)
    unfold cpiMetaInfo at hMi
    rw [List.getElem?_eq_getElem hm, Option.bind_some] at hMi
    exact Option.some.inj (hGe.symm.trans hMi)
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpec1 : (cpiCalleeAccSpecs mem inv)[1]'(by omega) = cpiCalleeAccSpec mem inv mi := by
    rw [← hR1]
    simp only [hSpecOf] at hNd1 ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved (by omega) hNd1
  have hAllowW : cpiMetaAllowsWrite mem inv mi = true := by
    rw [hSpec1] at hW1
    unfold cpiCalleeAccSpec at hW1
    cases h : cpiMetaAllowsWrite mem inv mi with
    | false => simp [h] at hW1
    | true => rfl
  have hOwnEq : memEq32 mem mi.ownerPtr inv.progKeyPtr = true := by
    have hP := marshalCpiCalleeState_progId hM
    rw [hDl] at hP
    rw [hSpec1, hP] at hO1
    have hProgEq : memReadPubkey mem inv.progKeyPtr = pid := by
      rcases pid with ⟨w0, w1, w2, w3⟩
      rcases hProg with ⟨e0, e1, e2, e3⟩
      unfold memReadPubkey
      simp [e0, e1, e2, e3]
    exact (memEq32_iff_memReadPubkey mem mi.ownerPtr inv.progKeyPtr).mpr (hO1.trans hProgEq.symm)
  obtain ⟨hMiNW, hSelfLam, hOther⟩ := hWf.2 mi hMi
  have spanNotMem {a b la lb : UInt64} {k : Nat} (hd : spansDisjoint a la b lb)
      (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
      ¬ inSpanNat a la.toNat (b + UInt64.ofNat k) := fun hIn => by
    unfold spansDisjoint at hd
    unfold inSpanNat at hIn
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
    omega
  have spanNotIn {a b lb : UInt64} {k : Nat} (hd : spansDisjoint a 8 b lb)
      (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
      ¬ inSpan a 8 (b + UInt64.ofNat k) := fun hIn => by
    unfold spansDisjoint at hd
    unfold inSpan at hIn
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
    omega
  have hLat (j : Nat) (hj : j < resolved.length) (h1j : 1 < j)
      (hNdj : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                  exact hj)).isDup = false) :
      ¬ inSpanNat (resolved[j]'hj).ownerPtr 32 (mi.dataPtr + UInt64.ofNat bOff) ∧
      ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8 (mi.dataPtr + UInt64.ofNat bOff) ∧
      ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8 (mi.dataPtr + UInt64.ofNat bOff) ∧
      ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
        (mi.dataPtr + UInt64.ofNat bOff) ∧
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8 (mi.dataPtr + UInt64.ofNat bOff) := by
    have hNe : resolved[j]'hj ≠ mi := by
      rw [← hR1]
      intro heq
      simp only [hSpecOf] at hNdj
      rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj] at hNdj
      have hMem : cpiInfoKey mem (resolved[j]'hj) ∈
          List.take j (resolved.map (cpiInfoKey mem)) := by
        rw [heq]
        have h1L : 1 < (List.take j (resolved.map (cpiInfoKey mem))).length := by
          rw [List.length_take, List.length_map]
          omega
        have hE : (List.take j (resolved.map (cpiInfoKey mem)))[1]'h1L =
            cpiInfoKey mem (resolved[1]'(by omega)) := by
          rw [List.getElem_take, List.getElem_map]
        rw [← hE]
        exact List.getElem_mem h1L
      obtain ⟨idx, hIdx⟩ := findKeyIdx_some_of_mem hMem
      simp [hIdx] at hNdj
    obtain ⟨hdD, hdO, hdL, hdL8, hdI⟩ := hOther (resolved[j]'hj)
      (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) hNe
    exact ⟨spanNotMem hdO (by omega) hMiNW, spanNotMem hdI (by omega) hMiNW,
      spanNotMem hdL8 (by omega) hMiNW, spanNotMem hdD (by omega) hMiNW,
      spanNotIn hdL (by omega) hMiNW⟩
  have hFitR1 : bOff < (resolved[1]'(by omega)).dataLen.toNat := by
    rw [hR1]
    omega
  have hPre := marshalCpiCalleeState_data_byte hM hRes (k := 1) (by omega) hNd1 hFitR1
  have hPost := commitCpiCalleeWritable_data_byte mem inv cs' hRes (i := 1) (by omega) hNd1
    (off := bOff) (hR1.symm ▸ hAllowW) (hR1.symm ▸ hOwnEq) (hR1.symm ▸ hMiNW) hFitR1
    (hR1.symm ▸ spanNotIn hSelfLam (by omega) hMiNW)
    (fun j hj h1j hNdj _ => hR1.symm ▸ hLat j hj h1j hNdj)
  rw [hR1] at hPre hPost
  exact hPost.trans (hByteEq.trans hPre)

/-- Under `AuthenticCpi w hCpi` and `WellFormedCorePoolCpi`, any succeeding Core
pool deposit or withdraw CPI preserves every market byte outside its own target
8-byte field (`MktOff.buffer` for buffer ops, `MktOff.insurance` for insurance ops). -/
theorem authentic_pool_opp_byte {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem prop : UInt64 → UInt8} {inv : CpiInvocation}
    {mi : CpiAccountInfo} (hWf : WellFormedCorePoolCpi mem inv) (isWithdraw isBuf : Bool)
    (hCall : hCpi mem inv = (0, prop)) (hProg : isProgInv w.progId mem inv)
    (hDl : inv.dataLen = 9)
    (hOp : mem inv.dataPtr = if isWithdraw then
      (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hMi : cpiMetaInfo mem inv 1 = some mi) (hSz : MktOff.size.toNat ≤ mi.dataLen.toNat)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    prop (mi.dataPtr + UInt64.ofNat bOff) = mem (mi.dataPtr + UInt64.ofNat bOff) := by
  rw [hAuth] at hCall
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCall
  obtain ⟨-, resolved, hRes, -, -⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved _ _ _ _ _ _ hProg hCall
  have hDlPos : 0 < inv.dataLen.toNat := by
    rw [hDl]
    decide
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = mem inv.dataPtr := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      marshalCpiCalleeState_ix_byte hM hDlPos
  cases isWithdraw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOp
    have hHdl : (if isBuf then Core.VaultOps.handleDepositBuffer
        else Core.VaultOps.handleDepositInsurance) ACC_MEM_LO cs = .ok () cs' := by
      cases isBuf
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).1 (hIx0.trans hOp)
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).2.1 (hIx0.trans hOp)
    obtain ⟨hLen, hNd1, hW1, hO1, hEq⟩ :=
      deposit_vm_opp_byte (isBuf := isBuf) (hDl ▸ hv)
        (marshalCpiCalleeState_fields hM).2.2.1 hHdl hbFit hbDisj
    exact commit_slot1_byte cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1 hbFit hEq
  · simp only [↓reduceIte] at hOp
    have hHdl : (if isBuf then Core.VaultOps.handleWithdrawBuffer
        else Core.VaultOps.handleWithdrawInsurance) ACC_MEM_LO cs = .ok () cs' := by
      cases isBuf
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).2.2.1 (hIx0.trans hOp)
      · exact (dispatch_pool_op (hDl ▸ hv) hDisp).2.2.2 (hIx0.trans hOp)
    obtain ⟨hLen, hNd1, hW1, hO1, hEq⟩ :=
      withdraw_vm_opp_byte (isBuf := isBuf) (hDl ▸ hv)
        (marshalCpiCalleeState_fields hM).2.2.1 hHdl hbFit hbDisj
    exact commit_slot1_byte cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1 hbFit hEq

/-- A succeeding `sysInvokeSignedC` preserves every byte `x` unchanged by `s.cpiHandler`. -/
theorem sysInvokeSignedC_byte_of_prop_eq {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    {x : Ptr} (hRun : sysInvokeSignedC ix infos n seeds ns s = .ok rc t)
    (hProp : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens)).1 = 0 →
      (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens)).2 x = s.mem x) :
    t.mem x = s.mem x := by
  unfold sysInvokeSignedC at hRun
  dsimp only at hRun
  generalize decodeCpiInvocation s.mem ix infos n seeds ns
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
    s.unixTimestamp s.rent s.callerSlotOrigDataLens = inv at hRun hProp
  by_cases c0 : (ix == 0 || (n != 0 && infos == 0) || decide (n > 255)) = true
  · rw [ite_eq_left c0] at hRun
    cases hRun
  rw [ite_eq_right c0] at hRun
  by_cases c1 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true
  · rw [ite_eq_left c1] at hRun
    cases hRun
  rw [ite_eq_right c1] at hRun
  by_cases c2 : (s.cpiBaselineMem.isSome &&
      !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
        s.cpiBaselineSlots) = true
  · rw [ite_eq_left c2] at hRun
    cases hRun
  rw [ite_eq_right c2] at hRun
  by_cases c3 : ((s.cpiHandler s.mem inv).1 != 0) = true
  · rw [ite_eq_left c3] at hRun
    cases hRun
  rw [ite_eq_right c3] at hRun
  by_cases c4 : (cpiModeOf s inv == .committed &&
      !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv) = true
  · rw [ite_eq_left c4] at hRun
    cases hRun
  rw [ite_eq_right c4] at hRun
  by_cases c5 : (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv inv.infos) = true
  · rw [ite_eq_left c5] at hRun
    cases hRun
  rw [ite_eq_right c5] at hRun
  by_cases c6 :
      (decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
        inv.infos < s.txDataAllocated) ||
      decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
        inv.infos > MAX_TX_DATA_ALLOC)) = true
  · rw [ite_eq_left c6] at hRun
    cases hRun
  rw [ite_eq_right c6] at hRun
  cases hRun
  have hRc0 : (s.cpiHandler s.mem inv).1 = 0 := by
    cases hEq : (s.cpiHandler s.mem inv).1 == 0 with
    | true => exact beq_iff_eq.mp hEq
    | false =>
      have hBne : ((s.cpiHandler s.mem inv).1 != 0) = true := by
        simp [bne, hEq]
      exact absurd hBne c3
  dsimp only
  split
  · exact hProp hRc0
  · rfl

#print axioms authentic_pool_opp_byte
#print axioms sysInvokeSignedC_byte_of_prop_eq

end Percolator.Verify.TypedInsQueueNiCoreOpp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiCoreOpp."
