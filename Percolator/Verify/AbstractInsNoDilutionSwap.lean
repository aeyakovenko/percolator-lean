import Percolator.Verify.TypedSameSlotPoolInsSys
import Percolator.Verify.AbstractAuthenticLinkedMetaPres
import LeanSVM.Verify.LinkedCpiAuto

/-! CPI swap lemmas, non-liq `SwapCpiFree`, dispatch replay, and tx-eq helpers. -/
namespace Percolator.Verify.AbstractInsNoDilutionSwap

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Verify.LinkedCpiAuto CpiInvokeAuto AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule TypedChainComposition TypedCorePoolHistoryProjection
  TypedSameSlotPoolInsSys TypedAuthenticCoreReplayPrims

private theorem scf_log64 (a b c d e : UInt64) : SwapCpiFree (log64 a b c d e) := fun _ _ _ => rfl
local macro "scf_auto" : tactic => `(tactic| repeat' with_reducible first
  | exact SwapCpiFree.pure _ | exact SwapCpiFree.solanaPure _ | exact SwapCpiFree.require _ _ | exact SwapCpiFree.fail _
  | exact SwapCpiFree.rawLoadU8 _ | exact SwapCpiFree.rawLoadU32 _ | exact SwapCpiFree.rawLoadU64 _
  | exact SwapCpiFree.loadU8 _ _ | exact SwapCpiFree.loadU32 _ _ | exact SwapCpiFree.loadU64 _ _
  | exact SwapCpiFree.rawStoreU64 _ _ | exact SwapCpiFree.storeU8 _ _ _ | exact SwapCpiFree.storeU32 _ _ _
  | exact SwapCpiFree.storeU64 _ _ _ | exact SwapCpiFree.zeroWords _ _ _ | exact SwapCpiFree.pubkeyCopy _ _
  | exact SwapCpiFree.pubkeyEq _ _ | exact SwapCpiFree.checkedAdd64 _ _ | exact SwapCpiFree.mulDiv64 _ _ _
  | exact SwapCpiFree.stackAlloc _ | exact SwapCpiFree.sysGetClock _ | exact SwapCpiFree.dataLen _
  | exact SwapCpiFree.lamports _ | exact SwapCpiFree.isSigner _ | exact SwapCpiFree.isWritable _
  | exact SwapCpiFree.nextCursor _ | exact SwapCpiFree.skipAccounts _ _ | exact SwapCpiFree.requireNonDup _ _
  | exact scf_log64 _ _ _ _ _ | apply SwapCpiFree.bind | apply SwapCpiFree.ite _ | apply SwapCpiFree.cond _ | intro _)

theorem scf_closeReceipt (input : Ptr) : SwapCpiFree (handleCloseReceipt input) := by
  unfold handleCloseReceipt AccountView.dataLen AccountView.lamports AccountView.setLamports Input.parseStrict2
    Input.parse2 Input.numAccounts AccountView.requireNonDup
  scf_auto
theorem scf_requestWithdraw (input : Ptr) : SwapCpiFree (handleRequestWithdraw input) := by
  unfold handleRequestWithdraw handleRequestWithdrawK peekPoolKind requestNav checkInsPool AccountView.dataLen
    Input.parseStrict4 Input.parse4 Input.parseIxOnly Input.numAccounts AccountView.requireNonDup
    InsuranceModule.getClockSlot
  scf_auto
theorem scf_cancelWithdraw (input : Ptr) : SwapCpiFree (handleCancelWithdraw input) := by
  unfold handleCancelWithdraw AccountView.dataLen Input.parseStrict2 Input.parse2 Input.numAccounts
    AccountView.requireNonDup InsuranceModule.getClockSlot
  scf_auto
theorem scf_nonliq (op : UInt8) (input : Ptr) (hOp : op = 3 ∨ op = 4 ∨ op = 5) : SwapCpiFree (if op = 3 then
    handleCloseReceipt input else if op = 4 then handleRequestWithdraw input else handleCancelWithdraw input) := by
  rcases hOp with rfl | rfl | rfl
  · simpa only [ite_true] using scf_closeReceipt input
  · simpa only [show ¬ ((4 : UInt8) = 3) from by decide, ite_false, ite_true] using scf_requestWithdraw input
  · simpa only [show ¬ ((5 : UInt8) = 3) ∧ ¬ ((5 : UInt8) = 4) from by decide, ite_false] using
      scf_cancelWithdraw input
private theorem sysGuard {P Q : Prop} [Decidable P] {e rc : UInt64} {s s2 t u : SvmState} {x y : SvmStep UInt64}
    (hR : (if P then SvmStep.err e s else x) = .ok rc t) (ih : x = .ok rc t → y = .ok rc u ∧ Q) :
    (if P then SvmStep.err e s2 else y) = .ok rc u ∧ Q :=
  if h : P then absurd (by simpa only [h, ite_true] using hR) (by simp)
  else by simpa only [h, ite_false] using ih (by simpa only [h, ite_false] using hR)
theorem sysInvokeSignedC_swap_sys {coreId : Pubkey} {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (hCN : coreId ≠ systemProgId) (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch
      defaultCpiHandler) (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId]) (hSys : isSystemProgInv s.mem
      (decodeCpiInvocation s.mem ix infos n seeds ns s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens))
    (hR : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) : sysInvokeSignedC ix infos n seeds ns
      (swapCpi defaultCpiHandler [] s) = .ok rc (swapCpi defaultCpiHandler [] t) ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  let inv := decodeCpiInvocation s.mem ix infos n seeds ns s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens
  have hPk := (isSystemProgInv_iff_readPubkey s inv).mp hSys
  have hFb : s.cpiHandler s.mem inv = defaultCpiHandler s.mem inv := hH ▸ calleeLinkedCpiHandler_fallback coreId
    (calleeEntryOfProgram Core.dispatch) defaultCpiHandler s.mem inv
    (fun hC => hCN (((isProgInv_iff_readPubkey coreId s inv).mp hC).symm.trans hPk))
  have hM1 : cpiModeOf s inv = .direct := by
    rw [cpiModeOf, hLk, memReadBytes_32_eq_pubkeyToBytes, hPk]
    simp [show pubkeyToBytes systemProgId ≠ pubkeyToBytes coreId from fun h => hCN (pubkeyToBytes_injective h.symm)]
  unfold sysInvokeSignedC at hR ⊢
  unfold swapCpi
  simp only [show decodeCpiInvocation s.mem ix infos n seeds ns s.callerProgramId s.txDataAllocated
    s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
    s.unixTimestamp s.rent s.callerSlotOrigDataLens = inv from rfl, hFb, hM1,
    show cpiModeOf { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } inv = .direct from rfl] at hR ⊢
  iterate 7 refine sysGuard hR fun hR => ?_
  cases hR
  exact ⟨rfl, rfl, rfl⟩
private theorem alloc_buf_sys {n : UInt64} {sys : AccountView} {s s1 : SvmState} {buf : Ptr}
    (hAl : ((n + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = n) (hRm : MathSpecs.StackRoom s n.toNat)
    (sysId : accKey s sys = systemProgId) (h1 : stackAlloc n s = .ok buf s1) :
    buf.toNat + n.toNat ≤ STACK_MEM_HI.toNat ∧ s1.stackSp = buf ∧ accKey s1 sys = systemProgId := by
  unfold stackAlloc rawStackAlloc at h1
  rw [hAl] at h1
  cases h1
  obtain ⟨hr1, hr2⟩ := hRm
  have := u64_sub_toNat_noWrap hr1
  exact ⟨by omega, rfl, sysId⟩
private theorem sysChain_replay {coreId : Pubkey} {n : UInt64} {system : AccountView} (ix infos seeds : Ptr → UInt64)
    (ni ns : UInt64) (m : Ptr → SolanaM Unit) {s s1 s8 u t : SvmState} {buf rc : UInt64} (hCN : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId]) (sysM : SpanValid system 88)
    (sysId1 : accKey s1 system = systemProgId) (h1 : stackAlloc n s = .ok buf s1) (scfM : SwapCpiFree (m buf))
    (hm : m buf s1 = .ok () s8) (hFr : MemStackOr s1 s8 (fun _ => False)) (hPk : (decodeCpiInvocation s8.mem
      (ix buf) (infos buf) ni (seeds buf) ns s8.callerProgramId s8.txDataAllocated
      s8.callerSlotPrivileges
      s8.slot s8.epochStartTimestamp s8.epoch s8.leaderScheduleEpoch
      s8.unixTimestamp s8.rent s8.callerSlotOrigDataLens).progKeyPtr = system.keyPtr)
    (hInv : sysInvokeSignedC (ix buf) (infos buf) ni (seeds buf) ns s8 = .ok rc u)
    (hReq : SolanaM.require (rc == 0) rc u = .ok () t) : (stackAlloc n >>= fun b => m b >>= fun _ =>
      sysInvokeSignedC (ix b) (infos b) ni (seeds b) ns >>= fun rc => SolanaM.require (rc == 0) rc)
      (swapCpi defaultCpiHandler [] s) = .ok () (swapCpi defaultCpiHandler [] t) ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have hSys := (isSystemProgInv_iff_readPubkey s8 (decodeCpiInvocation s8.mem (ix buf) (infos buf) ni (seeds buf) ns
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
    s8.slot s8.epochStartTimestamp s8.epoch s8.leaderScheduleEpoch
    s8.unixTimestamp s8.rent s8.callerSlotOrigDataLens)).mpr
    (hPk ▸ (hFr.readPubkey_outside sysM (by decide) (fun _ _ h => h)).trans sysId1)
  obtain ⟨c1, l1⟩ := (SwapCpiFree.stackAlloc n).preserves_cfg h1
  obtain ⟨rM, cM, lM⟩ := And.intro (scfM.ok defaultCpiHandler [] hm) (scfM.preserves_cfg hm)
  obtain ⟨rI, cI, lI⟩ := sysInvokeSignedC_swap_sys hCN (cM.trans (c1.trans hH)) (lM.trans (l1.trans hLk)) hSys hInv
  obtain ⟨rQ, cQ, lQ⟩ := And.intro ((SwapCpiFree.require (rc == 0) rc).ok defaultCpiHandler [] hReq)
    ((SwapCpiFree.require (rc == 0) rc).preserves_cfg hReq)
  exact ⟨(bind_ok_iff ..).mpr ⟨buf, _, (SwapCpiFree.stackAlloc n).ok _ _ h1, (bind_ok_iff ..).mpr
    ⟨(), _, rM, (bind_ok_iff ..).mpr ⟨rc, _, rI, rQ⟩⟩⟩, cQ.trans (cI.trans (cM.trans c1)),
    lQ.trans (lI.trans (lM.trans l1))⟩
theorem systemTransfer_swap_sys {coreId : Pubkey} {system payer pool : AccountView} {amt : UInt64} {s t : SvmState}
    (hCoreNeSys : coreId ≠ systemProgId) (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch
      defaultCpiHandler) (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId]) (room : MathSpecs.StackRoom s 200)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (run : CPI.systemTransfer system payer pool amt s = .ok () t) : CPI.systemTransfer system payer pool amt
      (swapCpi defaultCpiHandler [] s) = .ok () (swapCpi defaultCpiHandler [] t) ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold CPI.systemTransfer at run ⊢
  obtain ⟨buf, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, ⟨⟩, s8, h8,
    rc, u, hInv, hReq⟩ := by simpa only [bind_ok_iff] using run
  obtain ⟨bufHi, sp1, sysId1⟩ := alloc_buf_sys (by decide) room sysId h1
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨sysLo, sysHi⟩ := sysMem
  obtain ⟨sp4, _, _, _, _, _, _, (fr4 : memEqOutside s4.mem s3.mem (inSpanNat (buf + 40) 10))⟩ :=
    writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h4
  obtain ⟨sp5, _, _, _, _, _, _, (fr5 : memEqOutside s5.mem s4.mem (inSpanNat (buf + 40 + 16) 10))⟩ :=
    writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, _, _, _, _, _, _, _, _, _, _, (fr6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 72) 51))⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, _, _, _, _, _, _, _, _, _, _, (fr7 : memEqOutside s7.mem s6.mem (inSpanNat (buf + 72 + 56) 51))⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨sp8, _, _, _, pk8, _, _, _, _, (fr8 : memEqOutside s8.mem s7.mem (inSpanNat buf 40))⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h8
  have h23 : (storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amt) s1 = .ok () s3 :=
    (bind_ok_iff ..).mpr ⟨(), s2, h2, h3⟩
  svm_symexec h23
  let body : Ptr → SolanaM Unit := fun b => storeU32 (b + 184) 0 2 >>= fun _ => storeU64 (b + 184) 4 amt >>=
    fun _ => writeMeta (b + 40) payer 1 1 >>= fun _ => writeMeta (b + 40 + 16) pool 1 0 >>= fun _ =>
    writeAccountInfo (b + 72) payer >>= fun _ => writeAccountInfo (b + 72 + 56) pool >>= fun _ =>
    writeInstruction b system.keyPtr (b + 40) 2 (b + 184) 12
  have scfM : SwapCpiFree (body buf) := by
    unfold body writeMeta writeAccountInfo writeInstruction
    scf_auto
  simpa only [body, bind_assoc] using sysChain_replay (fun b => b) (fun b => b + 72) (fun _ => 0) 2 0 body
    hCoreNeSys hH hLk sysMem sysId1 h1 scfM ((bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3,
      (bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6,
      (bind_ok_iff ..).mpr ⟨(), s7, h7, h8⟩⟩⟩⟩⟩⟩) (by svm_pres_close) pk8 hInv hReq
private abbrev seedTail (b seedOff dlOff dataLen : UInt64) (system pool : AccountView) (mk cd : Ptr) (bump : UInt8)
    (tag : UInt64) : SolanaM Unit :=
  writeMeta (b + 40) pool 1 1 >>= fun _ => writeAccountInfo (b + 56) pool >>= fun _ =>
  writeInstruction b system.keyPtr (b + 40) 1 (b + 112) dataLen >>= fun _ =>
  writeInsPoolPdaSeedsD (b + seedOff) mk cd (b + dlOff) bump tag >>= fun _ =>
  sysInvokeSignedC b (b + 56) 1 (b + seedOff + 80) 1 >>= fun rc => SolanaM.require (rc == 0) rc
private theorem seed4_swap_sys {coreId : Pubkey} (n seedOff dlOff dataLen : UInt64) (system pool : AccountView)
    (mk cd : Ptr) (bump : UInt8) (tag : UInt64) (pre : Ptr → SolanaM Unit) {s t : SvmState}
    (hCoreNeSys : coreId ≠ systemProgId) (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch
      defaultCpiHandler) (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId]) (room : MathSpecs.StackRoom s n.toNat)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId) (scfP : ∀ b, SwapCpiFree (pre b))
    (hPre : ∀ {b s1 s4}, STACK_MEM_HI.toNat < 2 ^ 64 → s1.stackSp = b → b.toNat + n.toNat ≤ STACK_MEM_HI.toNat →
      pre b s1 = .ok () s4 → MemStackOr s1 s4 (fun _ => False) ∧ MathSpecs.StackStep s1 s4 0)
    (run : (stackAlloc n >>= fun b => pre b >>= fun _ =>
      seedTail b seedOff dlOff dataLen system pool mk cd bump tag) s = .ok () t)
    (hAl : ((n + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = n := by decide) (h128 : 128 ≤ seedOff.toNat := by decide)
    (hSeed : seedOff.toNat + 176 ≤ n.toNat := by decide) : (stackAlloc n >>= fun b => pre b >>= fun _ =>
      seedTail b seedOff dlOff dataLen system pool mk cd bump tag) (swapCpi defaultCpiHandler [] s) =
      .ok () (swapCpi defaultCpiHandler [] t) ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨buf, s1, h1, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, ⟨⟩, s8, h8, rc, u, hInv, hReq⟩ := by
    simpa only [bind_ok_iff] using run
  obtain ⟨bufHi, sp1, sysId1⟩ := alloc_buf_sys hAl room sysId h1
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hPreFr, sp4⟩ := hPre stackMax sp1 bufHi h4
  have ⟨sysLo, sysHi⟩ := sysMem
  obtain ⟨sp5, _, _, _, _, _, _, (fr5 : memEqOutside s5.mem s4.mem (inSpanNat (buf + 40) 10))⟩ :=
    writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, _, _, _, _, _, _, _, _, _, _, (fr6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51))⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, _, _, _, pk7, _, _, _, _, (fr7 : memEqOutside s7.mem s6.mem (inSpanNat buf 40))⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨(fr8 : memEqOutside s8.mem s7.mem (inSpanNat (buf + seedOff) 176)), st8, _⟩ :=
    seed_frame (by svm_frame_arith) h8
  let body : Ptr → SolanaM Unit := fun b => pre b >>= fun _ => writeMeta (b + 40) pool 1 1 >>= fun _ =>
    writeAccountInfo (b + 56) pool >>= fun _ => writeInstruction b system.keyPtr (b + 40) 1 (b + 112) dataLen >>=
    fun _ => writeInsPoolPdaSeedsD (b + seedOff) mk cd (b + dlOff) bump tag
  have scfM : SwapCpiFree (body buf) := by
    unfold body writeMeta writeAccountInfo writeInstruction writeInsPoolPdaSeedsD writeInsPoolPdaSeeds
      writeInsPoolPdaSeeds5
    exact SwapCpiFree.bind (scfP buf) fun _ => by scf_auto
  simpa only [body, bind_assoc] using sysChain_replay (fun b => b) (fun b => b + 56) (fun b => b + seedOff + 80)
    1 1 body hCoreNeSys hH hLk sysMem sysId1 h1 scfM ((bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr
      ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6, (bind_ok_iff ..).mpr ⟨(), s7, h7, h8⟩⟩⟩⟩)
    (by svm_pres_close) ((show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7) hInv hReq
theorem systemAllocate_swap_sys {coreId : Pubkey} {system pool : AccountView} {space : UInt64} {mk cd : Ptr}
    {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState} (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId]) (room : MathSpecs.StackRoom s 312)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (run : systemAllocateInsPoolSigned system pool space mk cd delay bump tag s = .ok () t) :
    systemAllocateInsPoolSigned system pool space mk cd delay bump tag (swapCpi defaultCpiHandler [] s) =
      .ok () (swapCpi defaultCpiHandler [] t) ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  simpa only [systemAllocateInsPoolSigned, bind_assoc] using seed4_swap_sys 312 128 304 12 system pool mk cd bump tag
    (fun b => storeU64 (b + 304) 0 delay >>= fun _ => storeU32 (b + 112) 0 8 >>= fun _ => storeU64 (b + 112) 4 space)
    hCoreNeSys hH hLk room sysMem sysId (fun _ => by scf_auto) (fun stackMax hSp bufHi hR => by
      svm_symexec hR
      exact ⟨by svm_pres_close, hstack⟩) (by simpa only [systemAllocateInsPoolSigned, bind_assoc] using run)
theorem systemAssign_swap_sys {coreId : Pubkey} {system pool : AccountView} {newOwn mk cd : Ptr} {delay : UInt64}
    {bump : UInt8} {tag : UInt64} {s t : SvmState} (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId]) (room : MathSpecs.StackRoom s 336)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (run : systemAssignInsPoolSigned system pool newOwn mk cd delay bump tag s = .ok () t) :
    systemAssignInsPoolSigned system pool newOwn mk cd delay bump tag (swapCpi defaultCpiHandler [] s) =
      .ok () (swapCpi defaultCpiHandler [] t) ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  simpa only [systemAssignInsPoolSigned, bind_assoc] using seed4_swap_sys 336 152 328 36 system pool mk cd bump tag
    (fun b => storeU64 (b + 328) 0 delay >>= fun _ => storeU32 (b + 112) 0 1 >>= fun _ =>
      pubkeyCopy (b + 112 + 4) newOwn) hCoreNeSys hH hLk room sysMem sysId (fun _ => by scf_auto)
    (fun stackMax hSp bufHi hR => by
      svm_symexec hR
      exact ⟨by svm_pres_close, hstack⟩) (by simpa only [systemAssignInsPoolSigned, bind_assoc] using run)
theorem dispatch_linked_nonliq_run {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState} {op : UInt8} (bounds : AgaveTxBounds c metas sg ix)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op) (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
    (op = 0 → handleInitPool ACC_MEM_LO s = .ok () t) ∧ (op = 3 → handleCloseReceipt ACC_MEM_LO s = .ok () t) ∧
    (op = 4 → handleRequestWithdraw ACC_MEM_LO s = .ok () t) ∧
    (op = 5 → handleCancelWithdraw ACC_MEM_LO s = .ok () t) := by
  intro s
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hB2 := bounds.2.2
  have hSz : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hRd0 := (ChainLiveness.serializeTx_ix_readU8 c metas sg ix modId bounds 0 hLen).trans hOp
  unfold InsuranceModule.dispatch at hDisp
  obtain ⟨_, s1, hP1, ⟨⟩, s2, hReq, op0, s3, hLd, hRest⟩ := by simpa only [bind_ok_iff] using hDisp
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hP1.symm.trans hv.parseIxOnly_valid)
  have hGE : (UInt64.ofNat ix.size ≥ 1) := UInt64.le_iff_toNat_le.mpr
    (by simpa only [UInt64.toNat_one, hSz] using hLen)
  simp only [SolanaM.require, decide_eq_true hGE, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq] at hReq
  obtain ⟨⟨_, rfl⟩, rfl, rfl⟩ := And.intro hReq (SvmStep.ok.inj hLd)
  rw [show s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = op from hRd0] at hRest
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    cases h
    simpa only [show ((0:UInt8)==0)=true ∧ ((3:UInt8)==0)=false ∧ ((3:UInt8)==1)=false ∧ ((3:UInt8)==2)=false ∧
      ((3:UInt8)==3)=true ∧ ((4:UInt8)==0)=false ∧ ((4:UInt8)==1)=false ∧ ((4:UInt8)==2)=false ∧
      ((4:UInt8)==3)=false ∧ ((4:UInt8)==4)=true ∧ ((5:UInt8)==0)=false ∧ ((5:UInt8)==1)=false ∧
      ((5:UInt8)==2)=false ∧ ((5:UInt8)==3)=false ∧ ((5:UInt8)==4)=false ∧ ((5:UInt8)==5)=true from by decide,
      Bool.false_eq_true, ite_false, ite_true] using hRest
theorem txAccSpecs_eq_of_accts_eq {c1 c2 : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    (hA : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) : txAccSpecs c1 ms sg = txAccSpecs c2 ms sg :=
  let rec aux (seen : List Pubkey) : ∀ r, (∀ m ∈ r, c1.accts m.key = c2.accts m.key) →
      txAccSpecsAux c1 ms sg seen r = txAccSpecsAux c2 ms sg seen r
    | [], _ => rfl
    | m :: tl, hR => by
      unfold txAccSpecsAux Chain.acctOrEmpty
      simp only [hR m (List.mem_cons_self ..), aux (m.key :: seen) tl fun x hx => hR x (List.mem_cons_of_mem m hx)]
  aux [] ms hA
theorem serializeLinkedCoreTx_eq_of_accts_eq {coreId modId : Pubkey} {c1 c2 : AccountDb} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} (hSl : c1.slot = c2.slot)
    (hES : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hTs : c1.unixTimestamp = c2.unixTimestamp)
    (hRn : c1.rent = c2.rent) (hA : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    serializeLinkedCoreTx coreId c1 ms sg ix modId hCpi = serializeLinkedCoreTx coreId c2 ms sg ix modId hCpi := by
  have hSp := txAccSpecs_eq_of_accts_eq (sg := sg) hA
  let rec hRd : ∀ rel (ps : List (TxAccMeta × SerializedAccSpec)), (∀ p ∈ ps, c1.accts p.1.key = c2.accts p.1.key) →
      readAccsMem c1 rel ps = readAccsMem c2 rel ps
    | _, [], _ => rfl
    | rel, p :: tl, hP => by
      unfold readAccsMem
      simp only [Chain.acctOrEmpty, hP p (List.mem_cons_self ..), hRd _ tl fun q hq => hP q (List.mem_cons_of_mem p hq)]
  unfold serializeLinkedCoreTx serializeTxWithCpi serializeTx
  simp only [show serializeMem c1 ms sg ix modId = serializeMem c2 ms sg ix modId from funext fun _ => by
    unfold serializeMem
    simp only [hSp, hRd _ _ fun p hp => hA p.1 (List.of_mem_zip hp).1], hSp, hSl, hES, hEp, hLs, hTs, hRn]
theorem agaveTxBounds_of_accts_eq {c1 c2 : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hA : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) (hB : AgaveTxBounds c2 ms sg ix) :
    AgaveTxBounds c1 ms sg ix := ⟨hB.1, fun m hm => by simpa only [Chain.acctOrEmpty, hA m hm] using hB.2.1 m hm,
  txAccSpecs_eq_of_accts_eq hA ▸ hB.2.2⟩
end Percolator.Verify.AbstractInsNoDilutionSwap
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsNoDilutionSwap."