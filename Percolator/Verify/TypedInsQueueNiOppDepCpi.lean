import Percolator.Verify.TypedInsQueueNiCoreOpp
import Percolator.Verify.TypedAuthenticModuleCpiCalls
import LeanSVM.Verify.Hygiene

/-!
# Opposite-Pool Market Byte Preservation for `cpiDepositInsurance` & 7-Slot Core CPI
-/

namespace Percolator.Verify.TypedInsQueueNiOppDepCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiStaging Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedAuthenticModuleCpiStage Percolator.Verify.TypedAuthenticModuleCpiCalls
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedInsQueueNiCoreOpp

private theorem isProgInv_of_memReadPubkey {pid : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} (h : memReadPubkey mem inv.progKeyPtr = pid) :
    isProgInv pid mem inv := by
  unfold memReadPubkey at h
  cases pid
  simp only [Pubkey.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Any 7-slot Core pool CPI (`sysInvokeSignedC`) staged from 10 non-dup slots
under `AuthenticCpi` preserves every market byte outside its own target field. -/
theorem seven_slots_opp_byte {w : TypedWorld} {s0 s u mid : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {hCpi : VerifyCpiHandler}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) =
      (specs[3]'(by omega)).key)
    (hK4 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) =
      (specs[4]'(by omega)).key)
    {j2 : Fin 10} (hj2 : j2.val ≠ 4) {call : CpiCallArgs} {prog : AccountView} {buf : Ptr}
    (hProgKey : memReadPubkey u.mem prog.keyPtr = w.progId)
    (hAuth : AuthenticCpi w hCpi) (hCpiU : u.cpiHandler = hCpi)
    (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
      [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
       (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
       (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
       (accPtr ACC_MEM_LO specs 8, 0, 0)]
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
       accPtr ACC_MEM_LO specs 8])
    (isWithdraw isBuf : Bool)
    (hOpByte : u.mem (buf + 544) = if isWithdraw then
      (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    {rc : UInt64}
    (hInv : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u =
      .ok rc mid)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    mid.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      u.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  have hWf := wf_of_seven_slots hv hLen hNd hKeyNe hDl hK3 hK4 hj2 hBuf hWire
  have hProg : isProgInv w.progId u.mem (call.inv u) :=
    isProgInv_of_memReadPubkey (hWire.programPtr.symm ▸ hProgKey)
  have hMi : TypedInsuranceSpecs.cpiMetaInfo u.mem (call.inv u) 1 =
      some (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)) := by
    unfold TypedInsuranceSpecs.cpiMetaInfo
    rw [hWire.metas]
    simp only [expectedCpiMetasList, expectedCpiMeta, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some]
    unfold resolveCpiInfo resolveKey
    rw [hWire.infos]
    simp only [expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo, beq_self_eq_true]
    split
    · rename_i hEq
      exfalso
      apply hKeyNe
      rw [← hK3, ← hK4]
      exact (@LawfulBEq.eq_of_beq Pubkey instBEqOfDecidableEq _ _ _) hEq
    · rfl
  have hSzMi : MktOff.size.toNat ≤
      (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).dataLen.toNat := by
    unfold expectedCpiInfo
    dsimp only
    rw [hDl ⟨4, by decide⟩]
    exact hMktSz
  have hInvEq : decodeCpiInvocation u.mem call.ixPtr call.infosPtr call.infosLen call.seedsPtr
      call.seedsLen u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
      u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch
      u.unixTimestamp u.rent u.callerSlotOrigDataLens = call.inv u := rfl
  refine sysInvokeSignedC_byte_of_prop_eq hInv fun hRc0 => ?_
  rw [hInvEq, hCpiU] at hRc0 ⊢
  have hCall : hCpi u.mem (call.inv u) = (0, (hCpi u.mem (call.inv u)).2) :=
    Prod.ext hRc0 rfl
  exact authentic_pool_opp_byte hAuth hWf isWithdraw isBuf hCall hProg hWire.dataLen
    (hWire.dataPtr.symm ▸ hOpByte) hMi hSzMi hbFit hbDisj

/-- `cpiDepositInsurance` under `AuthenticCpi` preserves every market byte outside its target field. -/
theorem cpiDepositInsurance_opp_byte {w : TypedWorld} {s0 s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {hCpi : VerifyCpiHandler}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    (hK9 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) = w.progId)
    (hAuth : AuthenticCpi w hCpi) (hCpiS : s.cpiHandler = hCpi)
    {accs amount : UInt64} (isBuf : Bool)
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiDepositInsurance (accPtr ACC_MEM_LO specs 9) accs amount
      (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance) s = .ok () t)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  let op := if isBuf then IxOp.depositBuffer else IxOp.depositInsurance
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  let buf := s.stackSp - 560
  let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
    (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs 2, 0, 1),
    (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
    (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
  let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
    accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
    accPtr ACC_MEM_LO specs 8]
  let L := metasFirstLayout buf entries views 0 0
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst (by simp [entries, views])
    (by simp [entries]) (by simp [views])
  have hMems : ∀ a ∈ L.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inAccMem_of_slot hv hLen hNd ⟨3, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨4, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨2, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨5, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨6, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨7, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨8, by decide⟩
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, hWire, hSc, _, _, _, _, hBr, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      (accPtr ACC_MEM_LO specs 9) op amount hBuf hFit hMems rfl rfl rfl (by decide)
      (by simp [L, entries, metasFirstLayout]) (by simp [L, views, metasFirstLayout]) (by decide)
  unfold cpiDepositInsurance at hRun
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1,
    hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hRun
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  rw [alloc] at allocRun
  cases allocRun
  have hG : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) L.metasPtr
        (UInt64.ofNat L.entries.length) (buf + 544) 9
      let rc ← sysInvokeSignedC buf (buf + 152) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hRun
  obtain ⟨_, _, b1, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hOp] at b1
  cases b1
  obtain ⟨_, _, b2, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hM] at b2
  cases b2
  obtain ⟨_, _, b3, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hI] at b3
  cases b3
  obtain ⟨_, _, b4, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hX] at b4
  cases b4
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hG
  obtain ⟨_, hEqT⟩ := (require_ok_iff ..).mp hReq
  subst hEqT
  have hKeyU (k : Nat) (hk : k < 10) :
      memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) =
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) := by
    have hbk := nonDup_slot_bounds hv (k := k) (by omega) (hNd ⟨k, hk⟩)
    dsimp only at hbk
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKp : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)).toNat =
        (accPtr ACC_MEM_LO specs k).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
    exact memReadPubkey_of_scratch hSc hRoom.2 (by omega) (by omega)
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by
    have h560 : (560 : UInt64).toNat = 560 := rfl
    rw [hBuf.bNat, h560, Nat.sub_add_cancel hRoom.1]
    exact hRoom.2
  have hOpU : u.mem (buf + 544) = op := by
    have h0 := hBr.2
    simp only [u64ToLeBytes, List.length_cons, List.length_nil, Nat.reduceAdd,
      memReadBytes, List.cons_append, List.nil_append, List.cons.injEq] at h0
    exact h0.1
  have hMid := seven_slots_opp_byte hv hLen hNd hKeyNe hDl hMktSz
    ((hKeyU 3 (by decide)).trans hK3) ((hKeyU 4 (by decide)).trans hK4) (j2 := ⟨2, by decide⟩)
    (by decide) ((hKeyU 9 (by decide)).trans hK9) hAuth (hSc.handler.trans hCpiS) hBufHi hWire
    false isBuf hOpU hInv hbFit hbDisj
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at h4
  rw [h4.2.2.1] at h4
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)).toNat =
      (accPtr ACC_MEM_LO specs 4).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hB4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff).toNat =
      (accPtr ACC_MEM_LO specs 4).toNat + 88 + bOff := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hD4]
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact hMid.trans (hSc.outside _ (Or.inr (by have := hRoom.2
                                              omega)))

#print axioms seven_slots_opp_byte
#print axioms cpiDepositInsurance_opp_byte

end Percolator.Verify.TypedInsQueueNiOppDepCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiOppDepCpi."
