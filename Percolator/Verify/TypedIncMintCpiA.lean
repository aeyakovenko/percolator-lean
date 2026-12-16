import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene

/-! # Compiled SPL Token `MintTo` (Op 7) CPI Invocation Prelude -/

namespace Percolator.Verify.TypedIncMintCpiA

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs

/-- Mirror of `CPI.cpiExecMintTo` (`LeanSVM/CPI.lean:120`) for definitional-equality proof replay. -/
def mirrorExecMintTo (tokProg : AccountView) (accs3Ptr : Ptr)
    (amount : UInt64) (signersPtr : Ptr) : SolanaM Unit := do
  let mint ← loadU64 accs3Ptr 0
  let dest ← loadU64 accs3Ptr 8
  let pdaAuthority ← loadU64 accs3Ptr 16
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 amount
  CPI.writeMeta metas mint 1 0
  CPI.writeMeta (metas + 16) dest 1 0
  CPI.writeMeta (metas + 32) pdaAuthority 0 1
  CPI.writeAccountInfo infos mint
  CPI.writeAccountInfo (infos + 56) dest
  CPI.writeAccountInfo (infos + 112) pdaAuthority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  let rc ← sysInvokeSignedC buf infos 3 signersPtr 1
  SolanaM.require (rc == 0) rc

theorem mirrorExecMintTo_prelude {tokProg accs3Ptr mint dest auth amount signersPtr : UInt64}
    {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 272 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs3Ptr = mint)
    (hAcc1 : s0.readU64 (accs3Ptr + 8) = dest)
    (hAcc2 : s0.readU64 (accs3Ptr + 16) = auth)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hOk : mirrorExecMintTo tokProg accs3Ptr amount signersPtr s0 = .ok () sPost) :
    ∃ (sPrep : SvmState) (proposedMem : UInt64 → UInt8),
      let b := s0.stackSp - 272
      (∀ x, ¬ inSpanNat b 272 x → sPrep.mem x = s0.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.stackSp = b ∧ sPrep.cpiHandler = defaultCpiHandler ∧
      sPrep.callerProgramId = s0.callerProgramId ∧ sPrep.slot = s0.slot ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sPost.stackSp = b ∧ sPost.cpiHandler = defaultCpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      let inv := decodeCpiInvocation sPrep.mem b (b + 88) 3 signersPtr 1
        sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
        sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
        sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧
      inv.dataPtr = b + 256 ∧ inv.dataLen = 9 ∧
      sPrep.mem (b + 256) = 7 ∧ memReadU64 sPrep.mem (b + 256 + 1) = amount ∧
      inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth] ∧
      (inv.metasPtr = b + 40 ∧ inv.metasLen = 3 ∧ inv.metasPtr ≠ 0 ∧
        memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr mint ∧
        memReadU64 sPrep.mem (inv.metasPtr + 16) = AccountView.keyPtr dest ∧
        memReadU64 sPrep.mem (inv.metasPtr + 16 + 16) = AccountView.keyPtr auth) ∧
      isSplTokenV1Inv sPrep.mem inv ∧
      defaultCpiHandler sPrep.mem inv = (0, proposedMem) ∧
      (∀ a : UInt64, sPost.mem a =
        if cpiAddrWritable sPrep.mem proposedMem inv a (cpiModeOf sPrep inv) then
          proposedMem a
        else sPrep.mem a) := by
  unfold mirrorExecMintTo at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v0, sL0, hL0, hOk⟩
  obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0
  rw [hsL0] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v1, sL1, hL1, hOk⟩
  obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1
  rw [hsL1] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v2, sL2, hL2, hOk⟩
  obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2
  rw [hsL2] at hOk
  rw [u64_add_0, hAcc0, hAcc1, hAcc2] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, s1, hAlloc, hOk⟩
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 272) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩
  have hsD0 := storeU8_ok_elim hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩
  have hsD1 := storeU64_ok_elim hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sPost', hSys, hReq⟩
  rcases require_ok_elim hReq with ⟨hRc0, hEqPost⟩
  subst hEqPost
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl,
    show (40 : UInt64) + 32 = 72 from rfl, show (88 : UInt64) + 56 = 144 from rfl,
    show (88 : UInt64) + 112 = 200 from rfl] at hM1 hM2 hI1 hI2
  have hBufNW : b.toNat + 272 ≤ STACK_MEM_HI.toNat := by omega
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hP : ∀ c : UInt64, c.toNat ≤ 272 → (b + c).toNat = b.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hNW : ∀ (c : UInt64) (w : Nat), c.toNat + w ≤ 272 → (b + c).toNat + w ≤ 2 ^ 64 := by
    intro c w hcw
    rw [hP c (by omega)]
    omega
  have h256 := ptr_add (b := b) 256 256 (by omega)
  have h257 : (b + 256 + 1).toNat = b.toNat + 257 := by
    rw [ptr_add 1 1 (by omega), h256]
  have hWData : ∀ x, ¬ inSpanNat (b + 256) 9 x → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, hsD0, hs1Eq, u64_add_0,
      mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by
        have := hin.1
        omega, by
        have := hin.2
        have : (8 : UInt64).toNat = 8 := rfl
        omega⟩),
      mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
        rw [h]
        exact Nat.le_refl _, by
        rw [h]
        omega⟩)]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 40 16 (by decide)) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 56 16 (by decide)) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 72 16 (by decide)) hM2
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (hNW 88 56 (by decide)) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (hNW 144 56 (by decide)) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (hNW 200 56 (by decide)) hI2
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 272 →
      ¬ inSpanNat b 272 x → ¬ inSpanNat (b + c) len x := fun c len x hcl hx hin =>
    hx ⟨by
      have := hin.1
      rw [hP c (by omega)] at this
      omega, by
      have := hin.2
      rw [hP c (by omega)] at this
      omega⟩
  have hPrepOut : ∀ x, ¬ inSpanNat b 272 x → sPrep.mem x = s0.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by
        unfold inSpanNat at hin
        omega⟩),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 200 51 x (by decide) hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 144 51 x (by decide) hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 88 51 x (by decide) hx),
      hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
      hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx),
      hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
      hWData x (hSub 256 9 x (by decide) hx)]
  have hAboveEq := stack_preserves_above_accLo hBufNW hPrepOut
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 272 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s0.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s0.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by
      unfold inSpanNat at hin
      rw [hP c (by omega)] at hin
      omega]
    exact h2 x hx
  have hAbvM2 := hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2
      (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2
        (stack_preserves_above_accLo (by omega) hWData)))
  have hAbvI0 := hStepAbv _ _ 88 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM2
  have hAbvI1 := hStepAbv _ _ 144 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat),
      c1.toNat + l1 ≤ 272 → c2.toNat + l2 ≤ 272 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
      ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
      unfold inSpanNat at hx hin
      rw [hP c1 (by omega)] at hx
      rw [hP c2 (by omega)] at hin
      omega
  have hDataEq : ∀ x, inSpanNat (b + 256) 9 x → sPrep.mem x = sD1.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hx hin
        omega),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 256 9 200 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 256 9 144 51 (by decide) (by decide) (by decide) x hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 256 9 88 51 (by decide) (by decide) (by decide) x hx),
      hS_M2.2.2.2.2.2.2.2 x (hRSub 256 9 72 10 (by decide) (by decide) (by decide) x hx),
      hS_M1.2.2.2.2.2.2.2 x (hRSub 256 9 56 10 (by decide) (by decide) (by decide) x hx),
      hS_M0.2.2.2.2.2.2.2 x (hRSub 256 9 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp7 : sPrep.mem (b + 256) = 7 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD1, hsD0, u64_add_0,
      mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
        unfold inSpan at hin
        omega), mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (b + 256 + 1) = amount := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      exact hDataEq x ⟨by omega, by omega⟩), hsD1, SvmState.readU64_writeU64_same]
  have hRS0 := accHeader_eq_of_above hMintLo (by omega) hAbvM2
  have hRS1 := accHeader_eq_of_above hDstLo (by omega) hAbvI0
  have hRS2 := accHeader_eq_of_above hAuthLo (by omega) hAbvI1
  have hIxMiss : ∀ (c : UInt64), 88 ≤ c.toNat → c.toNat + 51 ≤ 272 → ∀ x,
      inSpanNat (b + c) 51 x → ¬ inSpanNat b 40 x := fun c hc1 hc2 x hx hin => by
    unfold inSpanNat at hx hin
    rw [hP c (by omega)] at hx
    omega
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 88) (acc := mint)
    (Nat.lt_of_lt_of_le (by omega) (hNW 88 56 (by decide))) (fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 88 (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 51 200 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 51 144 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
    hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := s0) (ptr := b + 144) (acc := dest)
    (Nat.lt_of_lt_of_le (by omega) (hNW 144 56 (by decide))) (fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 144 (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 144 51 200 51 (by decide) (by decide) (by decide) x hx)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1) (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
  have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := s0) (ptr := b + 200) (acc := auth)
    (Nat.lt_of_lt_of_le (by omega) (hNW 200 56 (by decide)))
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 200 (by decide) (by decide) x hx))
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
    hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  obtain ⟨_, _, _, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, hSlotPost, hMemPost, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 88) 3 signersPtr 1 sPrep sPost hSys
  have hPrepSp : sPrep.stackSp = b := by
    rw [hS_Ix.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M2.1, hS_M1.1, hS_M0.1, hsD1, hsD0, hs1Eq]
    rfl
  have hPrepHand : sPrep.cpiHandler = defaultCpiHandler := by
    rw [hS_Ix.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hsD1, hsD0, hs1Eq]
    exact hHand
  have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by
    rw [hS_Ix.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1,
      hsD1, hsD0, hs1Eq]
    rfl
  have hPrepSlot : sPrep.slot = s0.slot := by
    rw [writeInstruction_slot hIx, writeAccountInfo_slot hI2, writeAccountInfo_slot hI1,
      writeAccountInfo_slot hI0, writeMeta_slot hM2, writeMeta_slot hM1, writeMeta_slot hM0, hsD1, hsD0, hs1Eq]
    rfl
  have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI2,
      writeAccountInfo_callerSlotPrivileges hI1, writeAccountInfo_callerSlotPrivileges hI0,
      writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
      writeMeta_callerSlotPrivileges hM0, hsD1, hsD0, hs1Eq]
    rfl
  let inv := decodeCpiInvocation sPrep.mem b (b + 88) 3 signersPtr 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvMPtr : inv.metasPtr = b + 40 := by
    change memReadU64 sPrep.mem (b + 8) = b + 40
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 3 := by
    change memReadU64 sPrep.mem (b + 16) = 3
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.1
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h
    have := congrArg UInt64.toNat h
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hP 40 (by decide), h40] at this
    change b.toNat + 40 = 0 at this
    omega
  have hMetaSpan : ∀ (c : UInt64) (hc : 40 ≤ c.toNat ∧ c.toNat + 10 ≤ 272) (x : UInt64),
      inSpan (b + c) 8 x → inSpanNat (b + c) 10 x := fun c hc x hx => by
    unfold inSpan at hx
    unfold inSpanNat
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hMetaRead0 : memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr mint := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    have h40 : (40 : UInt64).toNat = 40 := rfl
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM0)
      (by
        rw [hP 40 (by decide)]
        omega)
      fun x hx => ?_).trans hS_M0.2.2.2.2.1
    have hx10 := hMetaSpan 40 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 40 (by decide)] at hx10
          omega),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 200 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 144 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 88 51 (by decide) (by decide) (by decide) x hx10),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 40 10 72 10 (by decide) (by decide) (by decide) x hx10),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 40 10 56 10 (by decide) (by decide) (by decide) x hx10)]
  have hMetaRead1 : memReadU64 sPrep.mem (inv.metasPtr + 16) = AccountView.keyPtr dest := by
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rw [hInvMPtr, show b + 40 + 16 = b + 56 by
        simp only [u64_add_assoc]
        rfl,
      memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM1)
      (by
        rw [hP 56 (by decide)]
        omega)
      fun x hx => ?_).trans hS_M1.2.2.2.2.1
    have hx10 := hMetaSpan 56 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 56 (by decide)] at hx10
          omega),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 200 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 144 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 88 51 (by decide) (by decide) (by decide) x hx10),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 56 10 72 10 (by decide) (by decide) (by decide) x hx10)]
  have hMetaRead2 : memReadU64 sPrep.mem (inv.metasPtr + 16 + 16) = AccountView.keyPtr auth := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [hInvMPtr, show b + 40 + 16 + 16 = b + 72 by
        simp only [u64_add_assoc]
        rfl,
      memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM2)
      (by
        rw [hP 72 (by decide)]
        omega)
      fun x hx => ?_).trans hS_M2.2.2.2.2.1
    have hx10 := hMetaSpan 72 (by decide) x hx
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hx10 hin
          rw [hP 72 (by decide)] at hx10
          omega),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 200 51 (by decide) (by decide) (by decide) x hx10),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 144 51 (by decide) (by decide) (by decide) x hx10),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 88 51 (by decide) (by decide) (by decide) x hx10)]
  have hInvDP : inv.dataPtr = b + 256 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 9 := hS_Ix.2.2.2.2.2.2.2.2.1
  have hInvInfos : inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth] := by
    show decodeCpiInfos sPrep.mem (b + 88) 3 = _
    unfold decodeCpiInfos
    rw [hInfo0, show b + 88 + 56 = b + 144 by
      rw [u64_add_assoc]
      rfl]
    unfold decodeCpiInfos
    rw [hInfo1, show b + 144 + 56 = b + 200 by
      rw [u64_add_assoc]
      rfl]
    unfold decodeCpiInfos
    rw [hInfo2]
    rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hK := pk_eq_abv (AccountView.keyPtr tokProg) (by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega)]
      omega) (by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega)]
      omega) hAboveEq
    exact hK.trans hTokId
  rw [hPrepHand] at hHandCall
  subst hBufEq
  exact ⟨sPrep, proposedMem, hPrepOut, hAboveEq, hPrepSp, hPrepHand, hPrepCaller, hPrepSlot,
    hPrepPriv, hSpPost.trans hPrepSp, hHandPost.trans hPrepHand, hCallerPost.trans hPrepCaller,
    hSlotPost.trans hPrepSlot, hInvProg, hInvDP, hInvDL, hOp7, hAmt, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMetaRead0, hMetaRead1, hMetaRead2⟩, hProgSpl,
    hHandCall, hMemPost⟩

end Percolator.Verify.TypedIncMintCpiA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintCpiA."
