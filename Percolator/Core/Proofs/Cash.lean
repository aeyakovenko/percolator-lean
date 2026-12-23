import Percolator.Core.Audit.Withdraw
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
Shared facts about a handler that first writes its records and then pays with SPL Token: who may spend from the paying
account, which bytes the writes change, and that the token accounts are as before when the payment starts.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

/-! ### Who may spend from the paying account -/

private theorem defaultCpi_spl_auth {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
        (memReadU32 mem (src.dataPtr + 72) ≠ 1 ∨ memEq32 mem (src.dataPtr + 76) auth.keyPtr = false)) ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧
        memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
        memReadU64 mem (inv.dataPtr + 1) ≤ memReadU64 mem (src.dataPtr + 121)) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hIsTok :
      (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
        memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
        memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
        memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hLen1 : ¬ inv.dataLen < 1 := by
    have hL := UInt64.le_iff_toNat_le.mp hLen
    intro hBad
    have hLt := UInt64.lt_iff_toNat_lt.mp hBad
    change inv.dataLen.toNat < 1 at hLt
    change 10 ≤ inv.dataLen.toNat at hL
    omega
  have hLen10 : ¬ inv.dataLen < 10 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk
    cases hOk
  simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
      cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
      (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
      memEq32 mem src.dataPtr dst.dataPtr)) = true
  · simp only [hVABad, ↓reduceIte] at hOk
    cases hOk
  simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) !=
      (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
  · simp only [hNatMis, ↓reduceIte] at hOk
    cases hOk
  simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNoAuth : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr then
      decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
  · simp only [hNoAuth, ↓reduceIte] at hOk
    cases hOk
  have hCond : (if memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr then
      decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = true := by
    by_cases hT : (if memReadU32 mem (src.dataPtr + 72) == 1 &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr then
        decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
        else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = true
    · exact hT
    · exfalso
      apply hNoAuth
      have hF := Bool.eq_false_iff.mpr hT
      rw [hF]
      rfl
  by_cases hDel : (memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
  · simp only [hDel, ↓reduceIte] at hCond
    obtain ⟨hOpt, hKey⟩ := Bool.and_eq_true_iff.mp hDel
    exact Or.inr ⟨beq_iff_eq.mp hOpt, hKey, of_decide_eq_true hCond⟩
  · simp only [hDel, Bool.false_eq_true, ↓reduceIte] at hCond
    refine Or.inl ⟨hCond, ?_⟩
    by_cases hOpt : memReadU32 mem (src.dataPtr + 72) = 1
    · right
      cases hKey : memEq32 mem (src.dataPtr + 76) auth.keyPtr
      · rfl
      · exfalso
        exact hDel (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hOpt, hKey⟩)
    · exact Or.inl hOpt

theorem cash_spl_auth_of_xfer {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid 7}
    (nd : ∀ i, b.nonDup i = true) (hTok : b.key 6 = splTokenProgId)
    {amt : UInt64} {dec : UInt8} {sMid post : SvmState}
    (fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]))
    (hHand : sMid.cpiHandler = defaultCpiHandler)
    (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec sMid = .ok () post) :
    ((b.acct 3).splOwner = b.key 2 ∧
      ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
      ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
       amt ≤ (b.acct 3).splDelegatedAmount) := by
  have hCtx := AgaveAuto.TransferContext.of_bundle
    (b := b) (dirty := [1, 0]) ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, hTok⟩ fw
  have geo := (SplTransferAuto.TransferGeometry.of_context hCtx).1
  have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec sMid =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (b.slotPtr 3)
        storeU64 accs4 8 (b.slotPtr 4)
        storeU64 accs4 16 (b.slotPtr 5)
        storeU64 accs4 24 (b.slotPtr 2)
        SplTokenSpecs.mirrorExecTransferChecked (b.slotPtr 6) accs4 amt dec 0) sMid := rfl
  rw [hDef] at hXfer
  rcases (bind_ok_iff ..).mp hXfer with ⟨a, s1, hAlloc, hXfer⟩
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have ⟨hA4, hA4Hi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s2, hW0, hXfer⟩
  have hs2 := SplTokenSpecs.storeU64_ok_elim hW0
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s3, hW1, hXfer⟩
  have hs3 := SplTokenSpecs.storeU64_ok_elim hW1
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s4, hW2, hXfer⟩
  have hs4 := SplTokenSpecs.storeU64_ok_elim hW2
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, sA, hW3, hExec⟩
  have hsA := SplTokenSpecs.storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 2⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := SplTokenSpecs.store4_u64_spec (a := a) (v0 := b.slotPtr 3) (v1 := b.slotPtr 4)
    (v2 := b.slotPtr 5) (v3 := b.slotPtr 2) (s := s1) (by omega)
  have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sMid.mem x := fun x hx => by
    rw [hsAEq, SplTokenSpecs.stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hSpA : sA.stackSp = a := by
    rw [hsAEq, hs1]
    rfl
  have hHandA : sA.cpiHandler = defaultCpiHandler := by
    rw [hsAEq, hs1]
    exact hHand
  have hTokLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 6).toNat := geo.tokenLo
  have hTokE : (b.slotPtr 6).toNat + 88 < 2 ^ 64 := geo.tokenEnd
  have hSrcLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := geo.srcLo
  have hSrcE : (b.slotPtr 3).toNat + 88 + (sMid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 :=
    geo.srcEnd
  have hDstLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat := geo.dstLo
  have hDstE : (b.slotPtr 5).toNat + 88 + (sMid.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 :=
    geo.dstEnd
  have hAuthLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := geo.authorityLo
  have hAuthE : (b.slotPtr 2).toNat + 88 < 2 ^ 64 := geo.authorityEnd
  have hTokIdA : accKey sA (b.slotPtr 6) = splTokenProgId :=
    (SplTokenSpecs.key_eq_abv _ hTokLo hTokE hAbvA).trans geo.tokenId
  obtain ⟨sPrep, _, _, proposedMem, _, _, _, hAboveEq, _, _, _, _, _, _, _, _, _, hInvDP, hInvDL, hOp12, hAmt,
    hInvInfos, ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, _⟩ :=
    SplTokenSpecs.mirrorExecTransferChecked_base (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      (source := b.slotPtr 3) (mint := b.slotPtr 4) (dest := b.slotPtr 5) (authority := b.slotPtr 2)
      hHandA
      (by
        rw [hSpA]
        omega)
      (by
        rw [hSpA]
        omega)
      (hsAEq ▸ hS4.1) (hsAEq ▸ hS4.2.1) (hsAEq ▸ hS4.2.2.1) (hsAEq ▸ hS4.2.2.2.1)
      hTokLo (by omega) hTokIdA hSrcLo (by omega) hDstLo (by omega) hExec
  obtain ⟨dst', auth', _, _, _, _, hAuthKey, hInvRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem _ _ _ _ _
      hProgSpl
      (by
        rw [hInvDL]
        decide)
      (by
        rw [hInvDP]
        exact hOp12)
      hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hInvMPtr]
        exact hMR0)
      (by
        rw [hInvMPtr]
        exact hMR1)
      (by
        rw [hInvMPtr]
        exact hMR2)
      (by
        rw [hInvMPtr]
        exact hMR3)
      hDefOk
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem _ _ _ dst' auth' []
    hProgSpl
    (by
      rw [hInvDL]
      decide)
    (by
      rw [hInvDP]
      exact hOp12)
    hInvRes hDefOk
  have hSrcLenMid : sMid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    have hL : sA.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := hTC.2.2.2.2.2.2.1
    have h80 : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    rw [← SplTokenSpecs.u64_eq_abv _ (by omega) (by omega) hAbvA]
    exact hL
  have hSrcSz : (b.acct 3).data.size = 165 :=
    (AgaveAuto.readAccDataLen_of_dataFrame (b := b) (dirty := [1, 0]) fw (nd 3)).symm.trans
      (congrArg UInt64.toNat hSrcLenMid)
  have hRaw := defaultCpi_spl_auth hProgSpl
    (by
      rw [hInvDL]
      decide)
    (by
      rw [hInvDP]
      exact hOp12)
    hInvRes hDefOk
  rw [hInvDP, hAmt] at hRaw
  have hAbvMid : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = sMid.mem x :=
    fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
  have hSrcD : (b.dataPtr 3).toNat = (b.slotPtr 3).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hSrc165 : (b.slotPtr 3).toNat + 253 < 2 ^ 64 := by
    rw [hSrcLenMid] at hSrcE
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hAuthKey0 : readPubkey sPrep auth'.keyPtr = b.key 2 := by
    have hEq := (memEq32_iff_readPubkey sPrep auth'.keyPtr (AccountView.keyPtr (b.slotPtr 2))).mp hAuthKey
    have hK2 := SplTokenSpecs.key_eq_abv (b.slotPtr 2) hAuthLo hAuthE hAbvMid
    have hMidK2 := (b.slot_hdr_info_of_unchanged (nd 2) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 2))).1
    exact hEq.trans (hK2.trans hMidK2)
  have hFacts3 := ConstructiveChainAuto.slotFacts b (k := 3) (by decide) (nd 3)
  have hSrcSz3 : (b.acct ⟨3, by decide⟩).data.size = 165 := hSrcSz
  have hSrcSz3' : (b.acct 3).data.size = 165 := hSrcSz
  have h3Clean : ∀ x, inSpanNat (b.dataPtr 3) 165 x → sMid.mem x = b.sPre.mem x := fun x hx =>
    (AgaveAuto.cleanSlot_unchanged fw
      (FrameAuto.slot_data_span (b := b) (i := 3) (w := 165) (nd 3)
        (Nat.le_trans (by
          rw [hSrcSz3']
          decide) (Nat.le_add_right _ _))) (nd 3) (by decide) x hx).symm
  have h3MidEq : ∀ x, inSpanNat (b.dataPtr 3) 165 x → sPrep.mem x = b.sPre.mem x := fun x hx =>
    (hAbvMid x (Nat.le_trans hSrcLo (Nat.le_trans (by omega : (b.slotPtr 3).toNat ≤ (b.dataPtr 3).toNat)
      hx.1))).trans (h3Clean x hx)
  have hRead3U32 (off : UInt64) (hOff : off.toNat + 4 ≤ 165) :
      sPrep.readU32 (b.dataPtr 3 + off) = b.sPre.readU32 (b.dataPtr 3 + off) := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hAdd : (b.dataPtr 3 + off).toNat = (b.dataPtr 3).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x hx =>
      h3MidEq x ⟨by
        have := hx.1
        omega, by
        have := hx.2
        omega⟩
  have hRead3U64 (off : UInt64) (hOff : off.toNat + 8 ≤ 165) :
      sPrep.readU64 (b.dataPtr 3 + off) = b.sPre.readU64 (b.dataPtr 3 + off) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (b.dataPtr 3 + off).toNat = (b.dataPtr 3).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      h3MidEq x ⟨by
        have := hx.1
        omega, by
        have := hx.2
        omega⟩
  have hRead3Pk (off : UInt64) (hOff : off.toNat + 32 ≤ 165) :
      readPubkey sPrep (b.dataPtr 3 + off) = readPubkey b.sPre (b.dataPtr 3 + off) := by
    have h32' : (32 : UInt64).toNat = 32 := rfl
    have hAdd : (b.dataPtr 3 + off).toNat = (b.dataPtr 3).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      h3MidEq x ⟨by
        have := hx.1
        omega, by
        have := hx.2
        omega⟩
  have hOptEq : sPrep.readU32 (b.dataPtr 3 + 72) = (b.acct 3).splDelegateOpt :=
    (hRead3U32 72 (by decide)).trans (hFacts3.readU32 72 (by
      rw [hSrcSz3]
      decide))
  have hDelPkEq : readPubkey sPrep (b.dataPtr 3 + 76) = (b.acct 3).splDelegate :=
    (hRead3Pk 76 (by decide)).trans (hFacts3.readPubkey 76 (by
      rw [hSrcSz3]
      decide))
  rcases hRaw with ⟨hOwn, hNotDel⟩ | ⟨hOpt, hDel, hDelAmt⟩
  · left
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hOwn
    have h2 : readPubkey sPrep (b.dataPtr 3 + 32) = (b.acct 3).splOwner :=
      (hRead3Pk 32 (by decide)).trans (hFacts3.readPubkey 32 (by
        rw [hSrcSz3]
        decide))
    refine ⟨h2.symm.trans (h1.trans hAuthKey0), ?_⟩
    rcases hNotDel with hOptNe | hDelNe
    · exact Or.inl (fun h => hOptNe (hOptEq.trans h))
    · exact Or.inr (fun h => Bool.false_ne_true (hDelNe.symm.trans
        ((memEq32_iff_readPubkey sPrep _ _).mpr (hDelPkEq.trans (h.trans hAuthKey0.symm)))))
  · right
    have hAmt0 : amt ≤ (b.acct 3).splDelegatedAmount := by
      have h1 : sPrep.readU64 (b.dataPtr 3 + 121) = (b.acct 3).splDelegatedAmount :=
        (hRead3U64 121 (by decide)).trans (hFacts3.readU64 121 (by
          rw [hSrcSz3]
          decide))
      rw [← h1]
      exact hDelAmt
    exact ⟨hOptEq.symm.trans hOpt,
      hDelPkEq.symm.trans (((memEq32_iff_readPubkey sPrep _ _).mp hDel).trans hAuthKey0), hAmt0⟩

/-! ### The writes, and the payment after them -/

theorem cash_fw_of_stores {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid 7}
    (nd : ∀ i, b.nonDup i = true)
    {stSz stOff dexOff v1 v2 v3 : UInt64} {s0 s1 s2 sMid : SvmState}
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 stSz)
    (hStFit : stOff.toNat + 8 ≤ stSz.toNat) (hDexFit : dexOff.toNat + 8 ≤ Dex.size.toNat)
    (hs0 : s0 = withFrame .empty (b.sPreCpi defaultCpiHandler))
    (hSt1 : storeU64 (b.dataPtr 1) stOff v1 s0 = .ok () s1)
    (hSt2 : storeU64 (b.dataPtr 0) dexOff v2 s1 = .ok () s2)
    (hSt3 : storeU64 (b.dataPtr 0) Dex.vaultBalanceOff v3 s2 = .ok () sMid) :
    MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := by
  have hNW1 : (b.dataPtr 1 + stOff).toNat + 8 ≤ 2 ^ 64 := by
    have hSp : (b.dataPtr 1).toNat + stSz.toNat < 2 ^ 64 := a.span.2
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNW2 : (b.dataPtr 0 + dexOff).toNat + 8 ≤ 2 ^ 64 := by
    have hSp : (b.dataPtr 0).toNat + Dex.size.toNat < 2 ^ 64 := d.span.2
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNW3 : (b.dataPtr 0 + Dex.vaultBalanceOff).toNat + 8 ≤ 2 ^ 64 := by
    have hSp : (b.dataPtr 0).toNat + Dex.size.toNat < 2 ^ 64 := d.span.2
    have hVb : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hW1 : StructMemWrites (b.dataPtr 1) [⟨stOff, 8⟩] s0 s1 :=
    StructMemWrites.storeU64 hNW1 hSt1
  have hW2 : StructMemWrites (b.dataPtr 0) [⟨dexOff, 8⟩] s1 s2 :=
    StructMemWrites.storeU64 hNW2 hSt2
  have hW3 : StructMemWrites (b.dataPtr 0) [⟨Dex.vaultBalanceOff, 8⟩] s2 sMid :=
    StructMemWrites.storeU64 hNW3 hSt3
  have f1 : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits hStFit hW1
  have f2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits hDexFit hW2
  have f3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
  exact fun x hnot =>
    (writes_join f1 (f2.trans_same f3) x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem defaultCpiHandler) x)

theorem writeU64_dirty_step {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {k : Fin ms.length} {off sz v : UInt64} {s : SvmState}
    (hSz : sz.toNat ≤ (S.slots.acct k).data.size) (hOff : off.toNat + 8 ≤ sz.toNat) :
    MemStackOr s (s.writeU64 (S.slots.dataPtr k + off) v) (TxCommitFrame.dirtyData S.slots [k]) := by
  have hSub := FrameAuto.slot_data_span (b := S.slots) (i := k) (w := sz) (S.nonDup k)
    (Nat.le_trans hSz (Nat.le_add_right _ _))
  have hSpan : SpanValid (S.slots.dataPtr k) sz := FrameAuto.slot_spanValid hSub (S.nonDup k)
  have hSpan' := hSpan.2
  have hNW : (S.slots.dataPtr k + off).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact S.slots.dirty_of_fieldWrite (S.nonDup k) (by simp) hSpan hSz hOff
    (StructMemWrites.writeU64 s (S.slots.dataPtr k) off v hNW)

theorem transferInputs_canonical_after {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {t : SvmState} {dirty : List (Fin ms.length)}
    (S : LocalTxSetup c ms sg ix pid) {tok src mint dst auth : Fin ms.length}
    {amount : UInt64} {dec : UInt8}
    (I : TransferInputs S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount dec)
    (srcData : (S.slots.acct src).executable = false) (dstData : (S.slots.acct dst).executable = false)
    {m : UInt64 → UInt8} {sp : UInt64} (plain : t = { S.slots.sPre with mem := m, stackSp := sp })
    (frame : MemStackOr S.slots.sPre t (TxCommitFrame.dirtyData S.slots dirty))
    (clean : ∀ i ∈ [tok, src, mint, dst, auth], i ∉ dirty) :
    TransferInputs t (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount dec := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at clean
  obtain ⟨cT, cS, cM, cD, cA⟩ := clean
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mD, vS, dS, vM, dM, vA, vP, vN, dN, vDel, bV, bD⟩ :=
    SplTransport.acct_reads (slot_window_kept S frame cT (w := 88) (by decide))
      (slot_window_kept S frame cS (w := 253) (by decide)) (slot_window_kept S frame cM (w := 170) (by decide))
      (slot_window_kept S frame cD (w := 253) (by decide)) (slot_window_kept S frame cA (w := 88) (by decide))
      I.tokenSpan I.sourceSpan I.mintSpan I.destSpan I.authoritySpan
  have M : t.cpiHandler = S.slots.sPre.cpiHandler ∧ t.txDataAllocated = S.slots.sPre.txDataAllocated ∧
      t.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧ t.cpiBaselineMem = none ∧
      t.linkedCalleeProgs = S.slots.sPre.linkedCalleeProgs ∧
      t.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := by
    subst plain
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have slot (i : Fin ms.length) (w : Bool) (exec : (!w || !(S.slots.acct i).executable) = true) :
      AgaveAuto.CallerSlotConsistent t (S.slots.slotPtr i) w :=
    (CpiCallerTransport.callerSlotCert_of_serialized S.slots (S.nonDup i) exec).of_memStackOr M.2.2.2.2.2 frame
      fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots S.slots hx
  have ca (a : AccountView) (h : CallerAccount S.slots.sPre a) : CallerAccount t a := by
    unfold CallerAccount at h ⊢
    rw [M.2.2.1]
    exact h
  have hKeyEq : ∀ a ∈ [S.slots.slotPtr src, S.slots.slotPtr mint, S.slots.slotPtr dst, S.slots.slotPtr auth],
      accKey t a = accKey S.slots.sPre a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact kV
    · exact kM
    · exact kD
    · exact kA
  exact
    { handler := M.1.trans I.handler, budget := M.2.1.symm ▸ I.budget, tokenSpan := I.tokenSpan
      sourceSpan := I.sourceSpan, mintSpan := I.mintSpan, destSpan := I.destSpan, authoritySpan := I.authoritySpan
      tokenKey := kT.trans I.tokenKey, sourceOwner := oV.trans I.sourceOwner, mintOwner := oM.trans I.mintOwner
      destOwner := oD.trans I.destOwner, sourceSize := zV.trans I.sourceSize, mintSize := zM.trans I.mintSize
      destSize := zD.trans I.destSize, mintInitialized := mI.trans I.mintInitialized
      sourceWritable := (CpiCallerTransport.accCallerWritable_of_mem_eq M.2.2.1 wV).trans I.sourceWritable
      destWritable := (CpiCallerTransport.accCallerWritable_of_mem_eq M.2.2.1 wD).trans I.destWritable
      mintDecimals := mD.trans I.mintDecimals, sourceInitialized := vS.trans I.sourceInitialized
      destInitialized := dS.trans I.destInitialized, sourceMint := vM.trans (I.sourceMint.trans kM.symm)
      destMint := dM.trans (I.destMint.trans kM.symm), sourceNonNative := vN.trans I.sourceNonNative
      destNonNative := dN.trans I.destNonNative, sourceAuthority := vA.trans (I.sourceAuthority.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact I.noMatchingDelegate
      distinct := by
        rw [kV, kD]
        exact I.distinct
      canonical := fun a ha b hb hEq => I.canonical a ha b hb ((hKeyEq a ha).symm.trans (hEq.trans (hKeyEq b hb)))
      balanceDisjoint := I.balanceDisjoint, srcDstDisjoint := I.srcDstDisjoint, debit := bV.symm ▸ I.debit
      credit := bD.symm ▸ I.credit, baseline := fun h => absurd h (by simp [M.2.2.2.1])
      directMode := by
        rw [M.2.2.2.2.1]
        exact I.directMode
      callerSlots := fun a ha => ca a (I.callerSlots a ha), sourceSlotOk := slot src true (by simp [srcData])
      mintSlotOk := slot mint false rfl, destSlotOk := slot dst true (by simp [dstData])
      authSlotOk := slot auth false rfl }

theorem writeU64_plain {s t : SvmState} {a v : UInt64} (h : t = s.writeU64 a v) :
    t = { s with mem := t.mem, stackSp := s.stackSp } := by
  subst h
  rfl

theorem wordStores_cons (base off v : UInt64) (rest : Contract.Words) (k : SolanaM Unit) (s : SvmState) :
    wordStores base ((off, v) :: rest) k s =
      wordStores base rest k (s.writeU64 (base + off) v) := rfl

theorem wordStores_nil (base : UInt64) (k : SolanaM Unit) (s : SvmState) :
    wordStores base [] k s = k s := rfl

end Percolator.Core.Proofs
