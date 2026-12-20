import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.BufferAndIns
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.BufferAndIns

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for the 4 remaining
`Percolator.Core.VaultOps` opcodes — with ZERO shadow `VerifiedCpiHandler2` handlers:
- Op 9 (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`)
- Op 24 (`IxOp.depositBuffer`, `VaultOps.handleDepositBuffer`)
- Op 25 (`IxOp.withdrawBuffer`, `VaultOps.handleWithdrawBuffer`)
- Op 21 (`IxOp.claimReward`, `VaultOps.handleClaimReward`)

Reuses `AbstractVaultSpecsCollateral` (`handleWithdrawInsurance_gen`, `handleDepositBuffer_gen_noWrap`,
`handleWithdrawBuffer_gen`, `handleClaimReward_complete`), `PromiseCoreDebitFwd` (`reaches_transfer`),
`PromiseCoreFlatWithdrawFwd`, `SplTokenSpecs.mirrorExecTransferChecked_base`, and `Core.Abi.BufferAndIns`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl (dexSolvent amountIx)
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

/-! ### 1. Shared Dispatch, Solvency & Tightened SPL Delegate Authority Helpers -/

private theorem dispatch_route_op {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO
        (serializeTx c ms sg ix pid) :=
  Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos

private theorem dispatch_op9_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawInsurance ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [dispatch_route_op S hPos, hOp]
  rfl

private theorem dispatch_op24_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositBuffer) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleDepositBuffer ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [dispatch_route_op S hPos, hOp]
  rfl

private theorem dispatch_op25_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawBuffer) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawBuffer ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [dispatch_route_op S hPos, hOp]
  rfl

private theorem dispatch_op21_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.claimReward) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleClaimReward ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [dispatch_route_op S hPos, hOp]
  rfl

private theorem coreOk_of_dispatch_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    coreOk c pid ms sg ix = true := by
  unfold coreOk Contract.succeeded
  rw [h]

private theorem coreOk_exists_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hOk : coreOk c pid ms sg ix = true) :
    ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold coreOk Contract.succeeded at hOk
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    rw [hR] at hOk
    cases hOk
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩

private theorem reject_of_no_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hFail : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  cases hRes : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hRes (hFail post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hRes], by simp [runCore, executeChainTxn, hRes]⟩

private theorem vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem serializeTx_eq_withCpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    serializeTx c ms sg ix pid = serializeTxWithCpi c ms sg ix pid defaultCpiHandler :=
  rfl

private theorem withFrame_empty_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = serializeTx c ms sg ix pid :=
  rfl

private theorem dexSolvent_sub_insurance {d : Dex} {amt : UInt64}
    (hI : amt ≤ d.totalInsurance) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hI, UInt64.toNat_sub_of_le _ _ hV]
  have hIN := UInt64.le_iff_toNat_le.mp hI
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

private theorem dexSolvent_add_buffer {d : Dex} {amt : UInt64}
    (hB : d.totalBuffer.toNat + amt.toNat < 2 ^ 64) (hV : d.vaultBalance.toNat + amt.toNat < 2 ^ 64)
    (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [u64_add_toNat_noWrap hB, u64_add_toNat_noWrap hV]
  omega

private theorem dexSolvent_sub_buffer {d : Dex} {amt : UInt64}
    (hB : amt ≤ d.totalBuffer) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hB, UInt64.toNat_sub_of_le _ _ hV]
  have hBN := UInt64.le_iff_toNat_le.mp hB
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

private theorem dexSolvent_sub_rewards {d : Dex} {amt : UInt64}
    (hR : amt ≤ d.totalRewards) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hR, UInt64.toNat_sub_of_le _ _ hV]
  have hRN := UInt64.le_iff_toNat_le.mp hR
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

/-- Exact owner-or-matching-delegate check directly from `defaultCpiHandler` on SPL Token v1 `TransferChecked`. -/
private theorem defaultCpiHandler_splTransferChecked_tight_auth
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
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

/-- Tightened classic-SPL user-signed transfer authority matching exact SPL delegate precedence. -/
private theorem tokenTransferChecked_tight_auth {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : Slots c ms sg ix pid) (nd : ∀ i, b.nonDup i = true)
    (hTok : b.key 6 = splTokenProgId) {amt : UInt64} {dec : UInt8} {t : SvmState}
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec (withFrame .empty (b.sPreCpi defaultCpiHandler)) = .ok () t) :
    ((b.acct 3).splOwner = b.key 2 ∧
        ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
      ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
        amt ≤ (b.acct 3).splDelegatedAmount) := by
  have hPre : MemStackOr b.sPre (withFrame .empty (b.sPreCpi defaultCpiHandler))
      (TxCommitFrame.dirtyData b []) := fun _ _ => rfl
  have hCtx := AgaveAuto.TransferContext.of_bundle
    ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, hTok⟩ hPre
  have hGeo : SplTransferAuto.TransferGeometry (withFrame .empty (b.sPreCpi defaultCpiHandler))
      (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2) :=
    (SplTransferAuto.TransferGeometry.of_context hCtx).1
  have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec (withFrame .empty (b.sPreCpi defaultCpiHandler)) =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (b.slotPtr 3)
        storeU64 accs4 8 (b.slotPtr 4)
        storeU64 accs4 16 (b.slotPtr 5)
        storeU64 accs4 24 (b.slotPtr 2)
        mirrorExecTransferChecked (b.slotPtr 6) accs4 amt dec 0)
        (withFrame .empty (b.sPreCpi defaultCpiHandler)) := rfl
  rw [hDef] at hXfer
  rcases (bind_ok_iff _ _ _ _ _).mp hXfer with ⟨a, s1, hAlloc, hXfer⟩
  have hSp0 : (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp = STACK_MEM_HI :=
    (serializeTx_resets_runtime c ms sg ix pid).1
  have hSpLo32 : 32 ≤ (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp.toNat := by
    rw [hSp0]
    decide
  have hSpHi : (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp0]
    exact Nat.le_refl _
  have ⟨hA4, hA4Sum, hs1⟩ := stackAlloc_ok (n := 32) (by decide) hSpLo32 hAlloc
  have h32Nat : (32 : UInt64).toNat = 32 := rfl
  have hA4Hi : a.toNat + 32 ≤ STACK_MEM_HI.toNat := by
    rw [hSp0, h32Nat] at hA4Sum
    exact Nat.le_of_eq hA4Sum
  rcases (bind_ok_iff _ _ _ _ _).mp hXfer with ⟨_, s2, hW0, hXfer⟩
  have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hXfer with ⟨_, s3, hW1, hXfer⟩
  have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hXfer with ⟨_, s4, hW2, hXfer⟩
  have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hXfer with ⟨_, sA, hW3, hExec⟩
  have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 2⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr 3) (v1 := b.slotPtr 4)
    (v2 := b.slotPtr 5) (v3 := b.slotPtr 2) (s := s1) (by
      have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega)
  have hSpSA : sA.stackSp = a := by
    rw [hsAEq, hs1]
    rfl
  have hStackLo : 344 ≤ sA.stackSp.toNat := by
    rw [hSpSA, hA4, hSp0]
    decide
  have hStackHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpSA]
    omega
  have hAbvA : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = b.sPre.mem x := by
    intro x hx
    rw [hsAEq, stack_preserves_above_accLo hA4Hi hS4.2.2.2.2 x hx, hs1]
    rfl
  have hTokEnd := hGeo.tokenEnd
  have hSrcEnd0 := hGeo.srcEnd
  have hDstEnd0 := hGeo.dstEnd
  have hMintEnd := hGeo.mintEnd
  have hAuthEnd := hGeo.authorityEnd
  have hTokIdA : accKey sA (b.slotPtr 6) = splTokenProgId := by
    have hK := hGeo.tokenId
    have hKp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
    unfold accKey at hK ⊢
    rw [readPubkey_eq_of_memEqRange (s1 := sA) (s2 := withFrame .empty (b.sPreCpi defaultCpiHandler))
      (by omega) (fun x hx => hAbvA x (by
        have := hGeo.tokenLo
        have h32 : (32 : UInt64).toNat = 32 := rfl
        unfold inSpan at hx
        omega))]
    exact hK
  obtain ⟨sPrep, sI0, sI2, proposedMem, hAbvI0, hAbvI2, _, hAboveEq, _, _, _, _,
    _, _, _, _, _, hInvDP, hInvDL, hOp12, hAmtEq, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, _⟩ :=
    mirrorExecTransferChecked_base (mint := b.slotPtr 4) (authority := b.slotPtr 2)
      (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      (by
        rw [hsAEq, hs1]
        rfl) hStackLo hStackHi
      (by
        rw [hsAEq]
        exact hS4.1)
      (by
        rw [hsAEq]
        exact hS4.2.1)
      (by
        rw [hsAEq]
        exact hS4.2.2.1)
      (by
        rw [hsAEq]
        exact hS4.2.2.2.1)
      hGeo.tokenLo (Nat.le_of_lt hTokEnd) hTokIdA
      hGeo.srcLo (by omega) hGeo.dstLo (by omega) hExec
  have hRS1 := accHeader_eq_of_above hGeo.mintLo (by omega) hAbvI0
  have hRS3 := accHeader_eq_of_above hGeo.authorityLo (by omega) hAbvI2
  dsimp only [tcInfo] at hInvInfos
  rw [hRS1.1, hRS1.2.1, hRS1.2.2, hRS3.1, hRS3.2.1, hRS3.2.2] at hInvInfos
  have hInvDL10 : (decodeCpiInvocation sPrep.mem (sA.stackSp - 344) (sA.stackSp - 344 + 104) 4 0
      (if (0 : UInt64) == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
      sPrep.callerSlotPrivileges sPrep.slot sPrep.epochStartTimestamp sPrep.epoch
      sPrep.leaderScheduleEpoch sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens).dataLen ≥ 10 := by
    rw [hInvDL]
    decide
  have hInvOp12 : sPrep.mem (decodeCpiInvocation sPrep.mem (sA.stackSp - 344) (sA.stackSp - 344 + 104) 4 0
      (if (0 : UInt64) == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
      sPrep.callerSlotPrivileges sPrep.slot sPrep.epochStartTimestamp sPrep.epoch
      sPrep.leaderScheduleEpoch sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens).dataPtr = 12 := by
    rw [hInvDP]
    exact hOp12
  obtain ⟨dst', auth', _, _, _, _, hAuthKey, hInvRes⟩ :=
    resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem _ _ _ _ _
      hProgSpl hInvDL10 hInvOp12 hInvInfos
      hInvMLen hMPtrNe0 (hInvMPtr.symm ▸ hMR0) (hInvMPtr.symm ▸ hMR1)
      (hInvMPtr.symm ▸ hMR2) (hInvMPtr.symm ▸ hMR3) hDefOk
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem _ _ _ dst' auth' []
    hProgSpl hInvDL10 hInvOp12 hInvRes hDefOk
  have hSrcSz165 : (b.acct 3).data.size = 165 := by
    have hLenS := hTC.2.2.2.2.2.2.1
    have hOff80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hLp : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega)]
      rfl
    have hEqLen : sA.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvA x (by
        have := hGeo.srcLo
        unfold inSpan at hx
        omega))
    have hPreLen := (b.slot_info (nd 3)).2.2.2.2.2.2.1
    have hNat := congrArg UInt64.toNat (hPreLen.symm.trans (hEqLen.symm.trans hLenS))
    have hFit : (b.acct 3).data.size < 2 ^ 64 := by
      have := (b.slot_info (nd 3)).2.1
      omega
    rwa [UInt64.toNat_ofNat_of_lt' hFit] at hNat
  have hTight := defaultCpiHandler_splTransferChecked_tight_auth sPrep.mem proposedMem _ _ _ dst' auth' []
    hProgSpl hInvDL10 hInvOp12 hInvRes hDefOk
  have hPrepPre : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = b.sPre.mem x :=
    fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
  have hAuthKeyEq : readPubkey sPrep auth'.keyPtr = b.key 2 := by
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hAuthKey
    have hKp := keyPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
    have h2 : readPubkey sPrep (AccountView.keyPtr (b.slotPtr 2)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) :=
      readPubkey_eq_of_memEqRange (by omega) (fun x hx => hPrepPre x (by
        have := hGeo.authorityLo
        unfold inSpan at hx
        omega))
    exact h1.trans (h2.trans (b.slot_info (nd 2)).2.2.2.1)
  have hSrcInfo := b.slot_info (nd 3)
  have hSrcLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := hSrcInfo.1
  have hSrcInfoEnd := hSrcInfo.2.1
  have hSrcData := dataPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have hSrcEnd : (b.slotPtr 3).toNat + 88 + 165 < 2 ^ 64 := by
    rw [hSrcSz165] at hSrcInfoEnd
    omega
  have hSrcSv : SpanValid (b.dataPtr 3) 165 := by
    have hSv := (b.slot_spanValid (nd 3)).1
    rw [hSrcSz165] at hSv
    exact hSv
  have hSrcMem : ∀ k : Nat, k < (165 : UInt64).toNat →
      byteArrayRead (b.acct 3).data k = b.sPre.mem (b.dataPtr 3 + UInt64.ofNat k) :=
    fun k hk => (hSrcInfo.2.2.2.2.2.2.2.2.2 k (by
      rw [hSrcSz165]
      exact hk)).symm
  have hAdd (off : UInt64) (h : off.toNat ≤ 165) :
      (b.dataPtr 3 + off).toNat = (b.slotPtr 3).toNat + 88 + off.toNat := by
    change (AccountView.dataPtr (b.slotPtr 3) + off).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hSrcData]
  have hP72 := hAdd 72 (by decide)
  have hOpt2 : sPrep.readU32 (b.dataPtr 3 + 72) = b.sPre.readU32 (b.dataPtr 3 + 72) :=
    readU32_eq_of_memEqRange (by
      have h72 : (72 : UInt64).toNat = 72 := rfl
      omega) (fun x hx => hPrepPre x (by
        unfold inSpan at hx
        omega))
  have hPreOpt : (b.acct 3).splDelegateOpt = b.sPre.readU32 (b.dataPtr 3 + 72) :=
    rb_u32_of_mem (off := 72) hSrcMem hSrcSv (by decide)
  have hP76 := hAdd 76 (by decide)
  have hKey2 : readPubkey sPrep (b.dataPtr 3 + 76) = readPubkey b.sPre (b.dataPtr 3 + 76) :=
    readPubkey_eq_of_memEqRange (by
      have h76 : (76 : UInt64).toNat = 76 := rfl
      omega) (fun x hx => hPrepPre x (by
        unfold inSpan at hx
        omega))
  have hPreKey : (b.acct 3).splDelegate = readPubkey b.sPre (b.dataPtr 3 + 76) :=
    rb_pubkey_of_mem (off := 76) hSrcMem hSrcSv (by decide)
  rcases hTight with ⟨hOwn, hNotDel⟩ | ⟨hOpt, hDelKey, hDelAmt⟩
  · left
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hOwn
    have hP := hAdd 32 (by decide)
    have h2 : readPubkey sPrep (b.dataPtr 3 + 32) = readPubkey b.sPre (b.dataPtr 3 + 32) :=
      readPubkey_eq_of_memEqRange (by
        have h32 : (32 : UInt64).toNat = 32 := rfl
        omega) (fun x hx => hPrepPre x (by
          unfold inSpan at hx
          omega))
    have hPreOwn : (b.acct 3).splOwner = readPubkey b.sPre (b.dataPtr 3 + 32) :=
      rb_pubkey_of_mem (off := 32) hSrcMem hSrcSv (by decide)
    refine ⟨(hPreOwn.trans (h2.symm.trans h1)).trans hAuthKeyEq, ?_⟩
    rcases hNotDel with hOptNe | hKeyFalse
    · exact Or.inl fun hEq => hOptNe (hOpt2.trans (hPreOpt.symm.trans hEq))
    · refine Or.inr fun hEq => ?_
      have hEqPrep : readPubkey sPrep (b.dataPtr 3 + 76) = readPubkey sPrep auth'.keyPtr :=
        hKey2.trans (hPreKey.symm.trans (hEq.trans hAuthKeyEq.symm))
      exact Bool.false_ne_true (hKeyFalse.symm.trans ((memEq32_iff_readPubkey sPrep _ _).mpr hEqPrep))
  · right
    have hKey1 := (memEq32_iff_readPubkey sPrep _ _).mp hDelKey
    have hP121 := hAdd 121 (by decide)
    have hAmt2 : sPrep.readU64 (b.dataPtr 3 + 121) = b.sPre.readU64 (b.dataPtr 3 + 121) :=
      readU64_eq_of_memEqRange (by
        have h121 : (121 : UInt64).toNat = 121 := rfl
        omega) (fun x hx => hPrepPre x (by
          unfold inSpan at hx
          omega))
    have hPreAmt : (b.acct 3).splDelegatedAmount = b.sPre.readU64 (b.dataPtr 3 + 121) :=
      rb_u64_of_mem (off := 121) hSrcMem hSrcSv (by decide)
    rw [hInvDP, hAmtEq] at hDelAmt
    exact ⟨hPreOpt.trans (hOpt2.symm.trans hOpt),
      (hPreKey.trans (hKey2.symm.trans hKey1)).trans hAuthKeyEq,
      hPreAmt.symm ▸ hAmt2 ▸ hDelAmt⟩

/-! ### 2. Concise Pre-CPI Peel Helpers (Bounds, Tight Auth & Reject Facts) -/

private theorem op9_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      b.key 2 ∈ sg ∧ m0.insuranceAuth ≠ Pubkey.zero ∧ m0.insuranceAuth = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.insurance ∧ amt ≤ d0.totalInsurance := by
  have hH : handleWithdrawInsurance ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op9_eq S hPos hOp]
    exact hRun
  simp only [handleWithdrawInsurance, VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
  obtain ⟨b, nd, hH⟩ := peel_vault_prefix S.bounds hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags b nd hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨a, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨hNon, hAuth, hH⟩ := checkedAuthority hH
  rw [frameKey, b.sPreCpi_readPubkey] at hNon
  simp only [frameKey] at hAuth
  obtain ⟨_, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  obtain ⟨hPosAmt, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  svm_step_one hH
  obtain ⟨hFund, hH⟩ := SvmPeel.bind_require_ok hH
  rw [frameMarket, readCpi Market.read b] at hFund
  obtain ⟨_, _, _, _, fm, _, _, hH⟩ := fieldStep (nd 1) a hH
    (fun v t => Market.read_after_sub_insurance (b.dataPtr 1) _ _ v _ t a.span)
  obtain ⟨_, _, _, leD, _, _, _, _⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_sub_totalInsurance (b.dataPtr 0) _ _ v _ t d.span)
  have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans ((frameDex ..).trans (readCpi Dex.read b _))
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  have hRdM : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  exact ⟨b, sig, hRdM.symm ▸ hNon,
    hRdM.symm ▸ linkKey Market.read Market.insuranceAuth (j := 1) (nd 2) hAuth,
    hPosAmt, hRdM.symm ▸ of_decide_eq_true hFund,
    UInt64.le_iff_toNat_le.mpr (hRdD ▸ midD ▸ leD)⟩

private theorem op25_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawBuffer)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      b.key 2 ∈ sg ∧ m0.bufferAuth ≠ Pubkey.zero ∧ m0.bufferAuth = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.buffer ∧ amt ≤ d0.totalBuffer := by
  have hH : handleWithdrawBuffer ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op25_eq S hPos hOp]
    exact hRun
  simp only [handleWithdrawBuffer, VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
  obtain ⟨b, nd, hH⟩ := peel_vault_prefix S.bounds hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags b nd hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨a, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨hNon, hAuth, hH⟩ := checkedAuthority hH
  rw [frameKey, b.sPreCpi_readPubkey] at hNon
  simp only [frameKey] at hAuth
  obtain ⟨_, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  obtain ⟨hPosAmt, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  svm_step_one hH
  obtain ⟨hFund, hH⟩ := SvmPeel.bind_require_ok hH
  rw [frameMarket, readCpi Market.read b] at hFund
  obtain ⟨_, _, _, _, fm, _, _, hH⟩ := fieldStep (nd 1) a hH
    (fun v t => Market.read_after_sub_buffer (b.dataPtr 1) _ _ v _ t a.span)
  obtain ⟨_, _, _, leD, _, _, _, _⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_sub_totalBuffer (b.dataPtr 0) _ _ v _ t d.span)
  have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans ((frameDex ..).trans (readCpi Dex.read b _))
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  have hRdM : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  exact ⟨b, sig, hRdM.symm ▸ hNon,
    hRdM.symm ▸ linkKey Market.read Market.bufferAuth (j := 1) (nd 2) hAuth,
    hPosAmt, hRdM.symm ▸ of_decide_eq_true hFund,
    UInt64.le_iff_toNat_le.mpr (hRdD ▸ midD ▸ leD)⟩

private theorem op21_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.claimReward)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      let amt := if byteArrayReadU64 ix 1 == 0 then m0.rewardAccrued else byteArrayReadU64 ix 1
      b.key 2 ∈ sg ∧ m0.rewardRecipient ≠ Pubkey.zero ∧ m0.rewardRecipient = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.rewardAccrued ∧ amt ≤ d0.totalRewards := by
  have hH : handleClaimReward ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op21_eq S hPos hOp]
    exact hRun
  simp only [handleClaimReward, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
  obtain ⟨b, nd, hH⟩ := peel_vault_prefix S.bounds hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags b nd hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨a, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨_, hH⟩ := checkedTransfer nd rewardSlots sig (by decide) hH
  obtain ⟨hNon, hAuth, hH⟩ := checkedAuthority hH
  rw [frameKey, b.sPreCpi_readPubkey] at hNon
  simp only [frameKey] at hAuth
  replace hH := SvmPeel.bind_loadU64_ok hH
  rw [frameWord, amount_read b (of_decide_eq_true len)] at hH
  svm_step_one hH
  obtain ⟨hb, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨hPosB, hFundB⟩ := Bool.and_eq_true_iff.mp hb
  have hP1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
  simp only [hP1, frameMarket, readCpi Market.read b] at hPosB hFundB hH
  obtain ⟨_, _, _, _, fm, _, _, hH⟩ := fieldStep (nd 1) a hH
    (fun v t => Market.read_after_sub_rewardAccrued (b.dataPtr 1) _ _ v _ t a.span)
  obtain ⟨_, _, _, leD, _, _, _, _⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_sub_totalRewards (b.dataPtr 0) _ _ v _ t d.span)
  have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans ((frameDex ..).trans (readCpi Dex.read b _))
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  have hRdM : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  exact ⟨b, sig, hRdM.symm ▸ hNon,
    hRdM.symm ▸ linkKey Market.read Market.rewardRecipient (j := 1) (nd 2) hAuth,
    hRdM.symm ▸ of_decide_eq_true hPosB, hRdM.symm ▸ of_decide_eq_true hFundB,
    UInt64.le_iff_toNat_le.mpr (hRdD ▸ hRdM.symm ▸ midD ▸ leD)⟩

private theorem op24_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.depositBuffer)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      b.key 2 ∈ sg ∧ (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      0 < amt ∧
      (b.key 6 = splTokenProgId →
        ((b.acct 3).splOwner = b.key 2 ∧
            ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
          ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
            amt ≤ (b.acct 3).splDelegatedAmount)) ∧
      (VaultLive c ms → pid ≠ splToken2022ProgId → d0.totalBuffer.toNat + amt.toNat < 2 ^ 64) := by
  have hH : handleDepositBuffer ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op24_eq S hPos hOp]
    exact hRun
  simp only [handleDepositBuffer, VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
  obtain ⟨b, nd, hH⟩ := peel_vault_prefix S.bounds hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags b nd hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨a, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨auth, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  replace hH := HandlerStepAuto.step_get (Market.get_status_ok_iff (b.dataPtr 1)) hH
  obtain ⟨hStatus, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨hPosAmt, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  svm_step_one hH
  obtain ⟨⟨⟩, t, hXfer, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨_, _, _, _, fm, _, _, hH⟩ := fieldStep (nd 1) a hH
    (fun v t => Market.read_after_add_buffer (b.dataPtr 1) _ v _ t a.span)
  obtain ⟨_, _, _, ovD, _, _, _, _⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_add_totalBuffer (b.dataPtr 0) _ v _ t d.span)
  have midD : Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) :=
    d.keep (svm_codec Dex) (nd 0) fm (by decide)
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  have hRdM : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hSt : (Market.readBytes (b.acct 1).data).status = STATUS_ACTIVE ∨
      (Market.readBytes (b.acct 1).data).status = STATUS_WINDDOWN := by
    have h1 := ((Bool.or_eq_true _ _).mp hStatus).imp beq_iff_eq.mp beq_iff_eq.mp
    simpa only [hRdM, frameMarket, readCpi Market.read b] using h1
  refine ⟨b, sig, hSt, hPosAmt, fun hTok => tokenTransferChecked_tight_auth b nd hTok hXfer, ?_⟩
  intro hLive hNe22
  have hRdDt : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := by
    obtain ⟨_, _, preD, _, _, _⟩ := deposit_unified (svm_codec Market) b nd d a (du := id) (au := id) (dirty := [])
      (vaultLive_to_transferFunds hLive) auth (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hNe22
      hXfer (fun _ _ => rfl) (by decide) rfl rfl (fun _ h => h)
    exact preD
  rw [hRdD, ← hRdDt, ← midD]
  exact ovD

/-! ### 3. The 8 User-Facing Promises (Ops 9, 24, 25, 21) -/

theorem withdrawInsuranceBooksAndAuth_proved : WithdrawInsuranceBooksAndAuth := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op9_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, hPost⟩ :=
    handleWithdrawInsurance_gen S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op9_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨insAuth, _ | ⟨destTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: insAuth :: destTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: insAuth :: destTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr hLeV
  refine ⟨dex, mkt, insAuth, destTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, auth.signer,
    hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
    auth.tokenProgram, auth.mintOwner, auth.vaultOwner,
    hRdM.symm ▸ hFund, hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_sub_insurance hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead,
    hExec ▸ hPost.others, hExec ▸ hPost.othersNone,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvLe, hvAmt, _, _⟩ := hS.srcCommit
      obtain ⟨dst', hdstFound, _, _, _, _, _, _, hdstOv, hdstAmt, _, _⟩ := hS.dstCommit
      refine ⟨⟨v', hvFound, hvLe, hvAmt⟩, ⟨dst', hdstFound, hdstOv, hdstAmt⟩,
        fun k a h0 h1 hv hd hk => ?_⟩
      exact (other_slots b (vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hv hd).1 a hk⟩

theorem withdrawInsuranceRejectsUnauthorized_proved : WithdrawInsuranceRejectsUnauthorized := by
  intro c pid dex mkt insAuth destTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op9_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = insAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

theorem depositBufferBooksAndSolvency_proved : DepositBufferBooksAndSolvency := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op24_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hPosAmt, hLink, hStatus, _, hPre, hPost, hBufOv, hVbOv⟩ :=
    handleDepositBuffer_gen_noWrap S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, hTightAuth, hTotBufOv⟩ := op24_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨depositor, _ | ⟨srcTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hTotBufOv' := hTotBufOv hLive hNe22
  refine ⟨dex, mkt, depositor, srcTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, hRdM.symm ▸ hLink, hRdM.symm ▸ hStatus, auth.signer,
    hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
    auth.tokenProgram, auth.mintOwner, auth.vaultOwner,
    hBufOv, hTotBufOv', hVbOv,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_add_buffer hTotBufOv' hVbOv hSol,
    hExec ▸ hmFound, hmRead,
    hExec ▸ hPost.others, hExec ▸ hPost.othersNone,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨src', hsrcFound, _, _, _, _, _, _, hsrcLe, hsrcAmt, _, _⟩ := hS.srcCommit
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvOv, hvAmt, _, _⟩ := hS.dstCommit
      refine ⟨hTightAuth hTok, ⟨src', hsrcFound, hsrcLe, hsrcAmt⟩, ⟨v', hvFound, hvOv, hvAmt⟩,
        fun k a h0 h1 hs hv hk => ?_⟩
      exact (other_slots b (vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hs hv).1 a hk⟩

theorem depositBufferRejectsUnsigned_proved : DepositBufferRejectsUnsigned := by
  intro c pid dex mkt depositor srcTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hStatus, hPosAmt, _, _⟩ := op24_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = depositor.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig
  rw [hA1] at hStatus
  rcases hBad with hNoSig | ⟨hNeAct, hNeWd⟩ | ⟨_, hAmt0⟩
  · exact hNoSig hSig
  · exact hStatus.elim hNeAct hNeWd
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt

theorem withdrawBufferBooksAndAuth_proved : WithdrawBufferBooksAndAuth := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op25_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, hPost⟩ :=
    handleWithdrawBuffer_gen S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op25_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨bufAuth, _ | ⟨destTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: bufAuth :: destTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: bufAuth :: destTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr hLeV
  refine ⟨dex, mkt, bufAuth, destTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, auth.signer,
    hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
    auth.tokenProgram, auth.mintOwner, auth.vaultOwner,
    hRdM.symm ▸ hFund, hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_sub_buffer hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead,
    hExec ▸ hPost.others, hExec ▸ hPost.othersNone,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvLe, hvAmt, _, _⟩ := hS.srcCommit
      obtain ⟨dst', hdstFound, _, _, _, _, _, _, hdstOv, hdstAmt, _, _⟩ := hS.dstCommit
      refine ⟨⟨v', hvFound, hvLe, hvAmt⟩, ⟨dst', hdstFound, hdstOv, hdstAmt⟩,
        fun k a h0 h1 hv hd hk => ?_⟩
      exact (other_slots b (vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hv hd).1 a hk⟩

theorem withdrawBufferRejectsUnauthorized_proved : WithdrawBufferRejectsUnauthorized := by
  intro c pid dex mkt bufAuth destTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op25_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = bufAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

theorem claimRewardBooksAndAuth_proved : ClaimRewardBooksAndAuth := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op21_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, ⟨hPost, hSplPost⟩⟩ :=
    handleClaimReward_complete S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op21_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨rewAuth, _ | ⟨mint, _ | ⟨vault, _ | ⟨destTok, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : (if byteArrayReadU64 ix 1 == 0 then
      (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) ≤
      (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr (hRdM.symm ▸ hLeV)
  have hdRead' : Dex.readBytes d'.data =
      { Dex.readBytes (c.acctOrEmpty dex.key).data with
        vaultBalance := (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1),
        totalRewards := (Dex.readBytes (c.acctOrEmpty dex.key).data).totalRewards -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) } := by
    rw [hRdM]
    exact hdRead
  have hmRead' : Market.readBytes m'.data =
      { Market.readBytes (c.acctOrEmpty mkt.key).data with
        rewardAccrued := (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) } := by
    have h1 : Market.readBytes m'.data =
        { Market.readBytes (c.acctOrEmpty mkt.key).data with
          rewardAccrued := (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued -
            (if byteArrayReadU64 ix 1 == 0 then
              (Market.read b.sPre (b.dataPtr 1)).rewardAccrued else byteArrayReadU64 ix 1) } := hmRead
    rw [← hRdM] at h1
    exact h1
  refine ⟨dex, mkt, rewAuth, mint, vault, destTok, tok, rest, d', m', rfl,
    hRdM.symm ▸ hPosAmt, hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, auth.signer,
    hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
    auth.tokenProgram, auth.mintOwner, auth.vaultOwner,
    hRdM.symm ▸ hFund, hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead',
    fun hSol => by
      rw [hdRead']
      exact dexSolvent_sub_rewards hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead',
    hExec ▸ hPost.others, hExec ▸ hPost.othersNone,
    fun hTok => by
      rw [hExec]
      have hV := hSplPost hTok
      exact ⟨hRdM.symm ▸ hV.debit, hRdM.symm ▸ hV.credit, hV.untouched⟩⟩

theorem claimRewardRejectsUnauthorized_proved : ClaimRewardRejectsUnauthorized := by
  intro c pid dex mkt rewAuth mint vault destTok tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op21_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = rewAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hPosAmt hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

/-! ### 4. Shared Concrete Fixture & Constructive Forward Witnesses (Ops 9, 24, 25, 21) -/

private def bufInsChain : Chain := WitnessAuto.mkChain 1 bufInsAccts

private abbrev wInsMetas : List TxAccMeta :=
  withdrawInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev dBufMetas : List TxAccMeta :=
  depositBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev wBufMetas : List TxAccMeta :=
  withdrawBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev cRewMetas : List TxAccMeta :=
  claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey

private theorem bufIns_lookups :
    bufInsChain.accts abiDexKey = some bufInsDexAcct ∧
    bufInsChain.accts abiWMktKey = some bufInsMktAcct ∧
    bufInsChain.accts abiVaultKey = some openVaultAcct ∧
    bufInsChain.accts abiWDestKey = some openUserTokAcct ∧
    bufInsChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private structure BufInsProps : Prop where
  dexSz     : bufInsDexAcct.data.size = Dex.size.toNat
  mktSz     : bufInsMktAcct.data.size = Market.size.toNat
  vaultSz   : openVaultAcct.data.size = 165
  tokSz     : openUserTokAcct.data.size = 165
  dexMagic  : (Dex.readBytes bufInsDexAcct.data).magic = MAGIC_DEX
  quoteMint : (Dex.readBytes bufInsDexAcct.data).quoteMint = abiWMintKey
  vaultPda  : (Dex.readBytes bufInsDexAcct.data).vaultPda = abiVaultKey
  vaultBal  : (Dex.readBytes bufInsDexAcct.data).vaultBalance = 1_000_000
  totIns    : (Dex.readBytes bufInsDexAcct.data).totalInsurance = 200_000
  totRew    : (Dex.readBytes bufInsDexAcct.data).totalRewards = 200_000
  totBuf    : (Dex.readBytes bufInsDexAcct.data).totalBuffer = 200_000
  decimals  : (Dex.readBytes bufInsDexAcct.data).decimals = 6
  vaultBump : (Dex.readBytes bufInsDexAcct.data).vaultBump = 255
  mktMagic  : (Market.readBytes bufInsMktAcct.data).magic = MAGIC_MARKET
  status    : (Market.readBytes bufInsMktAcct.data).status = STATUS_ACTIVE
  mktDex    : (Market.readBytes bufInsMktAcct.data).dex = abiDexKey
  ins       : (Market.readBytes bufInsMktAcct.data).insurance = 200_000
  insAuth   : (Market.readBytes bufInsMktAcct.data).insuranceAuth = abiWOwnerKey
  rewAcc    : (Market.readBytes bufInsMktAcct.data).rewardAccrued = 200_000
  rewRec    : (Market.readBytes bufInsMktAcct.data).rewardRecipient = abiWOwnerKey
  buf       : (Market.readBytes bufInsMktAcct.data).buffer = 200_000
  bufAuth   : (Market.readBytes bufInsMktAcct.data).bufferAuth = abiWOwnerKey
  solvent   : dexSolvent (Dex.readBytes bufInsDexAcct.data)

private theorem bufIns_data_props : BufInsProps :=
  { dexSz     := by decide +kernel
    mktSz     := by decide +kernel
    vaultSz   := by decide +kernel
    tokSz     := by decide +kernel
    dexMagic  := by decide +kernel
    quoteMint := by decide +kernel
    vaultPda  := by decide +kernel
    vaultBal  := by decide +kernel
    totIns    := by decide +kernel
    totRew    := by decide +kernel
    totBuf    := by decide +kernel
    decimals  := by decide +kernel
    vaultBump := by decide +kernel
    mktMagic  := by decide +kernel
    status    := by decide +kernel
    mktDex    := by decide +kernel
    ins       := by decide +kernel
    insAuth   := by decide +kernel
    rewAcc    := by decide +kernel
    rewRec    := by decide +kernel
    buf       := by decide +kernel
    bufAuth   := by decide +kernel
    solvent   := by
      unfold dexSolvent
      decide +kernel }

private theorem bufIns_vaultLive (ms : List TxAccMeta) : VaultLive bufInsChain ms := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : openVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : openUserTokAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)

private theorem bufIns_deposit_splFacts :
    SplTransferFacts openUserTokAcct abiMintAcct openVaultAcct abiWMintKey abiWOwnerKey 40_000 6 := by
  constructor
  all_goals decide +kernel

private theorem bufIns_withdraw_splFacts :
    SplTransferFacts openVaultAcct abiMintAcct openUserTokAcct abiWMintKey abiVaultKey 40_000 6 := by
  constructor
  all_goals decide +kernel

private theorem bufIns_add_ok {s : SvmState} {p off amt err : UInt64}
    (hFit : (s.readU64 (p + off)).toNat + amt.toNat < 2 ^ 64) :
    addU64AtErr p off amt err s = .ok (s.readU64 (p + off) + amt)
      (s.writeU64 (p + off) (s.readU64 (p + off) + amt)) :=
  (addU64AtErr_ok_iff p off amt err (s.readU64 (p + off) + amt) s _).mpr
    ⟨hFit, rfl, u64_add_toNat_noWrap hFit, rfl⟩

private theorem bufIns_sub_ok {s : SvmState} {p off amt : UInt64}
    (hLe : amt ≤ s.readU64 (p + off)) :
    subU64At p off amt Err.arithmeticOverflow s = .ok (s.readU64 (p + off) - amt)
      (s.writeU64 (p + off) (s.readU64 (p + off) - amt)) := by
  unfold subU64At checkedSub64
  simp only [bind_assoc, pure_bind]
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  have hGe : decide (s.readU64 (p + off) ≥ amt) = true := decide_eq_true hLe
  refine (bind_ok (require_succeeds _ _ _ hGe)).trans ?_
  refine (bind_ok ((storeU64_ok_iff (u := ()) ..).mpr rfl)).trans ?_
  rfl

private theorem bufIns_sub_val_ok {s : SvmState} {p off amt cur : UInt64}
    (hRd : s.readU64 (p + off) = cur) (hLe : amt ≤ cur) :
    subU64At p off amt Err.arithmeticOverflow s = .ok (cur - amt) (s.writeU64 (p + off) (cur - amt)) := by
  rw [← hRd] at hLe ⊢
  exact bufIns_sub_ok hLe

private theorem writeU64_3_eq_mk (s : SvmState) (p1 v1 p2 v2 p3 v3 : UInt64) :
    let t := ((s.writeU64 p1 v1).writeU64 p2 v2).writeU64 p3 v3
    t = { s with mem := t.mem, stackSp := s.stackSp } := by
  cases s
  rfl

private theorem stackRoom_of_same_sp {s t : SvmState} {n : Nat}
    (h : t = { s with mem := t.mem, stackSp := s.stackSp }) (hr : MathSpecs.StackRoom s n) :
    MathSpecs.StackRoom t n := by
  rw [h]
  exact hr

private theorem bufIns_custody_ok {s : SvmState} {dData mint vault tok : Ptr}
    (hM4 : s.mem mint = ABI.nonDupMarker) (hM5 : s.mem vault = ABI.nonDupMarker)
    (hM6 : s.mem tok = ABI.nonDupMarker) (hTok : accKey s tok = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (Dex.ptr_quoteMint dData))
    (hVault : accKey s vault = readPubkey s (Dex.ptr_vaultPda dData))
    (hMintOwn : accOwner s mint = splTokenProgId)
    (hVaultOwn : accOwner s vault = splTokenProgId) :
    checkDexVaultAndMint dData mint vault tok s = .ok () s := by
  unfold checkDexVaultAndMint
  refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM6, rfl⟩)).trans ?_
  refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM4, rfl⟩)).trans ?_
  refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM5, rfl⟩)).trans ?_
  have hTk : checkTokenProg tok s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, .inl hTok⟩
  refine (bind_ok hTk).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hMint).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hVault).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (hMintOwn.trans hTok.symm)).run).trans ?_
  exact (fwd_requireKeyEq _ _ _ _ (hVaultOwn.trans hTok.symm)).run

private theorem bufIns_xfer_keep_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {t : SvmState} (hMem : MemStackOr S.slots.sPre t (transferBalanceWrites (S.slots.slotPtr 3) (S.slots.slotPtr 5)))
    {k : Fin ms.length} (hNe3 : k.val ≠ 3) (hNe5 : k.val ≠ 5) (hLen : 7 ≤ ms.length)
    (hFs3 : 72 ≤ (S.slots.acct ⟨3, by omega⟩).data.size)
    (hFs5 : 72 ≤ (S.slots.acct ⟨5, by omega⟩).data.size)
    {off : UInt64} (hFit : off.toNat + 8 ≤ (S.slots.acct k).data.size) :
    t.readU64 (AccountView.dataPtr (S.slots.slotPtr k.val) + off) =
      S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr k.val) + off) := by
  let s3 : Fin ms.length := ⟨3, by omega⟩
  let s5 : Fin ms.length := ⟨5, by omega⟩
  have hWithin := FrameAuto.slot_data_subspan (w := 8) (S.nonDup k) (Nat.le_trans hFit (Nat.le_add_right _ _))
  have hDirty : MemStackOr S.slots.sPre t (dirtyData S.slots [s3, s5]) :=
    hMem.weaken (S.transferWrites_dirty (src := s3) (dst := s5) (dirty := [s3, s5])
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hFs3 hFs5)
  exact FrameAuto.MemStackOr.readU64_disjoint hDirty (FrameAuto.slot_spanValid hWithin (S.nonDup k))
    (Avoids.clean_slot (dirty := [s3, s5]) hWithin (S.nonDup k)
      (by simp [s3, s5, Fin.ext_iff, hNe3, hNe5]))

/-- Unified constructive forward execution for Op 9 (`k = 0`) and Op 25 (`k = 1`) via direct linear peel. -/
private theorem draw_dispatch_ok (k : UInt8) {ms : List TxAccMeta} {ix : ByteArray}
    (hMs : ms = wInsMetas) (hIx : ix = amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000)
    (S : LocalTxSetup bufInsChain ms [abiWOwnerKey] ix abiVaultPid)
    (hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp k)
    (hIxWord : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx bufInsChain ms [abiWOwnerKey] ix abiVaultPid) =
      .ok () t := by
  subst hMs
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes bufInsDexAcct.data := by
    rw [← hA0]
    exact f0.readStruct (svm_codec Dex) (Nat.le_of_eq hSz0.symm)
  have hRdM : Market.read S.slots.sPre (S.slots.dataPtr 1) = Market.readBytes bufInsMktAcct.data := by
    rw [← hA1]
    exact f1.readStruct (svm_codec Market) (Nat.le_of_eq hSz1.symm)
  have hIxSz9 : ix.size = 9 := by
    rw [hIx]
    rfl
  have hValid9 : ValidSerializedInput S.slots.sPre ACC_MEM_LO S.slots.specs 9 := by
    have hV := S.slots.validInput
    rw [hIxSz9] at hV
    exact hV
  let bk := Percolator.Verify.PromiseCoreDebitFwd.bucket k
  have hDisp := Percolator.Verify.PromiseCoreDebitFwd.dispatch_draw hValid9 hTag
  have hAuthKey : readPubkey S.slots.sPre (S.slots.dataPtr 1 + bk.authority) = abiWOwnerKey := by
    dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
    split
    · exact (congrArg Market.insuranceAuth hRdM).trans hP.insAuth
    · exact (congrArg Market.bufferAuth hRdM).trans hP.bufAuth
  have hCashPre : S.slots.sPre.readU64 (S.slots.dataPtr 1 + bk.cash) = 200_000 := by
    dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
    split
    · exact (congrArg Market.insurance hRdM).trans hP.ins
    · exact (congrArg Market.buffer hRdM).trans hP.buf
  have hTotPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + bk.total) = 200_000 := by
    dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
    split
    · exact (congrArg Dex.totalInsurance hRdD).trans hP.totIns
    · exact (congrArg Dex.totalBuffer hRdD).trans hP.totBuf
  have hVbPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (congrArg Dex.vaultBalance hRdD).trans hP.vaultBal
  have hDecPre : S.slots.sPre.readU8 (S.slots.dataPtr 0 + Dex.decimalsOff) = 6 := by
    have h1 := f0.readU8 Dex.decimalsOff (by
      rw [hA0, hP.dexSz]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hBumpPre : S.slots.sPre.readU8 (S.slots.dataPtr 0 + Dex.vaultBumpOff) = 255 := by
    have h1 := f0.readU8 Dex.vaultBumpOff (by
      rw [hA0, hP.dexSz]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hWD := FrameAuto.slot_data_subspan (off := 0) (w := Dex.size)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_add_right _ _)
  have hWM := FrameAuto.slot_data_subspan (off := 0) (w := Market.size)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_add_right _ _)
  have hSpanD : SpanValid (S.slots.dataPtr 0) Dex.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWD (S.nonDup _)
  have hSpanM : SpanValid (S.slots.dataPtr 1) Market.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWM (S.nonDup _)
  have hWMcash := FrameAuto.slot_data_subspan (off := bk.cash) (w := 8)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_trans bk.cashFits (Nat.le_add_right _ _))
  have hWDtot := FrameAuto.slot_data_subspan (off := bk.total) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans bk.totalFits (Nat.le_add_right _ _))
  have hWDvb := FrameAuto.slot_data_subspan (off := Dex.vaultBalanceOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 1 + bk.cash) (200_000 - 40_000)
  have hF1 : MemStackOr S.slots.sPre s1 (inSpan (S.slots.dataPtr 1 + bk.cash) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanM (off := bk.cash) bk.cashFits).2)
  have hTot1 : s1.readU64 (S.slots.dataPtr 0 + bk.total) = 200_000 :=
    (readU64_outside_writes hF1 (FrameAuto.slot_spanValid hWDtot (S.nonDup _))
      (Avoids.span (FrameAuto.slots_disjoint hWDtot hWMcash (by decide) (S.nonDup _) (S.nonDup _)))).trans hTotPre
  let s2 := s1.writeU64 (S.slots.dataPtr 0 + bk.total) (200_000 - 40_000)
  have hF2 : MemStackOr s1 s2 (inSpan (S.slots.dataPtr 0 + bk.total) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := bk.total) bk.totalFits).2)
  have hVb2 : s2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (readU64_outside_writes (hF1.trans hF2) (FrameAuto.slot_spanValid hWDvb (S.nonDup _))
      (Avoids.spans₂ (FrameAuto.slots_disjoint hWDvb hWMcash (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) bk.totalFits (.inl bk.afterVault)))).trans hVbPre
  let stg := s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) (1_000_000 - 40_000)
  have hF3 : MemStackOr s2 stg (inSpan (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.vaultBalanceOff) (by decide)).2)
  have hDecStg : stg.readU8 (S.slots.dataPtr 0 + Dex.decimalsOff) = 6 := by
    have hD := FrameAuto.slot_data_subspan (off := Dex.decimalsOff) (w := 1)
      (S.nonDup ⟨0, by decide⟩) (by
        rw [hSz0]
        exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
    have hEq := readU8_outside_writes (hF1.trans (hF2.trans hF3)) (FrameAuto.slot_spanValid hD (S.nonDup _))
      (Avoids.spans₃ (FrameAuto.slots_disjoint hD hWMcash (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) bk.totalFits
          (.inl (Nat.le_trans (by decide) bk.afterVault)))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))
    exact hEq.trans hDecPre
  have hBumpStg : stg.readU8 (S.slots.dataPtr 0 + Dex.vaultBumpOff) = 255 := by
    have hB := FrameAuto.slot_data_subspan (off := Dex.vaultBumpOff) (w := 1)
      (S.nonDup ⟨0, by decide⟩) (by
        rw [hSz0]
        exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
    have hEq := readU8_outside_writes (hF1.trans (hF2.trans hF3)) (FrameAuto.slot_spanValid hB (S.nonDup _))
      (Avoids.spans₃ (FrameAuto.slots_disjoint hB hWMcash (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) bk.totalFits
          (.inl (Nat.le_trans (by decide) bk.afterVault)))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))
    exact hEq.trans hBumpPre
  have own (j : Nat) (hj : j < wInsMetas.length)
      (hd : (⟨j, hj⟩ : Fin wInsMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) (v : UInt64) {u : SvmState}
      (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) v)
        (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    hu.trans_same ((memStackOr_writeU64 v ((S.facts j hj).field fit).2.1).weaken
      (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨j, hj⟩) hd rfl (off := off) (w := 8)
        (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
        rw [hSz0]
        decide) _
      (own 0 (by decide) (by simp) bk.total (by
          rw [hSz0]
          exact bk.totalFits) _
        (own 1 (by decide) (by simp) bk.cash (by
            rw [hSz1]
            exact bk.cashFits) _ (fun _ _ => rfl)))
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_3_eq_mk S.slots.sPre _ _ _ _ _ _
  have hTI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl)
    (by
      rw [hA5, hA4, hA3]
      exact bufIns_withdraw_splFacts)
  have hJ := transferInputs_after S hTI
    (by
      rw [hA5]
      rfl)
    (by
      rw [hA3]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (AccountView.keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans f0.key
  have hAuth : accKey stg (S.slots.slotPtr 5) = abiVaultKey :=
    key_after S hStagedFrame (i := ⟨5, by decide⟩) (by simp)
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime bufInsChain wInsMetas [abiWOwnerKey] ix abiVaultPid).2.2.2.2
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ (stackRoom_of_same_sp hStagedEq (S.room (by decide)))
    (inAccMem_iff_spanValid.mpr f0.keySpan) (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  have hLen9 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ hIxSz9 ▸ (by decide : 9 ≤ 9)))
  have hNotZero : Core.Kernels.pubkeyIsZero (S.slots.dataPtr 1 + bk.authority) S.slots.sPre =
      .ok false S.slots.sPre :=
    (PeelFrameAuto.pubkeyIsZero_ok_iff ..).mpr ⟨by
      rw [hAuthKey]
      decide, rfl⟩
  refine ⟨u, ?_⟩
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () u
  rw [hDisp]
  unfold Percolator.Verify.PromiseCoreDebitFwd.draw
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hLen9)).trans ?_
  refine (bind_ok (fwd_checkSigner _ _ _ (f2.signer_ne (List.mem_singleton_self _))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f3.writable_ne (S.metaWritable ⟨3, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f5.writable_ne (S.metaWritable ⟨5, by decide⟩ rfl))).run).trans ?_
  unfold checkOwnedMagic
  simp only [bind_assoc]
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f0.owned (by
      rw [hA0]
      rfl))
    (f0.dataLen.trans (by
      rw [hSz0]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Dex.magic hRdD).trans hP.dexMagic))).run).trans ?_
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f1.owned (by
      rw [hA1]
      rfl))
    (f1.dataLen.trans (by
      rw [hSz1]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Market.magic hRdM).trans hP.mktMagic))).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f0.key.trans
    ((congrArg Market.dex hRdM).trans hP.mktDex).symm)).run).trans ?_
  refine (bind_ok hNotZero).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f2.key.trans hAuthKey.symm)).run).trans ?_
  refine (bind_ok (bufIns_custody_ok f4.marker f5.marker f6.marker f6.key
    (f4.key.trans ((congrArg Dex.quoteMint hRdD).trans hP.quoteMint).symm)
    (f5.key.trans ((congrArg Dex.vaultPda hRdD).trans hP.vaultPda).symm)
    (f4.owner.trans (by
      rw [hA4]
      rfl))
    (f5.owner.trans (by
      rw [hA5]
      rfl)))).trans ?_
  refine (bind_ok (fwd_requireKeyNe _ _ _ _ (fun h =>
    S.key_ne (i := ⟨3, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
      ((f3.key.symm.trans h).trans f5.key))).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  have hIxWord' : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 40_000 := hIxWord
  rw [hIxWord']
  refine (bind_ok (require_succeeds _ _ _ (by decide))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [show S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + bk.cash) = 200_000 from hCashPre]
    decide))).trans ?_
  unfold Dex.sub_vaultBalance
  refine (bind_ok (bufIns_sub_val_ok hCashPre (by decide))).trans ?_
  refine (bind_ok (bufIns_sub_val_ok hTot1 (by decide))).trans ?_
  refine (bind_ok (bufIns_sub_val_ok hVb2 (by decide))).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [show stg.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.decimalsOff) = 6 from hDecStg,
      show stg.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.vaultBumpOff) = 255 from hBumpStg]
  exact hCpiRun.run

private theorem op9_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain wInsMetas sg (withdrawInsuranceIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op24_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain dBufMetas sg (depositBufferIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op25_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain wBufMetas sg (withdrawBufferIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op21_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain cRewMetas sg (claimRewardIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op9_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain wInsMetas [abiWOwnerKey] (withdrawInsuranceIx 40_000) abiVaultPid) = .ok () t := by
  have S := op9_localSetup [abiWOwnerKey]
  have hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp 0 := by
    have h0 := S.ixByte 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans (by decide)
  have hWord : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  exact draw_dispatch_ok 0 rfl rfl S hTag hWord

private theorem op25_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain wBufMetas [abiWOwnerKey] (withdrawBufferIx 40_000) abiVaultPid) = .ok () t := by
  have S := op25_localSetup [abiWOwnerKey]
  have hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp 1 := by
    have h0 := S.ixByte 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans (by decide)
  have hWord : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  exact draw_dispatch_ok 1 rfl rfl S hTag hWord

private theorem op24_dispatch_ok_of
    (S : LocalTxSetup bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op24_eq S (by decide) (by decide)
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes bufInsDexAcct.data := by
    rw [← hA0]
    exact f0.readStruct (svm_codec Dex) (Nat.le_of_eq hSz0.symm)
  have hRdM : Market.read S.slots.sPre (S.slots.dataPtr 1) = Market.readBytes bufInsMktAcct.data := by
    rw [← hA1]
    exact f1.readStruct (svm_codec Market) (Nat.le_of_eq hSz1.symm)
  have hTI := S.transferInputs (tok := ⟨6, by decide⟩) (src := ⟨3, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨2, by decide⟩)
    (by decide) (S.metaWritable ⟨3, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    hA3 hA4 hA5 bufIns_deposit_splFacts
  have hAuthSig : SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr 2) = true :=
    S.accCallerSigner (i := ⟨2, by decide⟩) (List.mem_singleton_self _)
  obtain ⟨⟨⟩, u, eXfer, _, _⟩ := tokenTransferChecked_succeeds hTI (S.room (by decide)) hAuthSig
  have hBufPre : S.slots.sPre.readU64 (S.slots.dataPtr 1 + Market.bufferOff) = 200_000 :=
    (congrArg Market.buffer hRdM).trans hP.buf
  have hTbPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.totalBufferOff) = 200_000 :=
    (congrArg Dex.totalBuffer hRdD).trans hP.totBuf
  have hVbPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (congrArg Dex.vaultBalance hRdD).trans hP.vaultBal
  have hDecPre : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.decimalsOff) = 6 := by
    have h1 := f0.readU8 Dex.decimalsOff (by
      rw [hA0, hP.dexSz]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hStPre : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 1) + Market.statusOff) = STATUS_ACTIVE := by
    have h1 := f1.readU8 Market.statusOff (by
      rw [hA1, hP.mktSz]
      decide)
    rw [hA1] at h1
    exact h1.trans (by decide +kernel)
  have hFs3 : 72 ≤ (S.slots.acct ⟨3, by decide⟩).data.size := by
    rw [hA3, hP.tokSz]
    decide
  have hFs5 : 72 ≤ (S.slots.acct ⟨5, by decide⟩).data.size := by
    rw [hA5, hP.vaultSz]
    decide
  have hBufU : u.readU64 (S.slots.dataPtr 1 + Market.bufferOff) = 200_000 :=
    (bufIns_xfer_keep_u64 S eXfer.mem (k := ⟨1, by decide⟩) (by decide) (by decide) (by decide)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz1.symm))).trans hBufPre
  have hTbU : u.readU64 (S.slots.dataPtr 0 + Dex.totalBufferOff) = 200_000 :=
    (bufIns_xfer_keep_u64 S eXfer.mem (k := ⟨0, by decide⟩) (by decide) (by decide) (by decide)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz0.symm))).trans hTbPre
  have hVbU : u.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (bufIns_xfer_keep_u64 S eXfer.mem (k := ⟨0, by decide⟩) (by decide) (by decide) (by decide)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz0.symm))).trans hVbPre
  have hWD := FrameAuto.slot_data_subspan (off := 0) (w := Dex.size)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_add_right _ _)
  have hWM := FrameAuto.slot_data_subspan (off := 0) (w := Market.size)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_add_right _ _)
  have hSpanD : SpanValid (S.slots.dataPtr 0) Dex.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWD (S.nonDup _)
  have hSpanM : SpanValid (S.slots.dataPtr 1) Market.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWM (S.nonDup _)
  have hWMbuf := FrameAuto.slot_data_subspan (off := Market.bufferOff) (w := 8)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDTb := FrameAuto.slot_data_subspan (off := Dex.totalBufferOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDVb := FrameAuto.slot_data_subspan (off := Dex.vaultBalanceOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  let u1 := u.writeU64 (S.slots.dataPtr 1 + Market.bufferOff)
    (u.readU64 (S.slots.dataPtr 1 + Market.bufferOff) + 40_000)
  have hF1 : MemStackOr u u1 (inSpan (S.slots.dataPtr 1 + Market.bufferOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanM (off := Market.bufferOff) (by decide)).2)
  have hTbU1 : u1.readU64 (S.slots.dataPtr 0 + Dex.totalBufferOff) = 200_000 :=
    (readU64_outside_writes hF1 (FrameAuto.slot_spanValid hWDTb (S.nonDup _))
      (Avoids.span (FrameAuto.slots_disjoint hWDTb hWMbuf (by decide) (S.nonDup _) (S.nonDup _)))).trans hTbU
  let u2 := u1.writeU64 (S.slots.dataPtr 0 + Dex.totalBufferOff)
    (u1.readU64 (S.slots.dataPtr 0 + Dex.totalBufferOff) + 40_000)
  have hF2 : MemStackOr u1 u2 (inSpan (S.slots.dataPtr 0 + Dex.totalBufferOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.totalBufferOff) (by decide)).2)
  have hVbU2 : u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (readU64_outside_writes (hF1.trans hF2) (FrameAuto.slot_spanValid hWDVb (S.nonDup _))
      (Avoids.spans₂ (FrameAuto.slots_disjoint hWDVb hWMbuf (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))).trans hVbU
  have hLen9 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ (by decide : 9 ≤ (depositBufferIx 40_000).size)))
  have hIxWord : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 40_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  refine ⟨u2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)
    (u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) + 40_000), ?_⟩
  rw [hDisp]
  unfold handleDepositBuffer
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hLen9)).trans ?_
  refine (bind_ok (fwd_checkSigner _ _ _ (f2.signer_ne (List.mem_singleton_self _))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f3.writable_ne (S.metaWritable ⟨3, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f5.writable_ne (S.metaWritable ⟨5, by decide⟩ rfl))).run).trans ?_
  unfold checkOwnedMagic
  simp only [bind_assoc]
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f0.owned (by
      rw [hA0]
      rfl))
    (f0.dataLen.trans (by
      rw [hSz0]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Dex.magic hRdD).trans hP.dexMagic))).run).trans ?_
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f1.owned (by
      rw [hA1]
      rfl))
    (f1.dataLen.trans (by
      rw [hSz1]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Market.magic hRdM).trans hP.mktMagic))).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f0.key.trans
    ((congrArg Market.dex hRdM).trans hP.mktDex).symm)).run).trans ?_
  refine (bind_ok (bufIns_custody_ok f4.marker f5.marker f6.marker f6.key
    (f4.key.trans ((congrArg Dex.quoteMint hRdD).trans hP.quoteMint).symm)
    (f5.key.trans ((congrArg Dex.vaultPda hRdD).trans hP.vaultPda).symm)
    (f4.owner.trans (by
      rw [hA4]
      rfl))
    (f5.owner.trans (by
      rw [hA5]
      rfl)))).trans ?_
  refine (bind_ok (fwd_requireKeyNe _ _ _ _ (fun h =>
    S.key_ne (i := ⟨3, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
      ((f3.key.symm.trans h).trans f5.key))).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [hStPre]
    decide))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [hIxWord]
    decide))).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [hIxWord, hDecPre]
  refine (bind_ok eXfer.run).trans ?_
  unfold Market.add_buffer Dex.add_totalBuffer Dex.add_vaultBalance
  refine (bind_ok (bufIns_add_ok (by
    change (u.readU64 (S.slots.dataPtr 1 + Market.bufferOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hBufU]
    decide))).trans ?_
  refine (bind_ok (bufIns_add_ok (by
    change (u1.readU64 (S.slots.dataPtr 0 + Dex.totalBufferOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hTbU1]
    decide))).trans ?_
  refine (bind_ok (bufIns_add_ok (by
    change (u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hVbU2]
    decide))).trans ?_
  rfl

private theorem op24_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) = .ok () t :=
  op24_dispatch_ok_of (op24_localSetup [abiWOwnerKey])

private theorem op21_dispatch_ok_of
    (S : LocalTxSetup bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op21_eq S (by decide) (by decide)
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA4 : S.slots.acct ⟨4, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes bufInsDexAcct.data := by
    rw [← hA0]
    exact f0.readStruct (svm_codec Dex) (Nat.le_of_eq hSz0.symm)
  have hRdM : Market.read S.slots.sPre (S.slots.dataPtr 1) = Market.readBytes bufInsMktAcct.data := by
    rw [← hA1]
    exact f1.readStruct (svm_codec Market) (Nat.le_of_eq hSz1.symm)
  have hRewPre : S.slots.sPre.readU64 (S.slots.dataPtr 1 + Market.rewardAccruedOff) = 200_000 :=
    (congrArg Market.rewardAccrued hRdM).trans hP.rewAcc
  have hTrPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.totalRewardsOff) = 200_000 :=
    (congrArg Dex.totalRewards hRdD).trans hP.totRew
  have hVbPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (congrArg Dex.vaultBalance hRdD).trans hP.vaultBal
  have hDecPre : S.slots.sPre.readU8 (S.slots.dataPtr 0 + Dex.decimalsOff) = 6 := by
    have h1 := f0.readU8 Dex.decimalsOff (by
      rw [hA0, hP.dexSz]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hBumpPre : S.slots.sPre.readU8 (S.slots.dataPtr 0 + Dex.vaultBumpOff) = 255 := by
    have h1 := f0.readU8 Dex.vaultBumpOff (by
      rw [hA0, hP.dexSz]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hWD := FrameAuto.slot_data_subspan (off := 0) (w := Dex.size)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_add_right _ _)
  have hWM := FrameAuto.slot_data_subspan (off := 0) (w := Market.size)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_add_right _ _)
  have hSpanD : SpanValid (S.slots.dataPtr 0) Dex.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWD (S.nonDup _)
  have hSpanM : SpanValid (S.slots.dataPtr 1) Market.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWM (S.nonDup _)
  have hWMrew := FrameAuto.slot_data_subspan (off := Market.rewardAccruedOff) (w := 8)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDtr := FrameAuto.slot_data_subspan (off := Dex.totalRewardsOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDvb := FrameAuto.slot_data_subspan (off := Dex.vaultBalanceOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 1 + Market.rewardAccruedOff) (200_000 - 40_000)
  have hF1 : MemStackOr S.slots.sPre s1 (inSpan (S.slots.dataPtr 1 + Market.rewardAccruedOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanM (off := Market.rewardAccruedOff) (by decide)).2)
  have hTr1 : s1.readU64 (S.slots.dataPtr 0 + Dex.totalRewardsOff) = 200_000 :=
    (readU64_outside_writes hF1 (FrameAuto.slot_spanValid hWDtr (S.nonDup _))
      (Avoids.span (FrameAuto.slots_disjoint hWDtr hWMrew (by decide) (S.nonDup _) (S.nonDup _)))).trans hTrPre
  let s2 := s1.writeU64 (S.slots.dataPtr 0 + Dex.totalRewardsOff) (200_000 - 40_000)
  have hF2 : MemStackOr s1 s2 (inSpan (S.slots.dataPtr 0 + Dex.totalRewardsOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.totalRewardsOff) (by decide)).2)
  have hVb2 : s2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (readU64_outside_writes (hF1.trans hF2) (FrameAuto.slot_spanValid hWDvb (S.nonDup _))
      (Avoids.spans₂ (FrameAuto.slots_disjoint hWDvb hWMrew (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))).trans hVbPre
  let stg := s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) (1_000_000 - 40_000)
  have hF3 : MemStackOr s2 stg (inSpan (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.vaultBalanceOff) (by decide)).2)
  have hDecStg : stg.readU8 (S.slots.dataPtr 0 + Dex.decimalsOff) = 6 := by
    have hD := FrameAuto.slot_data_subspan (off := Dex.decimalsOff) (w := 1)
      (S.nonDup ⟨0, by decide⟩) (by
        rw [hSz0]
        exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
    have hEq := readU8_outside_writes (hF1.trans (hF2.trans hF3)) (FrameAuto.slot_spanValid hD (S.nonDup _))
      (Avoids.spans₃ (FrameAuto.slots_disjoint hD hWMrew (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide)))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))
    exact hEq.trans hDecPre
  have hBumpStg : stg.readU8 (S.slots.dataPtr 0 + Dex.vaultBumpOff) = 255 := by
    have hB := FrameAuto.slot_data_subspan (off := Dex.vaultBumpOff) (w := 1)
      (S.nonDup ⟨0, by decide⟩) (by
        rw [hSz0]
        exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
    have hEq := readU8_outside_writes (hF1.trans (hF2.trans hF3)) (FrameAuto.slot_spanValid hB (S.nonDup _))
      (Avoids.spans₃ (FrameAuto.slots_disjoint hB hWMrew (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide)))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))
    exact hEq.trans hBumpPre
  have own (j : Nat) (hj : j < cRewMetas.length)
      (hd : (⟨j, hj⟩ : Fin cRewMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) (v : UInt64) {u : SvmState}
      (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) v)
        (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    hu.trans_same ((memStackOr_writeU64 v ((S.facts j hj).field fit).2.1).weaken
      (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨j, hj⟩) hd rfl (off := off) (w := 8)
        (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
        rw [hSz0]
        decide) _
      (own 0 (by decide) (by simp) Dex.totalRewardsOff (by
          rw [hSz0]
          decide) _
        (own 1 (by decide) (by simp) Market.rewardAccruedOff (by
            rw [hSz1]
            decide) _ (fun _ _ => rfl)))
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_3_eq_mk S.slots.sPre _ _ _ _ _ _
  have hTI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨4, by decide⟩)
    (mint := ⟨3, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨4, by decide⟩)
    (by simp) (S.metaWritable ⟨4, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    (by
      rw [hA4, hA3, hA5]
      exact bufIns_withdraw_splFacts)
  have hJ := transferInputs_after S hTI
    (by
      rw [hA4]
      rfl)
    (by
      rw [hA5]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (AccountView.keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans f0.key
  have hAuth : accKey stg (S.slots.slotPtr 4) = abiVaultKey :=
    key_after S hStagedFrame (i := ⟨4, by decide⟩) (by simp)
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid).2.2.2.2
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ (stackRoom_of_same_sp hStagedEq (S.room (by decide)))
    (inAccMem_iff_spanValid.mpr f0.keySpan) (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  have hLen9 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ (by decide : 9 ≤ (claimRewardIx 40_000).size)))
  have hIxWord : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 40_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  have hRewRec : readPubkey S.slots.sPre (Market.ptr_rewardRecipient (S.slots.dataPtr 1)) = abiWOwnerKey :=
    (congrArg Market.rewardRecipient hRdM).trans hP.rewRec
  have hNotZero : Core.Kernels.pubkeyIsZero (Market.ptr_rewardRecipient (S.slots.dataPtr 1)) S.slots.sPre =
      .ok false S.slots.sPre :=
    (PeelFrameAuto.pubkeyIsZero_ok_iff ..).mpr ⟨by
      rw [hRewRec]
      decide, rfl⟩
  refine ⟨u, ?_⟩
  rw [hDisp]
  unfold handleClaimReward
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hLen9)).trans ?_
  refine (bind_ok (fwd_checkSigner _ _ _ (f2.signer_ne (List.mem_singleton_self _))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f4.writable_ne (S.metaWritable ⟨4, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f5.writable_ne (S.metaWritable ⟨5, by decide⟩ rfl))).run).trans ?_
  unfold checkOwnedMagic
  simp only [bind_assoc]
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f0.owned (by
      rw [hA0]
      rfl))
    (f0.dataLen.trans (by
      rw [hSz0]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Dex.magic hRdD).trans hP.dexMagic))).run).trans ?_
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f1.owned (by
      rw [hA1]
      rfl))
    (f1.dataLen.trans (by
      rw [hSz1]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Market.magic hRdM).trans hP.mktMagic))).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f0.key.trans
    ((congrArg Market.dex hRdM).trans hP.mktDex).symm)).run).trans ?_
  refine (bind_ok (bufIns_custody_ok f3.marker f4.marker f6.marker f6.key
    (f3.key.trans ((congrArg Dex.quoteMint hRdD).trans hP.quoteMint).symm)
    (f4.key.trans ((congrArg Dex.vaultPda hRdD).trans hP.vaultPda).symm)
    (f3.owner.trans (by
      rw [hA3]
      rfl))
    (f4.owner.trans (by
      rw [hA4]
      rfl)))).trans ?_
  refine (bind_ok (fwd_requireKeyNe _ _ _ _ (fun h =>
    S.key_ne (i := ⟨5, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
      ((f5.key.symm.trans h).trans ((congrArg Dex.vaultPda hRdD).trans hP.vaultPda)))).run).trans ?_
  refine (bind_ok hNotZero).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f2.key.trans hRewRec.symm)).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  have hRewPre' : S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + Market.rewardAccruedOff) =
      200_000 := hRewPre
  have hIf40 : (if ((40_000 : UInt64) == 0) = true then
      S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + Market.rewardAccruedOff)
    else 40_000) = 40_000 := rfl
  rw [hIxWord, hIf40]
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [hRewPre']
    decide))).trans ?_
  unfold Market.sub_rewardAccrued Dex.sub_totalRewards Dex.sub_vaultBalance
  refine (bind_ok (bufIns_sub_val_ok hRewPre (by decide))).trans ?_
  refine (bind_ok (bufIns_sub_val_ok hTr1 (by decide))).trans ?_
  refine (bind_ok (bufIns_sub_val_ok hVb2 (by decide))).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [show stg.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.decimalsOff) = 6 from hDecStg,
      show stg.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.vaultBumpOff) = 255 from hBumpStg]
  exact hCpiRun.run

private theorem op21_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) = .ok () t :=
  op21_dispatch_ok_of (op21_localSetup [abiWOwnerKey])

private theorem dex_with_vb_ti (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalInsurance := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalInsurance := t }).totalInsurance = t := ⟨rfl, rfl⟩

private theorem dex_with_vb_tb (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalBuffer := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalBuffer := t }).totalBuffer = t := ⟨rfl, rfl⟩

private theorem dex_with_vb_tr (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalRewards := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalRewards := t }).totalRewards = t := ⟨rfl, rfl⟩

private theorem mkt_with_ins (m : Market) (v : UInt64) : ({ m with insurance := v }).insurance = v := rfl

private theorem mkt_with_buf (m : Market) (v : UInt64) : ({ m with buffer := v }).buffer = v := rfl

private theorem mkt_with_rew (m : Market) (v : UInt64) : ({ m with rewardAccrued := v }).rewardAccrued = v := rfl

/-! ### 5. The 8 Non-Vacuity Witnesses & Master Theorem `bufferAndIns_complete` -/

private theorem mk_wIns_nv {c : Chain} {pid dex mkt insAuth destTok mint vault : Pubkey}
    {d0 m0 v0 dst0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (withdrawInsuranceMetas dex mkt insAuth destTok mint vault) [insAuth]
      (withdrawInsuranceIx amt) pid)
    (hLive : VaultLive c (withdrawInsuranceMetas dex mkt insAuth destTok mint vault))
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < (withdrawInsuranceIx amt).size)
    (hOp : byteArrayRead (withdrawInsuranceIx amt) 0 = IxOp.withdrawInsurance) (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (withdrawInsuranceIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLm : c.accts mkt = some m0)
    (hLv : c.accts vault = some v0) (hLdst : c.accts destTok = some dst0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hOk : coreOk c pid (withdrawInsuranceMetas dex mkt insAuth destTok mint vault) [insAuth]
      (withdrawInsuranceIx amt) = true) :
    WithdrawInsuranceBooksAndAuthNV := by
  obtain ⟨dex', mkt', auth', dst', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, _, hSpl⟩ :=
    withdrawInsuranceBooksAndAuth_proved c pid (withdrawInsuranceMetas dex mkt insAuth destTok mint vault)
      [insAuth] (withdrawInsuranceIx amt) hS hLive hNe22 hPos hOp hOk
  unfold withdrawInsuranceMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLdst
  exact ⟨c, pid, dex, mkt, insAuth, destTok, mint, vault, d0, m0, v0, dst0, d', m', v', dst'', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLm, hLv, hLdst, hSol0, hOk,
    hdFound, hmFound, hvFound, hdstFound,
    by rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_ti ..).1, hDexEq, hAmtRead],
    by rw [congrArg Dex.totalInsurance hdRead, (dex_with_vb_ti ..).2, hDexEq, hAmtRead],
    by rw [congrArg Market.insurance hmRead, mkt_with_ins, hMktEq, hAmtRead],
    by rw [hvAmt, hVaultEq, hAmtRead],
    by rw [hdstAmt, hDestEq, hAmtRead], hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem withdrawInsuranceBooksAndAuthNV_proved : WithdrawInsuranceBooksAndAuthNV :=
  mk_wIns_nv (op9_localSetup [abiWOwnerKey]) (bufIns_vaultLive wInsMetas) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel)
    bufIns_lookups.1 bufIns_lookups.2.1 bufIns_lookups.2.2.1 bufIns_lookups.2.2.2.1
    bufIns_data_props.solvent (coreOk_of_dispatch_ok op9_dispatch_ok.choose_spec)

theorem withdrawInsuranceRejectsUnauthorizedNV_proved : WithdrawInsuranceRejectsUnauthorizedNV := by
  have S := op9_localSetup []
  have hPos : 0 < (withdrawInsuranceIx 40_000).size := by decide
  have hOp : byteArrayRead (withdrawInsuranceIx 40_000) 0 = IxOp.withdrawInsurance := by decide
  obtain ⟨hFail, hKeep⟩ := withdrawInsuranceRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (withdrawInsuranceIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op9_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.insAuth, hFail, hKeep, hSignedOk⟩

private theorem mk_dBuf_nv {c : Chain} {pid dex mkt depositor srcTok mint vault : Pubkey}
    {d0 m0 src0 v0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (depositBufferMetas dex mkt depositor srcTok mint vault) [depositor]
      (depositBufferIx amt) pid)
    (hLive : VaultLive c (depositBufferMetas dex mkt depositor srcTok mint vault))
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < (depositBufferIx amt).size)
    (hOp : byteArrayRead (depositBufferIx amt) 0 = IxOp.depositBuffer) (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (depositBufferIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLm : c.accts mkt = some m0)
    (hLsrc : c.accts srcTok = some src0) (hLv : c.accts vault = some v0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hOk : coreOk c pid (depositBufferMetas dex mkt depositor srcTok mint vault) [depositor]
      (depositBufferIx amt) = true) :
    DepositBufferBooksAndSolvencyNV := by
  obtain ⟨dex', mkt', dep', src', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, _, hSpl⟩ :=
    depositBufferBooksAndSolvency_proved c pid (depositBufferMetas dex mkt depositor srcTok mint vault)
      [depositor] (depositBufferIx amt) hS hLive hNe22 hPos hOp hOk
  unfold depositBufferMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨src'', hsrcFound, _, hsrcAmt⟩, ⟨v', hvFound, _, hvAmt⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hSrcEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLsrc
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  exact ⟨c, pid, dex, mkt, depositor, srcTok, mint, vault, d0, m0, src0, v0, d', m', src'', v', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLm, hLsrc, hLv, hSol0, hOk,
    hdFound, hmFound, hsrcFound, hvFound,
    by rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tb ..).1, hDexEq, hAmtRead],
    by rw [congrArg Dex.totalBuffer hdRead, (dex_with_vb_tb ..).2, hDexEq, hAmtRead],
    by rw [congrArg Market.buffer hmRead, mkt_with_buf, hMktEq, hAmtRead],
    by rw [hsrcAmt, hSrcEq, hAmtRead],
    by rw [hvAmt, hVaultEq, hAmtRead], hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem depositBufferBooksAndSolvencyNV_proved : DepositBufferBooksAndSolvencyNV :=
  mk_dBuf_nv (op24_localSetup [abiWOwnerKey]) (bufIns_vaultLive dBufMetas) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel)
    bufIns_lookups.1 bufIns_lookups.2.1 bufIns_lookups.2.2.2.1 bufIns_lookups.2.2.1
    bufIns_data_props.solvent (coreOk_of_dispatch_ok op24_dispatch_ok.choose_spec)

theorem depositBufferRejectsUnsignedNV_proved : DepositBufferRejectsUnsignedNV := by
  have S := op24_localSetup []
  have hPos : 0 < (depositBufferIx 40_000).size := by decide
  have hOp : byteArrayRead (depositBufferIx 40_000) 0 = IxOp.depositBuffer := by decide
  obtain ⟨hFail, hKeep⟩ := depositBufferRejectsUnsigned_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (depositBufferIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op24_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.status, hFail, hKeep, hSignedOk⟩

private theorem mk_wBuf_nv {c : Chain} {pid dex mkt bufAuth destTok mint vault : Pubkey}
    {d0 m0 v0 dst0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (withdrawBufferMetas dex mkt bufAuth destTok mint vault) [bufAuth]
      (withdrawBufferIx amt) pid)
    (hLive : VaultLive c (withdrawBufferMetas dex mkt bufAuth destTok mint vault))
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < (withdrawBufferIx amt).size)
    (hOp : byteArrayRead (withdrawBufferIx amt) 0 = IxOp.withdrawBuffer) (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (withdrawBufferIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLm : c.accts mkt = some m0)
    (hLv : c.accts vault = some v0) (hLdst : c.accts destTok = some dst0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hOk : coreOk c pid (withdrawBufferMetas dex mkt bufAuth destTok mint vault) [bufAuth]
      (withdrawBufferIx amt) = true) :
    WithdrawBufferBooksAndAuthNV := by
  obtain ⟨dex', mkt', auth', dst', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, _, hSpl⟩ :=
    withdrawBufferBooksAndAuth_proved c pid (withdrawBufferMetas dex mkt bufAuth destTok mint vault)
      [bufAuth] (withdrawBufferIx amt) hS hLive hNe22 hPos hOp hOk
  unfold withdrawBufferMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLdst
  exact ⟨c, pid, dex, mkt, bufAuth, destTok, mint, vault, d0, m0, v0, dst0, d', m', v', dst'', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLm, hLv, hLdst, hSol0, hOk,
    hdFound, hmFound, hvFound, hdstFound,
    by rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tb ..).1, hDexEq, hAmtRead],
    by rw [congrArg Dex.totalBuffer hdRead, (dex_with_vb_tb ..).2, hDexEq, hAmtRead],
    by rw [congrArg Market.buffer hmRead, mkt_with_buf, hMktEq, hAmtRead],
    by rw [hvAmt, hVaultEq, hAmtRead],
    by rw [hdstAmt, hDestEq, hAmtRead], hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem withdrawBufferBooksAndAuthNV_proved : WithdrawBufferBooksAndAuthNV :=
  mk_wBuf_nv (op25_localSetup [abiWOwnerKey]) (bufIns_vaultLive wBufMetas) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel)
    bufIns_lookups.1 bufIns_lookups.2.1 bufIns_lookups.2.2.1 bufIns_lookups.2.2.2.1
    bufIns_data_props.solvent (coreOk_of_dispatch_ok op25_dispatch_ok.choose_spec)

theorem withdrawBufferRejectsUnauthorizedNV_proved : WithdrawBufferRejectsUnauthorizedNV := by
  have S := op25_localSetup []
  have hPos : 0 < (withdrawBufferIx 40_000).size := by decide
  have hOp : byteArrayRead (withdrawBufferIx 40_000) 0 = IxOp.withdrawBuffer := by decide
  obtain ⟨hFail, hKeep⟩ := withdrawBufferRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (withdrawBufferIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op25_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.bufAuth, hFail, hKeep, hSignedOk⟩

private theorem mk_cRew_nv {c : Chain} {pid dex mkt rewAuth mint vault destTok : Pubkey}
    {d0 m0 v0 dst0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (claimRewardMetas dex mkt rewAuth mint vault destTok) [rewAuth]
      (claimRewardIx amt) pid)
    (hLive : VaultLive c (claimRewardMetas dex mkt rewAuth mint vault destTok))
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < (claimRewardIx amt).size)
    (hOp : byteArrayRead (claimRewardIx amt) 0 = IxOp.claimReward) (hAmtPos : 0 < amt)
    (hAmtNe0 : (amt == 0) = false)
    (hAmtRead : byteArrayReadU64 (claimRewardIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLm : c.accts mkt = some m0)
    (hLv : c.accts vault = some v0) (hLdst : c.accts destTok = some dst0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hOk : coreOk c pid (claimRewardMetas dex mkt rewAuth mint vault destTok) [rewAuth]
      (claimRewardIx amt) = true) :
    ClaimRewardBooksAndAuthNV := by
  obtain ⟨dex', mkt', auth', mint', vault', dst', tok', rest', d', m', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, _, hSpl⟩ :=
    claimRewardBooksAndAuth_proved c pid (claimRewardMetas dex mkt rewAuth mint vault destTok)
      [rewAuth] (claimRewardIx amt) hS hLive hNe22 hPos hOp hOk
  unfold claimRewardMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLdst
  have hClaimEq : (if byteArrayReadU64 (claimRewardIx amt) 1 == 0 then
      (Market.readBytes (c.acctOrEmpty mkt).data).rewardAccrued
      else byteArrayReadU64 (claimRewardIx amt) 1) = amt := by
    rw [hAmtRead, hAmtNe0]
    rfl
  exact ⟨c, pid, dex, mkt, rewAuth, mint, vault, destTok, d0, m0, v0, dst0, d', m', v', dst'', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLm, hLv, hLdst, hSol0, hOk,
    hdFound, hmFound, hvFound, hdstFound,
    by rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tr ..).1, hClaimEq, hDexEq],
    by rw [congrArg Dex.totalRewards hdRead, (dex_with_vb_tr ..).2, hClaimEq, hDexEq],
    by rw [congrArg Market.rewardAccrued hmRead, mkt_with_rew, hClaimEq, hMktEq],
    by rw [hvAmt, hClaimEq, hVaultEq],
    by rw [hdstAmt, hClaimEq, hDestEq], hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem claimRewardBooksAndAuthNV_proved : ClaimRewardBooksAndAuthNV :=
  mk_cRew_nv (op21_localSetup [abiWOwnerKey]) (bufIns_vaultLive cRewMetas) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide +kernel)
    bufIns_lookups.1 bufIns_lookups.2.1 bufIns_lookups.2.2.1 bufIns_lookups.2.2.2.1
    bufIns_data_props.solvent (coreOk_of_dispatch_ok op21_dispatch_ok.choose_spec)

theorem claimRewardRejectsUnauthorizedNV_proved : ClaimRewardRejectsUnauthorizedNV := by
  have S := op21_localSetup []
  have hPos : 0 < (claimRewardIx 40_000).size := by decide
  have hOp : byteArrayRead (claimRewardIx 40_000) 0 = IxOp.claimReward := by decide
  obtain ⟨hFail, hKeep⟩ := claimRewardRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWMintKey, false⟩
    ⟨abiVaultKey, true⟩ ⟨abiWDestKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (claimRewardIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op21_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWMintKey, abiVaultKey,
    abiWDestKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.rewRec, hFail, hKeep, hSignedOk⟩

/-- Master completeness proof for all 4 `BufferAndIns` VaultOps opcodes (8 promises + 8 NVs). -/
theorem bufferAndIns_complete : BufferAndInsPromises :=
  ⟨withdrawInsuranceBooksAndAuth_proved, withdrawInsuranceRejectsUnauthorized_proved,
   depositBufferBooksAndSolvency_proved, depositBufferRejectsUnsigned_proved,
   withdrawBufferBooksAndAuth_proved, withdrawBufferRejectsUnauthorized_proved,
   claimRewardBooksAndAuth_proved, claimRewardRejectsUnauthorized_proved,
   withdrawInsuranceBooksAndAuthNV_proved, withdrawInsuranceRejectsUnauthorizedNV_proved,
   depositBufferBooksAndSolvencyNV_proved, depositBufferRejectsUnsignedNV_proved,
   withdrawBufferBooksAndAuthNV_proved, withdrawBufferRejectsUnauthorizedNV_proved,
   claimRewardBooksAndAuthNV_proved, claimRewardRejectsUnauthorizedNV_proved⟩

end Percolator.Core.Proofs
