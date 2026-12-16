import Percolator.Verify.TypedCoreCpiDischarge
import LeanSVM.Verify.Hygiene

/-!
# Core Op 9 (`WithdrawInsurance`) SPL Del-Zero Frame (Issue #148)

Proves that compiled `CPI.tokenTransferCheckedSigned` under `defaultCpiHandler` preserves
every byte at `x ≥ STACK_MEM_HI` outside the two 8-byte SPL balance fields (`source.dataPtr + 64`
and `dest.dataPtr + 64`) when `delOpt = 0` and `isNative = 0`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitCoreReadback

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.SymExec LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.Core.VaultOps Percolator.InsuranceModule
open Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge

private theorem rd24_of_span {s u : SvmState} {p : Ptr}
    (hp : p.toNat + 32 ≤ 2 ^ 64) (hEq : ∀ y, inSpanNat p 40 y → s.mem y = u.mem y) :
    memReadU64 s.mem (p + 24) = u.readU64 (p + 24) := by
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hp24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by omega)
  refine (memReadU64_eq_readU64 s (p + 24)).trans (readU64_eq_of_memEqRange (by omega) fun y hy => ?_)
  unfold inSpan at hy
  exact hEq y ⟨by omega, by omega⟩

private theorem disj_buf {buf p q : Ptr} {a b n m : Nat}
    (hp : p.toNat = buf.toNat + a) (hq : q.toNat = buf.toNat + b)
    (hsep : a + n ≤ b ∨ b + m ≤ a) {y : Ptr} (hy : inSpanNat p n y) : ¬ inSpanNat q m y := by
  unfold inSpanNat at hy ⊢
  omega

private theorem mirrorTransfer_delZero_frame
    {tokProg source mint dest auth : AccountView} {accs4 amount signersPtr : UInt64} {dec : UInt8}
    {s0 sMid sPost : SvmState}
    (hHand : sMid.cpiHandler = defaultCpiHandler)
    (hFr0 : MemStackOr s0 sMid (fun _ => False))
    (hSp : 344 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hE0 : sMid.readU64 (accs4 + 0) = source) (hE1 : sMid.readU64 (accs4 + 8) = mint)
    (hE2 : sMid.readU64 (accs4 + 16) = dest) (hE3 : sMid.readU64 (accs4 + 24) = auth)
    (hTok : inAccMem tokProg 88) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrc : inAccMem source 253) (hDst : inAccMem dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0)
    (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hOk : SplTokenSpecs.mirrorExecTransferChecked tokProg accs4 amount dec signersPtr sMid =
      .ok () sPost) :
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr source + 64) 8 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x →
      sPost.mem x = s0.mem x := by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSrc1 := hSrc.1
  have hSrc2 := hSrc.2
  have hDst1 := hDst.1
  have hDst2 := hDst.2
  have hTok1 := hTok.1
  have hTok2 := hTok.2
  have hSrcD : (AccountView.dataPtr source).toNat = source.toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hDstD : (AccountView.dataPtr dest).toNat = dest.toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  unfold SplTokenSpecs.mirrorExecTransferChecked at hOk
  svm_symexec hOk 17
  obtain ⟨rc, sMid14, hcpi, hreq⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hrc, rfl⟩ := (require_ok_iff ..).mp hreq
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have hFr1 : MemStackOr sMid sMid₁₃ (fun _ => False) := by svm_frame_close
  have hFr : MemStackOr s0 sMid₁₃ (fun _ => False) :=
    (hFr0.trans_union hFr1).weaken (fun _ h => h.elim id id)
  have hBuf : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
    have := halloc
    omega
  have hNoW : ∀ q : UInt64, q.toNat ≤ 344 → (buf + q).toNat = buf.toNat + q.toNat := fun q hq =>
    u64_add_toNat_noWrap (by omega)
  have hP0 : (buf + 104).toNat = buf.toNat + 104 := hNoW 104 (by decide)
  have hP1 : (buf + 104 + 56).toNat = buf.toNat + 160 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 160 (by decide))
  have hP2 : (buf + 104 + 112).toNat = buf.toNat + 216 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 216 (by decide))
  have hP3 : (buf + 104 + 168).toNat = buf.toNat + 272 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 272 (by decide))
  have hQ0 : (buf + 40).toNat = buf.toNat + 40 := hNoW 40 (by decide)
  have hQ1 : (buf + 40 + 16).toNat = buf.toNat + 56 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 56 (by decide))
  have hQ2 : (buf + 40 + 32).toNat = buf.toNat + 72 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 72 (by decide))
  have hQ3 : (buf + 40 + 48).toNat = buf.toNat + 88 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 88 (by decide))
  have hW13 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hW0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE0 ▸ hwriteAccountInfo)
  have hW1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE1 ▸ hwriteAccountInfo_1)
  have hW2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE2 ▸ hwriteAccountInfo_2)
  have hW3 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE3 ▸ hwriteAccountInfo_3)
  have hWM0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) (hE0 ▸ hwriteMeta)
  have hWM1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) (hE1 ▸ hwriteMeta_1)
  have hWM2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) (hE2 ▸ hwriteMeta_2)
  have hWM3 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) (hE3 ▸ hwriteMeta_3)
  have hHand13 : sMid₁₃.cpiHandler = defaultCpiHandler := by
    rw [hW13.2.1, hW3.2.1, hW2.2.1, hW1.2.1, hW0.2.1, hWM3.2.1, hWM2.2.1, hWM1.2.1, hWM0.2.1,
      hsMid₄, hsMid₃, hsMid₂, hsMid₁]
    exact hHand
  have hAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sMid₁₃.mem x = s0.mem x := fun x hx =>
    hFr x (fun h => h.elim (fun hlo => by omega) id)
  let inv := decodeCpiInvocation sMid₁₃.mem buf (buf + 104) 4 signersPtr
    (if (signersPtr == 0) = true then 0 else 1)
    sMid₁₃.callerProgramId sMid₁₃.txDataAllocated sMid₁₃.callerSlotPrivileges
    sMid₁₃.slot sMid₁₃.epochStartTimestamp sMid₁₃.epoch sMid₁₃.leaderScheduleEpoch
    sMid₁₃.unixTimestamp sMid₁₃.rent sMid₁₃.callerSlotOrigDataLens
  have hInv : isSplTokenV1Inv sMid₁₃.mem inv ∧ inv.dataLen ≥ 10 ∧ sMid₁₃.mem inv.dataPtr = 12 ∧
      inv.metasLen = 4 ∧ inv.metasPtr ≠ 0 ∧
      ∃ sI mI dI aI, inv.infos = [sI, mI, dI, aI] ∧
        sI.dataPtr = AccountView.dataPtr source ∧ dI.dataPtr = AccountView.dataPtr dest ∧
        memReadU64 sMid₁₃.mem inv.metasPtr = sI.keyPtr ∧
        memReadU64 sMid₁₃.mem (inv.metasPtr + 16) = mI.keyPtr ∧
        memReadU64 sMid₁₃.mem (inv.metasPtr + 16 + 16) = dI.keyPtr ∧
        memReadU64 sMid₁₃.mem (inv.metasPtr + 16 + 16 + 16) = aI.keyPtr := by
    have hEq2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by
      rw [u64_add_assoc, u64_add_assoc, u64_add_assoc]
      rfl
    have hS9 := hW0.2.2.2.2.2.2.2.2.2.2.2
    have hS10 := hW1.2.2.2.2.2.2.2.2.2.2.2
    have hS11 := hW2.2.2.2.2.2.2.2.2.2.2.2
    have hS12 := hW3.2.2.2.2.2.2.2.2.2.2.2
    have hS13 := hW13.2.2.2.2.2.2.2.2.2
    have hProgPtr : memReadU64 sMid₁₃.mem buf = AccountView.keyPtr tokProg :=
      (memReadU64_eq_readU64 sMid₁₃ buf).trans hW13.2.2.2.2.1
    have hMetasPtr : memReadU64 sMid₁₃.mem (buf + 8) = buf + 40 :=
      (memReadU64_eq_readU64 sMid₁₃ (buf + 8)).trans hW13.2.2.2.2.2.1
    have hMetasLen : memReadU64 sMid₁₃.mem (buf + 16) = 4 :=
      (memReadU64_eq_readU64 sMid₁₃ (buf + 16)).trans hW13.2.2.2.2.2.2.1
    have hDataPtr : memReadU64 sMid₁₃.mem (buf + 24) = buf + 328 :=
      (memReadU64_eq_readU64 sMid₁₃ (buf + 24)).trans hW13.2.2.2.2.2.2.2.1
    have hDataLen : memReadU64 sMid₁₃.mem (buf + 32) = 10 :=
      (memReadU64_eq_readU64 sMid₁₃ (buf + 32)).trans hW13.2.2.2.2.2.2.2.2.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h10 : (10 : UInt64).toNat = 10 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hMPtrNe : buf + 40 ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h
      rw [hQ0] at this
      change buf.toNat + 40 = 0 at this
      omega
    have hK0 : memReadU64 sMid₁₃.mem (buf + 104) = AccountView.keyPtr source := by
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 104)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans
        hW0.2.2.2.2.1)
      have hy' : inSpanNat (buf + 104) 40 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hP0 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hP0 hP3 (Or.inl (by decide)) hy'),
        hS11 y (disj_buf hP0 hP2 (Or.inl (by decide)) hy'),
        hS10 y (disj_buf hP0 hP1 (Or.inl (by decide)) hy')]
    have hK1 : memReadU64 sMid₁₃.mem (buf + 104 + 56) = AccountView.keyPtr mint := by
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 104 + 56)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hW1.2.2.2.2.1)
      have hy' : inSpanNat (buf + 104 + 56) 40 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hP1 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hP1 hP3 (Or.inl (by decide)) hy'),
        hS11 y (disj_buf hP1 hP2 (Or.inl (by decide)) hy')]
    have hK2 : memReadU64 sMid₁₃.mem (buf + 104 + 56 + 56) = AccountView.keyPtr dest := by
      rw [hEq2]
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 104 + 112)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hW2.2.2.2.2.1)
      have hy' : inSpanNat (buf + 104 + 112) 40 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hP2 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hP2 hP3 (Or.inl (by decide)) hy')]
    have hK3 : memReadU64 sMid₁₃.mem (buf + 104 + 56 + 56 + 56) = AccountView.keyPtr auth := by
      have hEq3 : buf + 104 + 56 + 56 + 56 = buf + 104 + 168 := by
        simp only [u64_add_assoc]
        rfl
      rw [hEq3]
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 104 + 168)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hW3.2.2.2.2.1)
      have hy' : inSpanNat (buf + 104 + 168) 40 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      exact hS13 y (disj_buf hP3 (Nat.add_zero _).symm (Or.inr (by decide)) hy')
    have hM0 : memReadU64 sMid₁₃.mem (buf + 40) = AccountView.keyPtr source := by
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 40)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hWM0.2.2.2.2.1)
      have hy' : inSpanNat (buf + 40) 10 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hQ0 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hQ0 hP3 (Or.inl (by decide)) hy'),
        hS11 y (disj_buf hQ0 hP2 (Or.inl (by decide)) hy'),
        hS10 y (disj_buf hQ0 hP1 (Or.inl (by decide)) hy'),
        hS9 y (disj_buf hQ0 hP0 (Or.inl (by decide)) hy'),
        hWM3.2.2.2.2.2.2.2 y (disj_buf hQ0 hQ3 (Or.inl (by decide)) hy'),
        hWM2.2.2.2.2.2.2.2 y (disj_buf hQ0 hQ2 (Or.inl (by decide)) hy'),
        hWM1.2.2.2.2.2.2.2 y (disj_buf hQ0 hQ1 (Or.inl (by decide)) hy')]
    have hM1 : memReadU64 sMid₁₃.mem (buf + 40 + 16) = AccountView.keyPtr mint := by
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 40 + 16)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hWM1.2.2.2.2.1)
      have hy' : inSpanNat (buf + 40 + 16) 10 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hQ1 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hQ1 hP3 (Or.inl (by decide)) hy'),
        hS11 y (disj_buf hQ1 hP2 (Or.inl (by decide)) hy'),
        hS10 y (disj_buf hQ1 hP1 (Or.inl (by decide)) hy'),
        hS9 y (disj_buf hQ1 hP0 (Or.inl (by decide)) hy'),
        hWM3.2.2.2.2.2.2.2 y (disj_buf hQ1 hQ3 (Or.inl (by decide)) hy'),
        hWM2.2.2.2.2.2.2.2 y (disj_buf hQ1 hQ2 (Or.inl (by decide)) hy')]
    have hM2 : memReadU64 sMid₁₃.mem (buf + 40 + 16 + 16) = AccountView.keyPtr dest := by
      have hEqM2 : buf + 40 + 16 + 16 = buf + 40 + 32 := by
        simp only [u64_add_assoc]
        rfl
      rw [hEqM2]
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 40 + 32)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hWM2.2.2.2.2.1)
      have hy' : inSpanNat (buf + 40 + 32) 10 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hQ2 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hQ2 hP3 (Or.inl (by decide)) hy'),
        hS11 y (disj_buf hQ2 hP2 (Or.inl (by decide)) hy'),
        hS10 y (disj_buf hQ2 hP1 (Or.inl (by decide)) hy'),
        hS9 y (disj_buf hQ2 hP0 (Or.inl (by decide)) hy'),
        hWM3.2.2.2.2.2.2.2 y (disj_buf hQ2 hQ3 (Or.inl (by decide)) hy')]
    have hM3 : memReadU64 sMid₁₃.mem (buf + 40 + 16 + 16 + 16) = AccountView.keyPtr auth := by
      have hEqM3 : buf + 40 + 16 + 16 + 16 = buf + 40 + 48 := by
        simp only [u64_add_assoc]
        rfl
      rw [hEqM3]
      refine (memReadU64_eq_readU64 sMid₁₃ (buf + 40 + 48)).trans
        ((readU64_eq_of_memEqRange (by omega) fun y hy => ?_).trans hWM3.2.2.2.2.1)
      have hy' : inSpanNat (buf + 40 + 48) 10 y := by
        unfold inSpan at hy
        exact ⟨by omega, by omega⟩
      rw [hS13 y (disj_buf hQ3 (Nat.add_zero _).symm (Or.inr (by decide)) hy'),
        hS12 y (disj_buf hQ3 hP3 (Or.inl (by decide)) hy'),
        hS11 y (disj_buf hQ3 hP2 (Or.inl (by decide)) hy'),
        hS10 y (disj_buf hQ3 hP1 (Or.inl (by decide)) hy'),
        hS9 y (disj_buf hQ3 hP0 (Or.inl (by decide)) hy')]
    have hTokEq : memReadPubkey sMid₁₃.mem (AccountView.keyPtr tokProg) = splTokenProgId := by
      have hK8 : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      refine (memReadPubkey_eq_readPubkey sMid₁₃ _).trans ((readPubkey_eq_of_memEqRange (by omega)
        fun y hy => hAbv y (by
          unfold inSpan at hy
          omega)).trans hTokId)
    have hOp12 : sMid₁₃.mem (buf + 328) = 12 := by
      have hB328 : (buf + 328).toNat = buf.toNat + 328 := hNoW 328 (by decide)
      have hPt : inSpanNat (buf + 328) 1 (buf + 328) := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      rw [hS13 _ (disj_buf hB328 (Nat.add_zero _).symm (Or.inr (by decide)) hPt),
        hS12 _ (disj_buf hB328 hP3 (Or.inr (by decide)) hPt),
        hS11 _ (disj_buf hB328 hP2 (Or.inr (by decide)) hPt),
        hS10 _ (disj_buf hB328 hP1 (Or.inr (by decide)) hPt),
        hS9 _ (disj_buf hB328 hP0 (Or.inr (by decide)) hPt),
        hWM3.2.2.2.2.2.2.2 _ (disj_buf hB328 hQ3 (Or.inr (by decide)) hPt),
        hWM2.2.2.2.2.2.2.2 _ (disj_buf hB328 hQ2 (Or.inr (by decide)) hPt),
        hWM1.2.2.2.2.2.2.2 _ (disj_buf hB328 hQ1 (Or.inr (by decide)) hPt),
        hWM0.2.2.2.2.2.2.2 _ (disj_buf hB328 hQ0 (Or.inr (by decide)) hPt)]
      have hB337 : (buf + 328 + 9).toNat = buf.toNat + 337 :=
        (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 337 (by decide))
      have hB329 : (buf + 328 + 1).toNat = buf.toNat + 329 :=
        (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 329 (by decide))
      rw [hsMid₄, hsMid₃, hsMid₂]
      rw [mem_writeU8_ne _ _ _ _ (fun hEq => by
        have := congrArg UInt64.toNat hEq
        omega)]
      rw [mem_writeU64_outside_span _ _ _ _ (by omega) (fun hIn => by
        unfold inSpan at hIn
        have : (8 : UInt64).toNat = 8 := rfl
        omega)]
      rw [u64_add_0]
      exact mem_writeU8_same _ (buf + 328) 12
    have hD0 : memReadU64 sMid₁₃.mem (buf + 104 + 24) = AccountView.dataPtr source := by
      refine (rd24_of_span (by omega) (fun y hy => ?_)).trans hW0.2.2.2.2.2.2.2.1
      rw [hS13 y (disj_buf hP0 (Nat.add_zero _).symm (Or.inr (by decide)) hy),
        hS12 y (disj_buf hP0 hP3 (Or.inl (by decide)) hy),
        hS11 y (disj_buf hP0 hP2 (Or.inl (by decide)) hy),
        hS10 y (disj_buf hP0 hP1 (Or.inl (by decide)) hy)]
    have hD2 : memReadU64 sMid₁₃.mem (buf + 104 + 56 + 56 + 24) = AccountView.dataPtr dest := by
      rw [hEq2]
      refine (rd24_of_span (by omega) (fun y hy => ?_)).trans hW2.2.2.2.2.2.2.2.1
      rw [hS13 y (disj_buf hP2 (Nat.add_zero _).symm (Or.inr (by decide)) hy),
        hS12 y (disj_buf hP2 hP3 (Or.inl (by decide)) hy)]
    dsimp only [inv, decodeCpiInvocation]
    rw [hProgPtr, hMetasPtr, hMetasLen, hDataPtr, hDataLen, show (4 : UInt64).toNat = 4 from rfl]
    dsimp only [decodeCpiInfos]
    refine ⟨?_, UInt64.le_refl 10, hOp12, rfl, hMPtrNe, _, _, _, _, rfl, hD0, hD2,
      hM0.trans hK0.symm, hM1.trans hK1.symm, hM2.trans hK2.symm, hM3.trans hK3.symm⟩
    unfold isSplTokenV1Inv
    have hSpl := congrArg (fun k => (k.w0, k.w1, k.w2, k.w3)) hTokEq
    simp only [memReadPubkey, splTokenProgId, Prod.mk.injEq] at hSpl
    exact hSpl
  obtain ⟨hSplInv, hDL10, hOp12, hMLen, hMPtr, sI, mI, dI, aI, hInfos, hSD, hDD, hM0, hM1, hM2, hM3⟩ := hInv
  have hDel13 : memReadU32 sMid₁₃.mem (sI.dataPtr + 72) = 0 := by
    rw [hSD]
    have h72 : (AccountView.dataPtr source + 72).toNat = source.toNat + 160 :=
      (u64_add_toNat_noWrap (a := AccountView.dataPtr source) (b := 72) (by
        have : (72 : UInt64).toNat = 72 := rfl
        omega)).trans (by
        have : (72 : UInt64).toNat = 72 := rfl
        omega)
    refine (memReadU32_eq_readU32 sMid₁₃ _).trans ((readU32_eq_of_memEqRange (by omega) fun y hy =>
      hAbv y (by
        unfold inSpan at hy
        omega)).trans hDel0)
  have hNat13 : memReadU32 sMid₁₃.mem (sI.dataPtr + 109) = 0 := by
    rw [hSD]
    have h109 : (AccountView.dataPtr source + 109).toNat = source.toNat + 197 :=
      (u64_add_toNat_noWrap (a := AccountView.dataPtr source) (b := 109) (by
        have : (109 : UInt64).toNat = 109 := rfl
        omega)).trans (by
        have : (109 : UInt64).toNat = 109 := rfl
        omega)
    refine (memReadU32_eq_readU32 sMid₁₃ _).trans ((readU32_eq_of_memEqRange (by omega) fun y hy =>
      hAbv y (by
        unfold inSpan at hy
        omega)).trans hNonNat)
  intro x hx hNS hND
  have hS64 : (AccountView.dataPtr source + 64).toNat = source.toNat + 152 :=
    (u64_add_toNat_noWrap (a := AccountView.dataPtr source) (b := 64) (by
      have : (64 : UInt64).toNat = 64 := rfl
      omega)).trans (by
      have : (64 : UInt64).toNat = 64 := rfl
      omega)
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 :=
    (u64_add_toNat_noWrap (a := AccountView.dataPtr dest) (b := 64) (by
      have : (64 : UInt64).toNat = 64 := rfl
      omega)).trans (by
      have : (64 : UInt64).toNat = 64 := rfl
      omega)
  have h14 := sysInvokeSignedC_mem_eq_of_proposed_eq hcpi (x := x) fun prop hCall => by
    rw [hHand13] at hCall
    obtain ⟨dst', auth', hDstOr, _, _, _, _, hRes⟩ :=
      SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sMid₁₃.mem prop inv
        sI mI dI aI hSplInv hDL10 hOp12 hInfos hMLen hMPtr hM0 hM1 hM2 hM3 hCall
    have hDstNW : (dst'.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
      rcases hDstOr with rfl | rfl
      · rw [hSD]
        omega
      · rw [hDD]
        omega
    have hNotDst : ¬ inSpan (dst'.dataPtr + 64) 8 x := by
      rcases hDstOr with rfl | rfl
      · exact hSD ▸ hNS
      · exact hDD ▸ hND
    have hFrame := (defaultCpiHandler_splTransferChecked_delZero_frame sMid₁₃.mem prop _
      sI mI dst' auth' [] hSplInv hDL10 hOp12 hRes hCall hDel13 hNat13 (by
        rw [hSD]
        omega) hDstNW).2
    exact hFrame x (hSD ▸ hNS) hNotDst
  exact h14.trans (hAbv x hx)

/-- Under `defaultCpiHandler`, `CPI.tokenTransferCheckedSigned` preserves every byte `x ≥ STACK_MEM_HI`
    outside the two 8-byte SPL balances when `delOpt = 0` and `isNative = 0`. -/
theorem splSigned_delZero_frame
    {tokProg source mint dest auth : AccountView} {amount : UInt64} {dec bump : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSp : 449 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok : inAccMem tokProg 88) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrc : inAccMem source 253) (hDst : inAccMem dest 253)
    (hDel0 : s0.readU32 (AccountView.dataPtr source + 72) = 0)
    (hNonNat : s0.readU32 (AccountView.dataPtr source + 109) = 0)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest auth amount dec
      tagU32 keySeedPtr bump s0 = .ok () sPost) :
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr source + 64) 8 x →
      ¬ inSpan (AccountView.dataPtr dest + 64) 8 x →
      sPost.mem x = s0.mem x := by
  unfold CPI.tokenTransferCheckedSigned at hOk
  svm_symexec hOk 15
  have hS1 := hstack.1
  have hS2 := hstack.2
  have hHand15 : s0₁₅.cpiHandler = defaultCpiHandler := by
    rw [hs0₁₅, hs0₁₄, hs0₁₃, hs0₁₂, hs0₁₁, hs0₁₀, hs0₉, hs0₈, hs0₇, hs0₆, hs0₅, hs0₄, hs0₃, hs0₂, hs0₁]
    exact hHand
  exact mirrorTransfer_delZero_frame hHand15 (by svm_frame_close) ⟨by omega, by omega⟩
    (by svm_frame_close) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close)
    hTok hTokId hSrc hDst hDel0 hNonNat hOk

#print axioms splSigned_delZero_frame

end Percolator.Verify.TypedInsDelayedExitCoreReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitCoreReadback."
