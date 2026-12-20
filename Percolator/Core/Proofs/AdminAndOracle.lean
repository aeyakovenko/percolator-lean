import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Abi.AdminAndOracle
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.PromiseCoreWaveHandlersSimple
import Percolator.Verify.PromiseCoreWindDownFwd

/-!
# Percolator.Core.Proofs.AdminAndOracle

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for
the SimpleOps lifecycle and oracle opcodes (`Op 0 InitDex`, `Op 5 InitPortfolio`,
`Op 4 UpdateOracle`, `Op 2 CreateMarket`, `Op 19 CloseAccount`), reusing
`Percolator.Verify.AbstractSimpleSpecs`, `PromiseCoreWaveHandlersSimple`, and
`PromiseCoreWindDownFwd`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.SimpleOps Percolator.Core.Kernels Percolator.Core.Abi
open Percolator.Verify
open Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.PromiseCoreWaveHandlersSimple
open Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ### 1. Shared Dispatch, Byte-Array & Commit-Frame Helpers -/

private theorem req_ok {b : Bool} {e : UInt64} {s : SvmState} (hb : b = true) :
    SolanaM.require b e s = .ok () s := by
  unfold SolanaM.require
  rw [ite_eq_left hb]
  rfl

private theorem mulDiv64Ceil_small (a b d q : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNz : a ≠ 0 ∧ b ≠ 0) (hSmall : a ||| b ≤ 4294967295)
    (hMul : a.toNat * b.toNat = q.toNat * d.toNat) (hRem : a * b % d = 0) :
    LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s := by
  unfold LeanSVM.Math.mulDiv64Ceil
  rw [bind_ok (req_ok (bne_iff_ne.mpr hd))]
  have hZ : (a == 0 || b == 0) = false := by
    simp [beq_false_of_ne hNz.1, beq_false_of_ne hNz.2]
  rw [ite_eq_right (by simp [hZ])]
  have hdPos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz)
  have hDiv : a.toNat * b.toNat / d.toNat = q.toNat := by
    rw [hMul, Nat.mul_div_cancel _ hdPos]
  have hMd : LeanSVM.Math.mulDiv64 a b d s = .ok q s :=
    (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨hdPos, hDiv.symm, rfl⟩
  rw [bind_ok hMd, ite_eq_left hSmall, ite_eq_left (beq_iff_eq.mpr hRem)]
  rfl

private theorem dispatch_op_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0)
        ACC_MEM_LO (serializeTx c ms sg ix pid) :=
  Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos

private theorem coreOk_true_iff {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    coreOk c pid ms sg ix = true ↔
      ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
  unfold coreOk Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u t =>
    cases u
    simp
  | err e s =>
    simp

private theorem runCore_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    runCore c pid ms sg ix = commitTx c ms sg t := by
  unfold runCore executeChainTxn
  simp [h]

private theorem reject_of_no_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hNo : ∀ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () t) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  unfold coreOk runCore executeChainTxn Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u t =>
    cases u
    exact absurd h (hNo t)
  | err e s =>
    exact ⟨rfl, by simp [h]⟩

private theorem byteArrayRead_replicate_zero (n off : Nat) :
    byteArrayRead ⟨Array.replicate n 0⟩ off = 0 := by
  unfold byteArrayRead
  split
  · rename_i h
    change (Array.replicate n (0 : UInt8))[off]'(by simpa [ByteArray.size] using h) = 0
    simp
  · rfl

private theorem byteArrayReadU32_replicate_zero (n off : Nat) :
    byteArrayReadU32 ⟨Array.replicate n 0⟩ off = 0 := by
  unfold byteArrayReadU32
  simp only [byteArrayRead_replicate_zero]
  rfl

private theorem frameCommit1_local {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {k : Nat} (hLive : Live c m)
    (b : TxSlotBundle c m sg ix p k) (i : Fin k) (nd : b.nonDup i = true)
    {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size)
    {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧
    ∀ key, key ≠ b.key i → (c.accts key = none → metaIsWritable m key = false) →
      (commitTx c m sg t).accts key = c.accts key := by
  have frame : MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) :=
    fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx
  refine ⟨frame, fun key hne hnew => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (fun _ _ he hm => hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm)))))
    hnew (hLive key)⟩

private theorem frameCommit2_local {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {k : Nat} (hLive : Live c m)
    (b : TxSlotBundle c m sg ix p k) (i j : Fin k)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {szi szj : UInt64} (hszi : szi.toNat ≤ (b.acct i).data.size)
    (hszj : szj.toNat ≤ (b.acct j).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr i.val) szi x ∨
      inSpan (b.dataPtr j.val) szj x)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val, j.val]) ∧
    ∀ key, key ≠ b.key i → key ≠ b.key j →
      (c.accts key = none → metaIsWritable m key = false) →
      (commitTx c m sg t).accts key = c.accts key := by
  have frame : MemStackOr b.sPre t (b.inDirtyDataSlots [i.val, j.val]) :=
    fr.weaken fun _ hx => hx.elim
      (fun h => slotDirty b ni (by simp) hszi h)
      (fun h => slotDirty b nj (by simp) hszj h)
  refine ⟨frame, fun key hni hnj hnew => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (fun idx _ he hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h0 | h1
      · exact hni (he.symm.trans (congrArg b.key (Fin.ext h0)))
      · exact hnj (he.symm.trans (congrArg b.key (Fin.ext h1))))
    hnew (hLive key)⟩

private theorem lamports_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} (nd : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := b.slot_info nd
  have h72 : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 :=
    u64_add_toNat_noWrap (by
      have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  unfold inSlotFull inSpan inSpanNat at *
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-! ### 2a. Op 0 (`IxOp.initDex`) Promises & Non-Vacuity Witnesses -/

private theorem owner213_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} (nd : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 213 x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := b.slot_info nd
  have hOwn := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  unfold inSlotFull inSpan inSpanNat at *
  have h213 : (213 : UInt64).toNat = 213 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

private theorem dataSpan_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} (nd : b.nonDup i = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size)
    {x : Ptr} (hx : inSpan (b.dataPtr i.val) sz x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := b.slot_info nd
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change inSpan (AccountView.dataPtr (b.slotPtr i.val)) sz x at hx
  unfold inSlotFull inSpan inSpanNat at *
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

private theorem initDex_tokProg_and_splAmount {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p) :
    b.tokProgKey = splTokenProgId ∧
    (b.mintKey ≠ nativeMintPubkey → splBalance t (b.tx.slotPtr 3) = 0) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound bounds unpack
  have hTokEq : b'.tokProgKey = b.tokProgKey := rfl
  have hMintEq : b'.mintKey = b.mintKey := rfl
  have hSlot3Eq : b'.tx.slotPtr 3 = b.tx.slotPtr 3 := rfl
  rw [← hTokEq, ← hMintEq, ← hSlot3Eq]
  have nd := b'.allNonDup
  obtain ⟨_, run⟩ := bind_checkSigner_ok (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := bind_checkWritable_ok run
  obtain ⟨⟨⟩, _, ⟨rfl, _, old, hOld, _, size, _, hv⟩, run⟩ :=
    via (SvmPeel.bind_require_ok run).2 (freshChecked b'.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨hTokId, rfl⟩, run⟩ := via run (AbstractVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨hSysId, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨_, _, ⟨_, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  have policy := defaultCpiHandler_satisfies_cpiPolicyAgave p
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :=
    FrameAuto.slot_subspan (b := b'.tx) (nd i)
      (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b'.tx.slot_info (nd ⟨0, by decide⟩), b'.tx.slot_info (nd ⟨1, by decide⟩),
     b'.tx.slot_info (nd ⟨2, by decide⟩), b'.tx.slot_info (nd ⟨3, by decide⟩),
     b'.tx.slot_info (nd ⟨4, by decide⟩), b'.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have k0 := keyPtr_toNat_of_lt (a := b'.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b'.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b'.tx.slotPtr 4) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b'.tx.slotPtr 3) (by omega)
  have data3 := dataPtr_toNat_of_lt (a := b'.tx.slotPtr 3) (by omega)
  let W (x : Ptr) := inSpan (b'.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b'.tx.slotPtr 3)) 213 x
  have keyOf {i : Fin 6} {k} (h : accKey b'.tx.sPre (b'.tx.slotPtr i.val) = k) :
      b'.tx.key i = k := (b'.tx.lift_read_keyPtr (nd i)).symm.trans h
  have ⟨W1, hH1, hSpLo1, hSpHi1⟩ :
      MemStackOr b'.tx.sPre sTop W ∧ sTop.cpiHandler = defaultCpiHandler ∧
      1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hK13 : accKey b'.tx.sPre (b'.tx.slotPtr 1) ≠ accKey b'.tx.sPre (b'.tx.slotPtr 3) :=
        fun he => b'.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, hC, _, _, _, _, _, _, _, _, _, hFr, _⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by omega) hSysId
        i1.1 (by omega) i3.1 (by omega)
        (FrameAuto.slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      exact ⟨hFr.weaken fun _ hx => hx.elim Or.inl fun h => Or.inr (by
        change inSpan (b'.tx.slotPtr 3 + ABI.accLamportsOffset) 8 _ at h
        have h72 : (b'.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b'.tx.slotPtr 3).toNat + 72 :=
          u64_add_toNat_noWrap (by
            have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
            omega)
        unfold inSpan at h ⊢
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h213 : (213 : UInt64).toNat = 213 := rfl
        omega), hC, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have hVault := FrameAuto.slot_subspan (b := b'.tx) (nd 3)
    (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) :=
    FrameAuto.slot_base_span (i := i) (b := b'.tx) (w := 88) (by simp [FrameAuto.slotSize, pad])
  have hdr {s} (fr : MemStackOr b'.tx.sPre s W) (i : Fin 6) (hm : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (FrameAuto.slot_spanValid (head i) (nd i)) fun x hx hW => hW.elim
      (fun h1 => not_inSpan_of_spansDisjoint
        (FrameAuto.slots_disjoint (head i) (fits 1) (fun eq => hm (eq ▸ by decide)) (nd i) (nd 1)) h1 hx)
      (fun h3 => not_inSpan_of_spansDisjoint
        (FrameAuto.slots_disjoint (head i) hVault (fun eq => hm (eq ▸ by decide)) (nd i) (nd 3)) h3 hx)
  have keyAt {s} fr (i : Fin 6) h := (b'.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have h80 : (b'.tx.slotPtr 3 + 80).toNat = (b'.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have sysKey : b'.tx.key 5 = systemProgId := keyOf hSysId
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hSpHi1 i5.1 (by omega) ((keyAt W1 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b'.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b'.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b'.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, _, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) ((keyAt W2 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b'.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have hH3Def : sAssign.cpiHandler = defaultCpiHandler := h3.trans (h2.trans hH1)
  have hTokSpl : b'.tx.key 4 = splTokenProgId := by
    have hk4 : accKey sAssign (b'.tx.slotPtr 4) = b'.tx.key 4 := keyAt W3 ⟨4, by decide⟩ (by decide)
    rcases hTokId with h1 | h22
    · exact keyOf (i := ⟨4, by decide⟩) h1
    · exact absurd (hk4.trans (keyOf (i := ⟨4, by decide⟩) h22))
        (TypedToken2022Guard.defaultCpiHandler_tokenInitializeAccount3_not_2022 hH3Def (by omega) (by omega)
          i4.1 (by omega) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3)
  have hk4Spl : accKey sAssign (b'.tx.slotPtr 4) = splTokenProgId :=
    (keyAt W3 ⟨4, by decide⟩ (by decide)).trans hTokSpl
  obtain ⟨_, _, _, _, _, _, _, _, _, hBal, _, _, _, _⟩ :=
    tokenInitializeAccount3_memStackOr policy hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have fit : Dex.size.toNat ≤ (b'.tx.acct 0).data.size := by
    rw [acct_of_lookup hOld, size]
    exact Nat.le_refl _
  have _ := spansDisjoint_sub_left hv (o1 := Dex.quoteMintOff) (w1 := 32) (by decide)
    (dataKeyDisj b'.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
  have _ := spansDisjoint_sub_left hv (o1 := Dex.vaultPdaOff) (w1 := 32) (by decide)
    (dataKeyDisj b'.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit)
  have _ := hv.subspan (off := Dex.quoteMintOff) (subSz := 32) (by decide)
  have _ := hv.subspan (off := Dex.vaultPdaOff) (subSz := 32) (by decide)
  have _ := b'.tx.keyPtr_spanValid (nd 2)
  have _ := b'.tx.keyPtr_spanValid (nd 3)
  dsimp only [zeroWordsRun, Dex.copy_quoteMint, Dex.copy_vaultPda] at run
  svm_symexec run
  have hTail : MemStackOr sGen t (inSpan (AccountView.dataPtr (b'.tx.slotPtr 0)) Dex.size) := by
    svm_frame_close
  have hDexSp := FrameAuto.slot_data_span (b := b'.tx) (i := 0) (nd 0) (Nat.le_add_right_of_le fit)
  have hVSp := FrameAuto.slot_subspan (b := b'.tx) (i := 3) (off := ABI.accOwnerOffset) (w := 213) (nd 3)
    (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, pad])
  have hVUnch : AccMemUnchanged sGen t (AccountView.ownerPtr (b'.tx.slotPtr 3)) 213 :=
    hTail.accMemUnchanged (FrameAuto.slot_spanValid hVSp (nd 3)) fun x hx hd =>
      not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint hVSp hDexSp (by decide) (nd 3) (nd 0)) hd hx
  refine ⟨hTokSpl, fun hNotNative => ?_⟩
  have hNotNatBool : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2)) = false := by
    cases h : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2))
    · rfl
    · exfalso
      have hEq : readPubkey sAssign (AccountView.keyPtr (b'.tx.slotPtr 2)) = nativeMintPubkey :=
        (isNativeMintKey_iff_readPubkey sAssign _).mp h
      exact hNotNative ((keyAt W3 ⟨2, by decide⟩ (by decide)).symm.trans hEq)
  simp only [hNotNatBool, Bool.false_eq_true, ↓reduceIte] at hBal
  unfold splBalance SPL_TOKEN_AMOUNT_OFF at hBal ⊢
  have h64 : (AccountView.dataPtr (b'.tx.slotPtr 3) + 64).toNat =
      (AccountView.dataPtr (b'.tx.slotPtr 3)).toNat + 64 := u64_add_toNat_noWrap (by omega)
  have hBalEq : t.readU64 (AccountView.dataPtr (b'.tx.slotPtr 3) + 64) =
      sGen.readU64 (AccountView.dataPtr (b'.tx.slotPtr 3) + 64) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => (hVUnch x (by
      unfold inSpan at hx ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h213 : (213 : UInt64).toNat = 213 := rfl
      omega)).symm
  exact hBalEq.trans hBal

theorem initDexGenesisAndVault_proved : InitDexGenesisAndVault := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨b, old, hOld, hOldOwn, hOldSz, hOldMag, hWrtDex, hWrtV, _, ⟨bump, dec, frz, hDexRead⟩,
    hVOwn, hVLen, hVLam, hVMint, hVSplOwn, _, hVSt, hVDel, hVClose, hFrame, hHdr0⟩ :=
    initDex_genesis_effect S.bounds hRun
  obtain ⟨bS, hSig, _, _, _, _, _, _, _⟩ := handleInitDex_spec S.bounds hRun
  have hAdminSig : b.adminKey ∈ sg := hSig
  obtain ⟨hTokSpl, hBalZero⟩ := initDex_tokProg_and_splAmount S.bounds hRun b
  have nd := b.allNonDup
  have hLen : 6 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨admin, _ | ⟨mint, _ | ⟨vault, _ | ⟨tokProg, _ | ⟨sysProg, rest⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · let ms6 := dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest
    have hRc : runCore c pid ms6 sg ix = commitTx c ms6 sg t := runCore_of_ok hDisp
    have hDexLive : (b.tx.acct 0).lamports ≠ 0 := by
      change (c.acctOrEmpty b.dexKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld]
      exact hLive b.dexKey hWrtDex old hOld
    have read : TxCommitFrame.SlotReadback b.tx t 0 :=
      (TxCommitFrame.readback_of_header ⟨nd 0, hWrtDex⟩ hDexLive hHdr0).1
    let d' : ChainAcct := (commitTx c ms6 sg t).acctOrEmpty b.dexKey
    have hDexPost : (commitTx c ms6 sg t).accts dex.key = some d' := read.lookup
    have hDexOwn : d'.owner = pid :=
      read.owner_eq.trans ((congrArg ChainAcct.owner (AgaveAuto.acctOrEmpty_eq_of_lookup hOld)).trans hOldOwn)
    have hDexSz : d'.data.size = Dex.size.toNat :=
      read.data_size_eq.trans ((congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hOld)).trans hOldSz)
    have hDexStruct : Dex.readBytes d'.data = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := dec, allowFreeze := frz, nextMarketId := 1,
        quoteMint := mint.key, vaultPda := vault.key } :=
      (read.readStruct (svm_codec Dex) (by
        change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld, hOldSz]
        exact Nat.le_refl _)).trans hDexRead
    let v' := readChainAcctFromSlot t b.vaultPdaKey (b.tx.slotPtr 3) (c.acctOrEmpty b.vaultPdaKey).executable
    have hVCommit := commitTx_writable_at_slot c ms6 sg t hWrtV (by simp [ms6]) rfl
      (b.tx.hNonDup ⟨3, by decide⟩ (nd 3))
    dsimp only at hVCommit
    have hVLamNz : v'.lamports ≠ 0 := by
      intro hz
      have h0 := congrArg UInt64.toNat hz
      rw [readChainAcctFromSlot_lamports] at h0
      change (t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 at h0
      omega
    have hVPost : (commitTx c ms6 sg t).accts vault.key = some v' := by
      change (commitTx c ms6 sg t).accts b.vaultPdaKey = some v'
      rw [hVCommit]
      change (if (v'.lamports == 0) = true then none else some v') = some v'
      simp only [beq_false_of_ne hVLamNz, Bool.false_eq_true, ↓reduceIte]
    have hVInfo := b.tx.slot_info (nd ⟨3, by decide⟩)
    dsimp only at hVInfo
    have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hVD := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
    have hVLenN : (t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 :=
      congrArg UInt64.toNat hVLen
    have hVPostSz : v'.data.size = 165 := (readChainAcctFromSlot_size ..).trans hVLenN
    have hVPostOwn : v'.owner = splTokenProgId := (readChainAcctFromSlot_owner ..).trans hVOwn
    have hVPostLam : 2_039_280 ≤ v'.lamports.toNat := by
      rw [readChainAcctFromSlot_lamports]
      exact hVLam
    have hVPostMint : v'.splMint = mint.key := by
      unfold ChainAcct.splMint
      rw [readChainAcctFromSlot_readPubkey t _ _ _ 0 (by omega) (by omega),
        show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      unfold splMint SPL_TOKEN_MINT_OFF at hVMint
      rw [u64_add_0] at hVMint
      exact hVMint
    have hVPostSplOwn : v'.splOwner = vault.key := by
      unfold ChainAcct.splOwner
      rw [readChainAcctFromSlot_readPubkey t _ _ _ 32 (by omega) (by omega)]
      exact hVSplOwn
    have hVPostSt : v'.splState = 1 := by
      unfold ChainAcct.splState
      rw [readChainAcctFromSlot_byte t _ _ _ 108 (by omega)]
      exact hVSt
    have hVPostDel : v'.splDelegateOpt = 0 := by
      unfold ChainAcct.splDelegateOpt
      rw [readChainAcctFromSlot_readU32 t _ _ _ 72 (by omega) (by omega)]
      exact hVDel
    have hVPostClose : v'.splCloseAuthOpt = 0 := by
      unfold ChainAcct.splCloseAuthOpt
      rw [readChainAcctFromSlot_readU32 t _ _ _ 129 (by omega) (by omega)]
      exact hVClose
    have hVPostAmt : mint.key ≠ nativeMintPubkey → v'.splAmount = 0 := by
      intro hNN
      unfold ChainAcct.splAmount
      rw [readChainAcctFromSlot_readU64 t _ _ _ 64 (by omega) (by omega)]
      exact hBalZero hNN
    have hDirty : MemStackOr b.tx.sPre t (b.tx.inDirtySlots [0, 1, 3]) :=
      hFrame.weaken fun _ hx => by
        rcases hx with (⟨_, h1⟩ | h3) | h0
        · exact ⟨⟨1, by decide⟩, by simp, nd ⟨1, by decide⟩,
            lamports_inSlotFull (i := ⟨1, by decide⟩) (nd ⟨1, by decide⟩) h1⟩
        · exact ⟨⟨3, by decide⟩, by simp, nd ⟨3, by decide⟩,
            owner213_inSlotFull (i := ⟨3, by decide⟩) (nd ⟨3, by decide⟩) h3⟩
        · exact ⟨⟨0, by decide⟩, by simp, nd ⟨0, by decide⟩,
            dataSpan_inSlotFull (i := ⟨0, by decide⟩) (nd ⟨0, by decide⟩) (by
              change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
              rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld, hOldSz]
              exact Nat.le_refl _) h0⟩
    have hUntouched : ∀ k, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key →
        (c.accts k = none → metaIsWritable ms6 k = false) →
        (commitTx c ms6 sg t).accts k = c.accts k := fun k hnd hna hnv hnew =>
      b.tx.commitTx_untouched_of_memStackOr rfl hDirty
        (fun idx _ he hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h0 | h1 | h3
          · exact hnd (he.symm.trans (congrArg b.tx.key (Fin.ext h0 : idx = ⟨0, by decide⟩)))
          · exact hna (he.symm.trans (congrArg b.tx.key (Fin.ext h1 : idx = ⟨1, by decide⟩)))
          · exact hnv (he.symm.trans (congrArg b.tx.key (Fin.ext h3 : idx = ⟨3, by decide⟩))))
        hnew (hLive k)
    rw [hRc]
    refine ⟨dex, admin, mint, vault, tokProg, sysProg, rest, old, d', v',
      rfl, hAdminSig, hWrtDex, hWrtV, hOld, hOldOwn, hOldSz, hOldMag,
      hDexPost, hDexOwn, hDexSz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hTokSpl, hVPost, hVPostOwn, hVPostSz, hVPostLam, hVPostMint, hVPostSplOwn,
      hVPostSt, hVPostDel, hVPostClose, hVPostAmt, hUntouched⟩
    · rw [hDexStruct]
    · rw [hDexStruct]
    · rw [hDexStruct]
    · rw [hDexStruct]
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      unfold dexSolvent
      dsimp only
      decide

theorem initDexRejectsAlreadyInitOrUnsigned_proved : InitDexRejectsAlreadyInitOrUnsigned := by
  intro c pid dex admin mint vault tokProg sysProg rest sg ix
  dsimp only
  intro S hPos hOp hBad
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleInitDex ACC_MEM_LO
      (serializeTx c (dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest) sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  rcases hBad with hMagNz | hNotSg
  · obtain ⟨b, old, hOld, _, _, hMag0, _⟩ := initDex_genesis_effect S.bounds hRun
    have hEq : c.acctOrEmpty dex.key = old := AgaveAuto.acctOrEmpty_eq_of_lookup hOld
    exact hMagNz (hEq ▸ hMag0)
  · obtain ⟨_, hSig, _⟩ := handleInitDex_spec S.bounds hRun
    exact hNotSg hSig

private abbrev initDexAccts : List ChainAcct := [freshDexAcct, initAdminAcct, abiMintAcct]
private abbrev initDexChain : Chain := WitnessAuto.mkChain 1 initDexAccts
private abbrev initDexInitAccts : List ChainAcct := [openDexAcct, initAdminAcct, abiMintAcct]
private abbrev initDexInitChain : Chain := WitnessAuto.mkChain 1 initDexInitAccts
private abbrev initDexMs : List TxAccMeta :=
  initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId

private theorem initDex_setup (sg : List Pubkey) :
    LocalTxSetup initDexChain initDexMs sg validInitDexIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem initDexInit_setup :
    LocalTxSetup initDexInitChain initDexMs [abiWOwnerKey] validInitDexIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem initDex_live : Live initDexChain initDexMs := by
  intro k _ a hA
  unfold initDexChain WitnessAuto.mkChain at hA
  simp only [initDexAccts, List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · split at hA
    · cases hA
      decide
    · split at hA
      · cases hA
        decide
      · cases hA

private theorem dispatch_initDex_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.initDex) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [dispatch_op_eq S hPos, hOp]
  rfl

private theorem initDex_handle_ok :
    Contract.succeeded (handleInitDex ACC_MEM_LO
      (serializeTx initDexChain initDexMs [abiWOwnerKey] validInitDexIx abiVaultPid)) = true := by
  decide +kernel

private theorem initDex_dispatch_ok :
    coreOk initDexChain abiVaultPid initDexMs [abiWOwnerKey] validInitDexIx = true := by
  have hEq := dispatch_initDex_eq (initDex_setup [abiWOwnerKey]) (by decide) (by decide)
  unfold coreOk
  rw [hEq]
  exact initDex_handle_ok

theorem initDexGenesisAndVaultNV_proved : InitDexGenesisAndVaultNV := by
  have hOk := initDex_dispatch_ok
  obtain ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d0, d', v', hMs,
    _, _, _, hd0, _, _, hd0Mag, hd', _, _, hMag, hMint, hVp, hMid, _, _, _, _, _, _, _, hSolv,
    _, hv', hvOwn, _, _, hvMint, hvSplOwn, _, hvDel, _, hvAmt, _⟩ :=
    initDexGenesisAndVault_proved initDexChain abiVaultPid initDexMs [abiWOwnerKey] validInitDexIx
      (initDex_setup [abiWOwnerKey]) initDex_live (by decide) (by decide) hOk
  simp only [initDexMs, initDexMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hNotNative : abiWMintKey ≠ nativeMintPubkey := by decide
  exact ⟨initDexChain, abiVaultPid, abiDexKey, abiWOwnerKey, abiWMintKey, abiVaultKey,
    d0, d', v', validInitDexIx,
    initDex_setup [abiWOwnerKey], initDex_live, by decide, by decide, hNotNative,
    hd0, hd0Mag, hOk, hd', hv', hMag, hMint, hVp, hMid, hSolv,
    hvOwn, hvMint, hvSplOwn, hvAmt hNotNative, hvDel⟩

theorem initDexRejectsAlreadyInitOrUnsignedNV_proved : InitDexRejectsAlreadyInitOrUnsignedNV := by
  have hS := initDex_setup []
  have hSI := initDexInit_setup
  obtain ⟨hFailU, hKeepU⟩ := initDexRejectsAlreadyInitOrUnsigned_proved initDexChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWOwnerKey, true⟩ ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨systemProgId, false⟩ [] [] validInitDexIx
    hS (by decide) (by decide) (Or.inr (by simp))
  obtain ⟨hFailI, hKeepI⟩ := initDexRejectsAlreadyInitOrUnsigned_proved initDexInitChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWOwnerKey, true⟩ ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨systemProgId, false⟩ [] [abiWOwnerKey] validInitDexIx
    hSI (by decide) (by decide) (Or.inl (by decide +kernel))
  exact ⟨initDexChain, initDexInitChain, abiVaultPid, abiDexKey, abiWOwnerKey, abiWMintKey,
    abiVaultKey, freshDexAcct, openDexAcct, validInitDexIx,
    hS, hSI, by decide, by decide, rfl, byteArrayReadU32_replicate_zero Dex.size.toNat 0,
    rfl, by decide +kernel, hFailU, hKeepU, hFailI, hKeepI, initDex_dispatch_ok⟩

/-! ### 2. Op 5 (`IxOp.initPortfolio`) Promises & Non-Vacuity Witnesses -/

theorem initPortfolioFreshAndZeroLegs_proved : InitPortfolioFreshAndZeroLegs := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨⟨b, hSig, ⟨p', hp', hOwn, hSz, hHdr, hSlots⟩, hFrame⟩, hPre⟩ :=
    initPortfolio_effect S.bounds hLive hRun
  obtain ⟨p0, hp0, hp0Sz, hp0Mag, _⟩ := hPre b
  have hLen : 3 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (dex :: pfl :: owner :: rest) sg ix =
        commitTx c (dex :: pfl :: owner :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    have hLeg0 : zeroHeader.legCount = 0 := rfl
    have hCap0 : zeroHeader.capital = 0 := rfl
    have hLock0 : zeroHeader.totalLockedMm = 0 := rfl
    have hMm0 : zeroHeader.totalMm = 0 := rfl
    have hIm0 : zeroHeader.totalIm = 0 := rfl
    have hMat0 : zeroHeader.matcherCtx = Pubkey.zero := rfl
    refine ⟨dex, pfl, owner, rest, p0, p', rfl, hSig, hp0, hp0Sz, hp0Mag,
      hp', hOwn, hSz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFrame⟩
    · rw [hHdr]
    · rw [hHdr]
      rfl
    · rw [hHdr]
      rfl
    · rw [hHdr]
      exact hLeg0
    · rw [hHdr]
      exact hCap0
    · rw [hHdr]
      exact hLock0
    · rw [hHdr]
      exact hMm0
    · rw [hHdr]
      exact hIm0
    · rw [hHdr]
      exact hMat0
    · intro j hj
      have hL : legAt p'.data j = zeroLeg := hSlots j hj
      rw [hL]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem initPortfolioRejectsUnsigned_proved : InitPortfolioRejectsUnsigned := by
  intro c pid dex pfl owner rest sg ix
  dsimp only
  intro S hPos hOp hNotSg
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleInitPortfolio ACC_MEM_LO
      (serializeTx c (dex :: pfl :: owner :: rest) sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  open Percolator.Core.Impl.SimpleOpsDsl in
  unfold handleInitPortfolio runStrict3 runDirect Query.Update.run at hRun
  obtain ⟨⟨a0, a1, a2, ixS, pidP⟩, sP, hParse, hRun⟩ := (bind_ok_iff ..).mp hRun
  let ms := dex :: pfl :: owner :: rest
  let txAll : TxSlotBundle c ms sg ix pid ms.length :=
    { hB := S.bounds, hLen := Nat.le_refl _,
      nonDup := fun i => !((txAccSpecs c ms sg)[i.val]'(by
        rw [txAccSpecs_length]
        exact i.isLt)).isDup,
      hNonDup := fun i h => by simpa only [Bool.not_eq_true'] using h }
  obtain ⟨rfl, h3', rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := txAll.validInput.parseStrict3_ok hParse
  have h3 : 3 ≤ ms.length := by
    rw [← txAccSpecs_length c ms sg]
    exact h3'
  let idx : Slot3 → Fin ms.length := fun
    | .a0 => ⟨0, by omega⟩
    | .a1 => ⟨1, by omega⟩
    | .a2 => ⟨2, by omega⟩
  have full : ∀ i : Slot3, txAll.nonDup (idx i) = true := fun i => by
    cases i
    · simp only [txAll, idx, TxSlotBundle.specs] at nd0 ⊢
      simp only [nd0, Bool.not_false]
    · simp only [txAll, idx, TxSlotBundle.specs] at nd1 ⊢
      simp only [nd1, Bool.not_false]
    · simp only [txAll, idx, TxSlotBundle.specs] at nd2 ⊢
      simp only [nd2, Bool.not_false]
  obtain ⟨hIxReq, hRun⟩ := Verify.bind_require_ok hRun
  have hIx1 : 1 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hIxReq)
    have hSm := S.bounds.2.2
    have hLen : (UInt64.ofNat ix.size).toNat = ix.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    exact hLen ▸ hGe
  have hDec := Query.decodeSlots txAll idx full (MemStackOr.refl _ _) hIx1
  change (initPortfolioHandler.read.run (Query.slotCursor txAll idx) >>= fun a => _) txAll.sPre = .ok () t at hRun
  have hReadValid := initPortfolioHandler.read.valid hDec (initPortfolio_read_bounded _)
  obtain ⟨keys, sR, hReadOk, _⟩ := (bind_ok_iff ..).mp hRun
  rw [hReadValid] at hReadOk
  cases hEv : initPortfolioHandler.read.eval (Query.inputs c ms sg ix pid idx) with
  | error _ =>
    rw [hEv] at hReadOk
    cases hReadOk
  | ok kv =>
    simp only [initPortfolioHandler, requireSpec, Query.query_bind, Query.exists_unit,
      VerifiedHandler.AccountSpec.check_eval_ok_iff, Query.size, Query.check,
      Core.Impl.readKey, Query.succeeds_test, Except.ok.injEq, exists_eq_left',
      and_true, Pure.pure, Query.pure] at hEv
    obtain ⟨_, _, hSigSat, _⟩ := hEv
    exact hNotSg (by simpa [Query.inputs, idx, ms] using hSigSat.signer rfl)

private theorem runStrict3_ok {α β : Type}
    (h : LeanSVM.Verify.VerifiedHandler.VerifiedHandler Core.Impl.SimpleOpsDsl.Slot3 1 α β)
    (a0 a1 a2 : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
    (r : α) (b : β) (s0 : SvmState)
    (hParse : Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts s0 = .ok (a0, a1, a2, ix, pid) s0)
    (hIxGe : decide (ix.len ≥ 1) = true)
    (hRd : h.read.run ⟨fun | .a0 => a0 | .a1 => a1 | .a2 => a2, ix, pid⟩ s0 = .ok r s0)
    (hComp : (h.compute r 0).run s0 = .ok b s0)
    (hEmit : ∃ t, (h.fields r 0 b).emit
      ((match h.target with | .a0 => a0 | .a1 => a1 | .a2 => a2).dataPtr)
      (h.event r 0 b).emit s0 = .ok () t) :
    ∃ t, Core.Impl.SimpleOpsDsl.runStrict3 h (Pure.pure 0) PErr.aliasedAccounts ACC_MEM_LO s0 = .ok () t := by
  open Percolator.Core.Impl.SimpleOpsDsl in
  unfold runStrict3 runDirect Query.Update.run
  dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, Pure.pure, SolanaM.pure]
  rw [hParse]
  dsimp only
  rw [ite_eq_left hIxGe]
  dsimp only [SolanaM.pure]
  have hRdAt (f : Slot3 → AccountView) (h0 : f .a0 = a0) (h1 : f .a1 = a1) (h2 : f .a2 = a2) :
      h.read.run ⟨f, ix, pid⟩ s0 = .ok r s0 := by
    have hEq : f = fun | .a0 => a0 | .a1 => a1 | .a2 => a2 :=
      funext fun | .a0 => h0 | .a1 => h1 | .a2 => h2
    rw [hEq]
    exact hRd
  rw [hRdAt _ rfl rfl rfl]
  dsimp only [Pure.pure, SolanaM.pure]
  rw [hComp]
  exact hEmit

private theorem op5_fields_emit_ok (base : Ptr) (dK oK : Pubkey) (s0 z : SvmState)
    (hZ : CPI.zeroWords base 0 (PflOff.size >>> 3) s0 = .ok () z) :
    ∃ t, (Core.Impl.SimpleOpsDsl.initPortfolioHandler.fields (dK, oK) 0 ()).emit base
      (Core.Impl.SimpleOpsDsl.initPortfolioHandler.event (dK, oK) 0 ()).emit s0 = .ok () t := by
  dsimp only [Core.Impl.SimpleOpsDsl.initPortfolioHandler, Core.Impl.SimpleOpsDsl.writesZeroWords,
    Core.Impl.SimpleOpsDsl.writesPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil,
    Query.Event.emit, Bind.bind, SolanaM.bind]
  rw [hZ]
  dsimp only [storeU64, rawStoreU64, log64, sysLog64]
  exact ⟨_, rfl⟩

private theorem op5_initPortfolio_fwd {c : Chain} {dex pfl owner pid : Pubkey} {ix : ByteArray}
    {d p : ChainAcct}
    (S : LocalTxSetup c (initPortfolioMetas dex pfl owner) [owner] ix pid)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initPortfolio)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX)
    (hp : c.accts pfl = some p) (hpo : p.owner = pid) (hps : p.data.size = PflOff.size.toNat)
    (hpm : byteArrayReadU32 p.data 0 = 0) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (initPortfolioMetas dex pfl owner) [owner] ix pid) = .ok () t := by
  open Percolator.Core.Impl.SimpleOpsDsl in
  have f₁ := S.facts 1 (by simp [initPortfolioMetas])
  have a₁ : S.slots.acct ⟨1, by simp [initPortfolioMetas]⟩ = p := acct_of_lookup hp
  have sz₁ : (S.slots.acct ⟨1, by simp [initPortfolioMetas]⟩).data.size = PflOff.size.toNat := a₁ ▸ hps
  have hUnp := TxForward.fwd_unpack3 S.slots PErr.aliasedAccounts (Nat.le_refl 3) (fun _ _ => rfl)
  obtain ⟨⟨⟩, z, cert, -⟩ := fwd_zeroWords (AccountView.dataPtr (S.slots.slotPtr 1)) 0
    (PflOff.size >>> 3) S.slots.sPre (f₁.spanValid (w := PflOff.size) (Nat.le_of_eq sz₁.symm)).2
  let ms := initPortfolioMetas dex pfl owner
  let idx : Slot3 → Fin ms.length := fun
    | .a0 => ⟨0, by simp [ms, initPortfolioMetas]⟩
    | .a1 => ⟨1, by simp [ms, initPortfolioMetas]⟩
    | .a2 => ⟨2, by simp [ms, initPortfolioMetas]⟩
  have full : ∀ i : Slot3, S.slots.nonDup (idx i) = true := fun i => by
    cases i
    all_goals exact S.nonDup _
  have hDec := Query.decodeSlots S.slots idx full (MemStackOr.refl _ _) hTag.1
  have hReadValid := initPortfolioHandler.read.valid hDec (initPortfolio_read_bounded _)
  have hDexSat : VerifiedHandler.AccountSpec.Sat (Query.inputs c ms [owner] ix pid idx) .a0 dexReadSpec := by
    refine {
      writable := fun h => nomatch h
      signer := fun h => nomatch h
      owner := ?_
      minSize := ?_
      magic := fun _ _ h => nomatch h
      tag := fun o tag h => ?_ }
    · simp only [Query.inputs, idx, ms, initPortfolioMetas, dexReadSpec, Chain.acctOrEmpty,
        List.getElem_cons_zero, hd]
      exact hdo
    · intro _
      simp only [Query.inputs, idx, ms, initPortfolioMetas, dexReadSpec, Chain.acctOrEmpty,
        List.getElem_cons_zero, hd, hds, UInt64.ofNat_toNat]
      exact UInt64.le_refl _
    · simp only [dexReadSpec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Query.inputs, idx, ms, initPortfolioMetas, Chain.acctOrEmpty,
        List.getElem_cons_zero, hd]
      exact hdm
  have hPflSat : VerifiedHandler.AccountSpec.Sat (Query.inputs c ms [owner] ix pid idx) .a1
      (freshSpec PflOff.size) := by
    refine {
      writable := fun _ => S.metaWritable ⟨1, by simp [initPortfolioMetas]⟩ rfl
      signer := fun h => nomatch h
      owner := ?_
      minSize := ?_
      magic := fun _ _ h => nomatch h
      tag := fun o tag h => ?_ }
    · simp only [Query.inputs, idx, ms, initPortfolioMetas, freshSpec, Chain.acctOrEmpty,
        List.getElem_cons_succ, List.getElem_cons_zero, hp]
      exact hpo
    · intro _
      simp only [Query.inputs, idx, ms, initPortfolioMetas, freshSpec, Chain.acctOrEmpty,
        List.getElem_cons_succ, List.getElem_cons_zero, hp, hps, UInt64.ofNat_toNat]
      exact UInt64.le_refl _
    · simp only [freshSpec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Query.inputs, idx, ms, initPortfolioMetas, Chain.acctOrEmpty,
        List.getElem_cons_succ, List.getElem_cons_zero, hp]
      exact hpm
  have hSigSat : VerifiedHandler.AccountSpec.Sat (Query.inputs c ms [owner] ix pid idx) .a2 sigSpec := by
    refine {
      writable := fun h => nomatch h
      signer := fun _ => ?_
      owner := trivial
      minSize := fun h => nomatch h
      magic := fun _ _ h => nomatch h
      tag := fun _ _ h => nomatch h }
    simp only [Query.inputs, idx, ms, initPortfolioMetas, List.getElem_cons_succ,
      List.getElem_cons_zero, List.mem_singleton]
    rfl
  have hEval : initPortfolioHandler.read.eval (Query.inputs c ms [owner] ix pid idx) = .ok (dex, owner) := by
    simp only [initPortfolioHandler, requireSpec, Query.query_bind, Query.exists_unit,
      VerifiedHandler.AccountSpec.check_eval_ok_iff, Query.size, Query.check,
      Core.Impl.readKey, Query.succeeds_test, Except.ok.injEq, exists_eq_left',
      and_true, Pure.pure, Query.pure]
    refine ⟨hDexSat, hPflSat, hSigSat, ?_, ?_, ?_⟩
    · simp only [Query.inputs, idx, ms, initPortfolioMetas, Chain.acctOrEmpty,
        List.getElem_cons_zero, hd, hds]
      exact beq_iff_eq.mpr UInt64.ofNat_toNat
    · simp only [Query.inputs, idx, ms, initPortfolioMetas, Chain.acctOrEmpty,
        List.getElem_cons_succ, List.getElem_cons_zero, hp, hps]
      exact beq_iff_eq.mpr UInt64.ofNat_toNat
    · simp only [Query.inputs, idx, ms, initPortfolioMetas,
        List.getElem_cons_succ, List.getElem_cons_zero]
  have hIxGe : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    have hSm := S.bounds.2.2
    dsimp only [TxBuilderAuto.ixSlice]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hTag.1
  have hpStrict : Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre := by
    have h := hUnp.run
    unfold LeanSVM.Verify.unpack3 at h
    exact h
  have hRd : initPortfolioHandler.read.run
      ⟨fun | .a0 => S.slots.slotPtr 0 | .a1 => S.slots.slotPtr 1 | .a2 => S.slots.slotPtr 2,
       TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ S.slots.sPre =
      .ok (dex, owner) S.slots.sPre := by
    have hCur : (⟨fun | .a0 => S.slots.slotPtr 0 | .a1 => S.slots.slotPtr 1 | .a2 => S.slots.slotPtr 2,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor Slot3) =
        Query.slotCursor S.slots idx :=
      congrArg (fun g => Query.Cursor.mk g (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr)
        (funext fun | .a0 => rfl | .a1 => rfl | .a2 => rfl)
    rw [hCur, hReadValid, hEval]
    rfl
  have hExec : ∃ t, handleInitPortfolio ACC_MEM_LO S.slots.sPre = .ok () t :=
    runStrict3_ok initPortfolioHandler _ _ _ _ _ (dex, owner) () S.slots.sPre
      hpStrict hIxGe hRd rfl (op5_fields_emit_ok _ dex owner S.slots.sPre z cert.run)
  obtain ⟨t, hT⟩ := hExec
  refine ⟨t, ?_⟩
  rw [dispatch_op_eq S hTag.1, hTag.2]
  exact hT

private abbrev initPflAccts : List ChainAcct := [openDexAcct, freshPflAcct]
private abbrev initPflChain : Chain := WitnessAuto.mkChain 1 initPflAccts
private abbrev initPflMs : List TxAccMeta := initPortfolioMetas abiDexKey abiWPflKey abiWOwnerKey

private theorem initPfl_setup (sg : List Pubkey) :
    LocalTxSetup initPflChain initPflMs sg initPortfolioIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem initPfl_live : Live initPflChain initPflMs := by
  intro k _ a hA
  have hL : a = openDexAcct ∨ a = freshPflAcct := by
    unfold initPflChain WitnessAuto.mkChain at hA
    simp only [initPflAccts, List.find?_cons] at hA
    split at hA
    · cases hA
      exact Or.inl rfl
    · split at hA
      · cases hA
        exact Or.inr rfl
      · cases hA
  rcases hL with rfl | rfl
  · decide
  · decide

private theorem freshPfl_size : freshPflAcct.data.size = PflOff.size.toNat := by
  simp [freshPflAcct, ByteArray.size, Array.size_replicate]

private theorem freshPfl_magic0 : byteArrayReadU32 freshPflAcct.data 0 = 0 :=
  byteArrayReadU32_replicate_zero PflOff.size.toNat 0

private theorem initPfl_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx initPflChain initPflMs [abiWOwnerKey] initPortfolioIx abiVaultPid) = .ok () t :=
  op5_initPortfolio_fwd (initPfl_setup [abiWOwnerKey]) ⟨by decide, by decide⟩
    rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl freshPfl_size freshPfl_magic0

theorem initPortfolioFreshAndZeroLegsNV_proved : InitPortfolioFreshAndZeroLegsNV := by
  obtain ⟨t, hDisp⟩ := initPfl_dispatch_ok
  have hOk : coreOk initPflChain abiVaultPid initPflMs [abiWOwnerKey] initPortfolioIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  obtain ⟨dex, pfl, owner, rest, p0, p', hMs, _, hp0, _, hp0Mag, hp', _, _,
    hMag, hDex, hOwn, _, hCap, _⟩ :=
    initPortfolioFreshAndZeroLegs_proved initPflChain abiVaultPid initPflMs [abiWOwnerKey]
      initPortfolioIx (initPfl_setup [abiWOwnerKey]) initPfl_live (by decide) (by decide) hOk
  simp only [initPflMs, initPortfolioMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs
  exact ⟨initPflChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, p0, p',
    initPfl_setup [abiWOwnerKey], initPfl_live, by decide, by decide,
    hp0, hp0Mag, hOk, hp', hMag, hDex, hOwn, hCap⟩

theorem initPortfolioRejectsUnsignedNV_proved : InitPortfolioRejectsUnsignedNV := by
  have hS := initPfl_setup []
  obtain ⟨hFail, hKeep⟩ := initPortfolioRejectsUnsigned_proved initPflChain abiVaultPid
    ⟨abiDexKey, false⟩ ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ [] [] initPortfolioIx
    hS (by decide) (by decide) (by simp)
  obtain ⟨t, hDisp⟩ := initPfl_dispatch_ok
  have hOk : coreOk initPflChain abiVaultPid initPflMs [abiWOwnerKey] initPortfolioIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨initPflChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, freshPflAcct,
    hS, by decide, by decide, rfl, freshPfl_magic0, hFail, hKeep, hOk⟩

/-! ### 3. Op 4 (`IxOp.updateOracle`) Promises & Non-Vacuity Witnesses -/

private theorem oracle_tail_readback {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p)
    {old : ChainAcct} (hOld : c.accts b.mktKey = some old) :
    (Market.read t b.mktData).markPrice = byteArrayReadU64 ix 1 ∧
    (Market.read t b.mktData).lastOracleSlot = c.slot ∧
    (((Market.readBytes old.data).oiLong = 0 ∧ (Market.readBytes old.data).oiShort = 0 ∧
      (Market.readBytes old.data).rawBasisLong = 0 ∧ (Market.readBytes old.data).rawBasisShort = 0) →
      (Market.read t b.mktData).premiumEwma = PREM_ZERO) ∧
    (((Market.readBytes old.data).oiLong = 0 ∧ (Market.readBytes old.data).oiShort = 0 ∧
      (Market.readBytes old.data).rawBasisLong = 0 ∧ (Market.readBytes old.data).rawBasisShort = 0) →
      byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0) ∧
    ((Market.readBytes old.data).fundingCfg = 0 →
      byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0) := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, b', rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.UpdateOracleAccs.unpack_sound bounds)
  have hKeyEq : b'.mktKey = b.mktKey := rfl
  have hDataEq : b'.mktData = b.mktData := rfl
  rw [← hDataEq]
  rw [← hKeyEq] at hOld
  obtain ⟨len, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, run⟩ := bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (b'.tx.lift_checkWritable (b'.allNonDup 0))
  obtain ⟨⟨⟩, _, ⟨rfl, old', hOld', _, size, _, hv⟩, run⟩ :=
    via run (b'.tx.lift_checkOwnedMagic (b'.allNonDup 0) (by decide))
  cases Option.some.inj (hOld.symm.trans hOld')
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  have pre : Market.readBytes old.data = Market.read b'.tx.sPre (b'.tx.dataPtr 0) :=
    accountEq b'.tx hOld ▸ Market.readBytes_eq_read_pre b'.tx (b'.allNonDup 0) (acctFit b'.tx hOld size)
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp
  obtain ⟨_, s, ⟨rfl, fr, hSpClk⟩, run⟩ :=
    via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  have hSpS : s.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hSpClk
  have same : Market.read s (b'.tx.dataPtr 0) = Market.read b'.tx.sPre (b'.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  have fit : 18 ≤ ix.size := by
    have hl : 18 ≤ UInt64.ofNat ix.size := of_decide_eq_true len
    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hl) (Nat.mod_le ..)
  have agree := fr.accMemUnchanged b'.tx.ixSpanValid (fun _ _ h => h)
  have hPrice : s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) = byteArrayReadU64 ix 1 :=
    serializeTx_ix_readU64 bounds agree (off := 1) (by omega)
  have hSign : s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) = byteArrayRead ix 9 :=
    serializeTx_ix_readU8 bounds agree (off := 9) (by omega)
  have hFund : s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) = byteArrayReadU64 ix 10 :=
    serializeTx_ix_readU64 bounds agree (off := 10) fit
  svm_peel_all run
  have hAfterBranch : (∃ sA, (do
      let maxOiCur : UInt64 :=
        if s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) >
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff)
        then s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff)
        else s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff)
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur
          (s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1)) POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let diff :=
        if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) ≥
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff)
        then s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) -
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff)
        else s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff) -
          s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1)
      let (netLong, netDelta) : Bool × UInt64 :=
        if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) >
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff) then
          if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) == 0 then (true, diff)
          else if s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) != 0 then
            (true, diff + s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else if diff >= s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) then
            (true, diff - s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else (false, s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) - diff)
        else if s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff) >
          s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) then
          if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) == 0 then (false, diff)
          else if s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) == 0 then
            (false, diff + s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else if diff >= s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) then
            (false, diff - s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else (true, s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) - diff)
        else
          (s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) != 0,
            s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
      if netDelta > 0 then
        applySidePay (AccountView.dataPtr (b'.tx.slotPtr 0)) netLong netDelta
      let cfg ← Market.get_fundingCfg (AccountView.dataPtr (b'.tx.slotPtr 0))
      let premium ← Market.get_premiumEwma (AccountView.dataPtr (b'.tx.slotPtr 0))
      Market.set_premiumEwma (AccountView.dataPtr (b'.tx.slotPtr 0))
        (oraclePremium
          (s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisLongOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisShortOff) == 0)
          cfg (b'.tx.sPre.slot - s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.lastOracleSlotOff))
          premium)
      Market.set_markPrice (AccountView.dataPtr (b'.tx.slotPtr 0))
        (s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1))
      Market.set_lastOracleSlot (AccountView.dataPtr (b'.tx.slotPtr 0)) b'.tx.sPre.slot) sA = .ok () t) ∧
      (((Market.readBytes old.data).oiLong = 0 ∧ (Market.readBytes old.data).oiShort = 0 ∧
        (Market.readBytes old.data).rawBasisLong = 0 ∧ (Market.readBytes old.data).rawBasisShort = 0) →
        byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0) ∧
      ((Market.readBytes old.data).fundingCfg = 0 →
        byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0) := by
    rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨hNotEmp, run⟩
    · svm_peel_step run
      have hZero : byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0 := by
        rw [← hSign, ← hFund]
        exact hg
      exact ⟨⟨s, run⟩, fun _ => hZero, fun _ => hZero⟩
    · have hNoEmp : ¬ ((Market.readBytes old.data).oiLong = 0 ∧ (Market.readBytes old.data).oiShort = 0 ∧
          (Market.readBytes old.data).rawBasisLong = 0 ∧ (Market.readBytes old.data).rawBasisShort = 0) := by
        intro hE
        have h1 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) = 0 :=
          (congrArg Market.oiLong same).trans ((congrArg Market.oiLong pre.symm).trans hE.1)
        have h2 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff) = 0 :=
          (congrArg Market.oiShort same).trans ((congrArg Market.oiShort pre.symm).trans hE.2.1)
        have h3 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisLongOff) = 0 :=
          (congrArg Market.rawBasisLong same).trans ((congrArg Market.rawBasisLong pre.symm).trans hE.2.2.1)
        have h4 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisShortOff) = 0 :=
          (congrArg Market.rawBasisShort same).trans ((congrArg Market.rawBasisShort pre.symm).trans hE.2.2.2)
        rw [h1, h2, h3, h4] at hNotEmp
        exact absurd rfl hNotEmp
      svm_peel_all run
      obtain ⟨_, u, hq, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, _, _, _, _, hMemU, -⟩ := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _
        (by rw [MathSpecs.StackRoom, hSpS]
            decide) hq
      have hSameU : Market.read u (b'.tx.dataPtr 0) = Market.read s (b'.tx.dataPtr 0) :=
        Market.read_eq_of_memStackOr hv
          (fun x (hx : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ False)) => hMemU x (fun h => hx (Or.inl h)))
          (fun _ _ h => False.elim h)
      svm_peel_all run
      rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨hCfgNz, run⟩
      · svm_peel_step run
        have hZero : byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0 := by
          rw [← hSign, ← hFund]
          exact hg
        exact ⟨⟨u, run⟩, fun hE => absurd hE hNoEmp, fun _ => hZero⟩
      · have hNoCfg0 : (Market.readBytes old.data).fundingCfg ≠ 0 := by
          intro hC0
          have hCU : u.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.fundingCfgOff) = 0 :=
            (congrArg Market.fundingCfg hSameU).trans
              ((congrArg Market.fundingCfg same).trans ((congrArg Market.fundingCfg pre.symm).trans hC0))
          rw [hCU] at hCfgNz
          exact absurd rfl hCfgNz
        rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
        · dsimp only at run
          svm_peel_step run
          exact ⟨⟨u, run⟩, fun hE => absurd hE hNoEmp, fun hC => absurd hC hNoCfg0⟩
        · obtain ⟨_, v, _, run⟩ := (bind_ok_iff ..).mp run
          dsimp only at run
          svm_peel_step run
          exact ⟨⟨v, run⟩, fun hE => absurd hE hNoEmp, fun hC => absurd hC hNoCfg0⟩
  obtain ⟨⟨sA, run⟩, hZeroEmp, hZeroCfg⟩ := hAfterBranch
  have hAfterOi : ∃ sB, (do
      let diff :=
        if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) ≥
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff)
        then s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) -
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff)
        else s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff) -
          s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1)
      let (netLong, netDelta) : Bool × UInt64 :=
        if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) >
          s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff) then
          if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) == 0 then (true, diff)
          else if s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) != 0 then
            (true, diff + s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else if diff >= s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) then
            (true, diff - s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else (false, s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) - diff)
        else if s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.markPriceOff) >
          s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) then
          if s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) == 0 then (false, diff)
          else if s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) == 0 then
            (false, diff + s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else if diff >= s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) then
            (false, diff - s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
          else (true, s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10) - diff)
        else
          (s.readU8 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 9) != 0,
            s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 10))
      if netDelta > 0 then
        applySidePay (AccountView.dataPtr (b'.tx.slotPtr 0)) netLong netDelta
      let cfg ← Market.get_fundingCfg (AccountView.dataPtr (b'.tx.slotPtr 0))
      let premium ← Market.get_premiumEwma (AccountView.dataPtr (b'.tx.slotPtr 0))
      Market.set_premiumEwma (AccountView.dataPtr (b'.tx.slotPtr 0))
        (oraclePremium
          (s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisLongOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisShortOff) == 0)
          cfg (b'.tx.sPre.slot - s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.lastOracleSlotOff))
          premium)
      Market.set_markPrice (AccountView.dataPtr (b'.tx.slotPtr 0))
        (s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1))
      Market.set_lastOracleSlot (AccountView.dataPtr (b'.tx.slotPtr 0)) b'.tx.sPre.slot) sB = .ok () t := by
    dsimp only at run
    rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, run⟩ := Verify.bind_require_ok run
      exact ⟨u, run⟩
    · exact ⟨sA, run⟩
  obtain ⟨sB, run⟩ := hAfterOi
  dsimp only at run
  obtain ⟨u3, _, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨cfg, uCfg, hCfg, run⟩ := (bind_ok_iff ..).mp run
  have hCfgS : uCfg = u3 := by
    unfold Market.get_fundingCfg loadU64 rawLoadU64 at hCfg
    cases hCfg
    rfl
  rw [hCfgS] at run
  obtain ⟨prem, uPrem, hPrem0, run⟩ := (bind_ok_iff ..).mp run
  have hPremS : uPrem = u3 := by
    unfold Market.get_premiumEwma loadU64 rawLoadU64 at hPrem0
    cases hPrem0
    rfl
  rw [hPremS] at run
  obtain ⟨⟨⟩, u4, ⟨rPrem, _⟩, run⟩ := via run (Market.read_after_set_premiumEwma _ _ _ _ hv)
  obtain ⟨⟨⟩, u5, ⟨rPrice, _⟩, run⟩ := via run (Market.read_after_set_markPrice _ _ _ _ hv)
  obtain ⟨rSlot, _⟩ := Market.read_after_set_lastOracleSlot _ _ _ _ hv run
  have hSlot : b'.tx.sPre.slot = c.slot := rfl
  have hMktPtr : b'.mktData = b'.tx.dataPtr ((0 : Fin 2).val) := rfl
  have rPrice' : Market.read u5 (b'.tx.dataPtr ((0 : Fin 2).val)) =
      { Market.read u4 (b'.tx.dataPtr ((0 : Fin 2).val)) with
        markPrice := s.readU64 (afterAccsPtr ACC_MEM_LO b'.tx.specs + 8 + 1) } := rPrice
  have rPrem' : Market.read u4 (b'.tx.dataPtr ((0 : Fin 2).val)) =
      { Market.read u3 (b'.tx.dataPtr ((0 : Fin 2).val)) with
        premiumEwma := oraclePremium
          (s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisLongOff) == 0 &&
            s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisShortOff) == 0)
          cfg
          (b'.tx.sPre.slot - s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.lastOracleSlotOff))
          prem } := rPrem
  rw [hMktPtr]
  refine ⟨?_, ?_, ?_, hZeroEmp, hZeroCfg⟩
  · rw [rSlot, rPrice']
    exact hPrice
  · rw [rSlot]
    exact hSlot
  · intro hEmp
    rw [rSlot, rPrice', rPrem']
    have hE : (s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) == 0 &&
        s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff) == 0 &&
        s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisLongOff) == 0 &&
        s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisShortOff) == 0) = true := by
      have h1 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiLongOff) = 0 :=
        (congrArg Market.oiLong same).trans ((congrArg Market.oiLong pre.symm).trans hEmp.1)
      have h2 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.oiShortOff) = 0 :=
        (congrArg Market.oiShort same).trans ((congrArg Market.oiShort pre.symm).trans hEmp.2.1)
      have h3 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisLongOff) = 0 :=
        (congrArg Market.rawBasisLong same).trans ((congrArg Market.rawBasisLong pre.symm).trans hEmp.2.2.1)
      have h4 : s.readU64 (AccountView.dataPtr (b'.tx.slotPtr 0) + Market.rawBasisShortOff) = 0 :=
        (congrArg Market.rawBasisShort same).trans ((congrArg Market.rawBasisShort pre.symm).trans hEmp.2.2.2)
      rw [h1, h2, h3, h4]
      rfl
    simp [oraclePremium, hE]

theorem updateOracleAuthAndBudget_proved : UpdateOracleAuthAndBudget := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨⟨b, m0, hm0, hAuth, hSig, hAct, hSlotLt, clkS, _, hPPos, hPMax, hPEq, hBudget⟩, hExtra⟩ :=
    oracle_effect S.bounds hRun
  obtain ⟨hOwn, hSz, hMag, hWrt, hv, hWrites⟩ := hExtra b m0 hm0
  obtain ⟨hMark, hSlot, hPrem, hZeroEmp, hZeroCfg⟩ := oracle_tail_readback S.bounds hRun b hm0
  have hExactBudget : oracleUpdateBudget (Market.readBytes m0.data) c.slot ix := by
    unfold oracleUpdateBudget
    dsimp only
    by_cases hEmp :
        (Market.readBytes m0.data).oiLong = 0 ∧ (Market.readBytes m0.data).oiShort = 0 ∧
        (Market.readBytes m0.data).rawBasisLong = 0 ∧ (Market.readBytes m0.data).rawBasisShort = 0
    · exact Or.inl ⟨hEmp, hZeroEmp hEmp⟩
    · rcases hBudget with ⟨hE, _⟩ | ⟨hSignLe, hDistFund, hFundCap⟩
      · exact absurd hE hEmp
      · by_cases hCfg : (Market.readBytes m0.data).fundingCfg = 0
        · exact Or.inr ⟨hEmp, hDistFund, Or.inl ⟨hCfg, hZeroCfg hCfg⟩⟩
        · exact Or.inr ⟨hEmp, hDistFund, Or.inr ⟨hCfg, hSignLe, hFundCap⟩⟩
  have hFit : Market.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := acctFit b.tx hm0 hSz
  have hFrSpan : MemStackOr b.tx.sPre t (inSpan (b.tx.dataPtr 0) Market.size) :=
    hWrites.to_memStackOr.weaken fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv (by decide)
  obtain ⟨hFrame, hUntouched⟩ := frameCommit1_local hLive b.tx ⟨0, by decide⟩ (b.allNonDup 0) hFit hFrSpan
  obtain ⟨m', hm', _, _, _, hRead⟩ := Market.readBytes_commitTx b.tx rfl hFrame (b.allNonDup 0) hm0
    (Nat.le_of_eq hSz.symm) hWrt (hLive _ hWrt _ hm0)
  have hPre : Market.read b.tx.sPre b.mktData = Market.readBytes m0.data :=
    (accountEq b.tx hm0 ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) hFit).symm
  have fitSp : ∀ g ∈ oracleSpans, g.off.toNat + g.size.toNat ≤ Market.size.toNat := by decide
  have r8 := fun off h d => StructMemWrites.readU8_of_disj (off := off) hWrites hv h fitSp d
  have r32 := fun off h d => StructMemWrites.readU32_of_disj (off := off) hWrites hv h fitSp d
  have r64 := fun off h d => StructMemWrites.readU64_of_disj (off := off) hWrites hv h fitSp d
  have rPk := fun off h d => StructMemWrites.readPubkey_of_disj (off := off) hWrites hv h fitSp d
  have hLen : 2 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨mkt, _ | ⟨oracleAuth, rest⟩⟩
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (mkt :: oracleAuth :: rest) sg ix =
        commitTx c (mkt :: oracleAuth :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    have hKeep :
        (Market.read t b.mktData).magic = (Market.read b.tx.sPre b.mktData).magic ∧
        (Market.read t b.mktData).status = (Market.read b.tx.sPre b.mktData).status ∧
        (Market.read t b.mktData).dex = (Market.read b.tx.sPre b.mktData).dex ∧
        (Market.read t b.mktData).oracleAuth = (Market.read b.tx.sPre b.mktData).oracleAuth ∧
        (Market.read t b.mktData).maxStaleness = (Market.read b.tx.sPre b.mktData).maxStaleness ∧
        (Market.read t b.mktData).imBps = (Market.read b.tx.sPre b.mktData).imBps ∧
        (Market.read t b.mktData).mmBps = (Market.read b.tx.sPre b.mktData).mmBps ∧
        (Market.read t b.mktData).liqFeeBps = (Market.read b.tx.sPre b.mktData).liqFeeBps ∧
        (Market.read t b.mktData).tradeFeeBps = (Market.read b.tx.sPre b.mktData).tradeFeeBps ∧
        (Market.read t b.mktData).maxMoveBps = (Market.read b.tx.sPre b.mktData).maxMoveBps ∧
        (Market.read t b.mktData).maxOi = (Market.read b.tx.sPre b.mktData).maxOi ∧
        (Market.read t b.mktData).oiLong = (Market.read b.tx.sPre b.mktData).oiLong ∧
        (Market.read t b.mktData).oiShort = (Market.read b.tx.sPre b.mktData).oiShort ∧
        (Market.read t b.mktData).rawBasisLong = (Market.read b.tx.sPre b.mktData).rawBasisLong ∧
        (Market.read t b.mktData).rawBasisShort = (Market.read b.tx.sPre b.mktData).rawBasisShort ∧
        (Market.read t b.mktData).insurance = (Market.read b.tx.sPre b.mktData).insurance ∧
        (Market.read t b.mktData).buffer = (Market.read b.tx.sPre b.mktData).buffer ∧
        (Market.read t b.mktData).realizedPool = (Market.read b.tx.sPre b.mktData).realizedPool ∧
        (Market.read t b.mktData).activeLegs = (Market.read b.tx.sPre b.mktData).activeLegs ∧
        (Market.read t b.mktData).fundingCfg = (Market.read b.tx.sPre b.mktData).fundingCfg := by
      simp (discharger := decide) only [Market.read, r8, r32, r64, rPk, and_self]
    rw [hPre] at hKeep
    refine ⟨mkt, oracleAuth, rest, m0, m', rfl, hm0, hAuth, hSig, hAct, hSlotLt,
      hPEq ▸ hPPos, hPEq ▸ hPMax, hExactBudget, hm', hRead.symm ▸ hMark, hRead.symm ▸ hSlot,
      fun hE => hRead.symm ▸ hPrem hE,
      hRead.symm ▸ hKeep.1, hRead.symm ▸ hKeep.2.1, hRead.symm ▸ hKeep.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hUntouched⟩

theorem updateOracleRejectsUnauthorizedOrSameSlot_proved : UpdateOracleRejectsUnauthorizedOrSameSlot := by
  intro c pid mkt oracleAuth rest sg ix
  dsimp only
  intro S hPos hOp hBad
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleUpdateOracle ACC_MEM_LO
      (serializeTx c (mkt :: oracleAuth :: rest) sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨⟨b, m0, hm0, hAuth, hSig, hAct, hSlotLt, _⟩, _⟩ := oracle_effect S.bounds hRun
  have hAcc : c.acctOrEmpty mkt.key = m0 := AgaveAuto.acctOrEmpty_eq_of_lookup hm0
  rw [hAcc] at hBad
  rcases hBad with hNoSg | hBadAuth | hBadSlot | hBadSt
  · exact hNoSg hSig
  · exact hBadAuth hAuth
  · exact Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hBadSlot) (UInt64.lt_iff_toNat_lt.mp hSlotLt)
  · exact hBadSt hAct

private theorem oracle_applySidePay_ok (mData : Ptr) (s1 : SvmState)
    (hOiL1 : s1.readU64 (mData + Market.oiLongOff) = 0)
    (hOiS1 : s1.readU64 (mData + Market.oiShortOff) = 0)
    (hRL1 : s1.readU64 (mData + Market.rawBasisLongOff) = 0)
    (hRS1 : s1.readU64 (mData + Market.rawBasisShortOff) = 0)
    (hKL1 : s1.readU64 (mData + Market.kLongOff) = K_ZERO)
    (hKS_after : (s1.writeU64 (mData + Market.kLongOff)
      (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)).readU64 (mData + Market.kShortOff) = K_ZERO) :
    ∃ s2, applySidePay mData true (5_000_000 - 1_000_000) s1 = .ok () s2 := by
  unfold applySidePay winnerGainK
  have hDivOk : ((5_000_000 - 1_000_000 : UInt64) * K_SCALE / (5_000_000 - 1_000_000) == K_SCALE) = true := by
    rw [beq_iff_eq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, UInt64.toNat_mul]
    have h1 : (5_000_000 - 1_000_000 : UInt64).toNat = 4_000_000 := rfl
    have h2 : K_SCALE.toNat = 10_000 := rfl
    rw [h1, h2]
  have hMul : checkedMul64 (5_000_000 - 1_000_000) K_SCALE s1 =
      .ok ((5_000_000 - 1_000_000) * K_SCALE) s1 := by
    unfold checkedMul64
    rw [ite_eq_right (by decide), bind_ok (req_ok hDivOk)]
    rfl
  have hDeltaNat : ((5_000_000 - 1_000_000 : UInt64) * K_SCALE).toNat = 40_000_000_000 := by
    rw [UInt64.toNat_mul]
    have h1 : (5_000_000 - 1_000_000 : UInt64).toNat = 4_000_000 := rfl
    have h2 : K_SCALE.toNat = 10_000 := rfl
    rw [h1, h2]
  have hKZeroNat : K_ZERO.toNat = 4611686018427387904 := rfl
  have hAdd : (Market.add_kLong mData ((5_000_000 - 1_000_000) * K_SCALE)) s1 =
      .ok (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)
        (s1.writeU64 (mData + Market.kLongOff) (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)) := by
    unfold Market.add_kLong
    rw [addU64AtErr_ok_iff]
    refine ⟨?_, by rw [hKL1], ?_, rfl⟩
    · rw [hKL1, hKZeroNat, hDeltaNat]
      omega
    · rw [UInt64.toNat_add, hKL1, hKZeroNat, hDeltaNat]
  have hSubGe : decide (K_ZERO ≥ (5_000_000 - 1_000_000) * K_SCALE) = true := by
    rw [decide_eq_true_eq]
    change (5_000_000 - 1_000_000) * K_SCALE ≤ K_ZERO
    rw [UInt64.le_iff_toNat_le, hKZeroNat, hDeltaNat]
    omega
  have hSub : (Market.sub_kShort mData ((5_000_000 - 1_000_000) * K_SCALE))
      (s1.writeU64 (mData + Market.kLongOff) (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)) =
      .ok (K_ZERO - (5_000_000 - 1_000_000) * K_SCALE)
        ((s1.writeU64 (mData + Market.kLongOff)
          (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)).writeU64
            (mData + Market.kShortOff) (K_ZERO - (5_000_000 - 1_000_000) * K_SCALE)) := by
    unfold Market.sub_kShort subU64At loadU64 storeU64 rawLoadU64 rawStoreU64
      checkedSub64 SolanaM.require
    simp only [Bind.bind, SolanaM.bind, pure, Pure.pure, SolanaM.pure, hKS_after, hSubGe, ↓reduceIte]
  rw [ite_eq_right (by decide)]
  simp only [ite_true]
  rw [bind_ok (show Market.get_oiLong mData s1 = .ok 0 s1 from congrArg (fun v => SvmStep.ok v s1) hOiL1)]
  rw [bind_ok (show Market.get_rawBasisLong mData s1 = .ok 0 s1 from congrArg (fun v => SvmStep.ok v s1) hRL1)]
  rw [bind_ok (show Market.get_oiShort mData s1 = .ok 0 s1 from congrArg (fun v => SvmStep.ok v s1) hOiS1)]
  rw [bind_ok (show Market.get_rawBasisShort mData s1 = .ok 0 s1 from congrArg (fun v => SvmStep.ok v s1) hRS1)]
  rw [bind_ok hMul]
  rw [ite_eq_left (by decide : (((0 : UInt64) == 0) || decide ((0 : UInt64) ≥ 0)) = true)]
  rw [bind_ok (show (pure ((5_000_000 - 1_000_000) * K_SCALE) : SolanaM UInt64) s1 = .ok _ s1 from rfl)]
  rw [bind_ok hAdd]
  rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
  rw [bind_ok (show (pure ((5_000_000 - 1_000_000) * K_SCALE) : SolanaM UInt64) _ = .ok _ _ from rfl)]
  rw [bind_ok hSub]
  exact ⟨_, rfl⟩

private theorem oracle_after_clk_ok (mData ixPtr : Ptr) (s1 : SvmState)
    (hLast1 : s1.readU64 (mData + Market.lastOracleSlotOff) = 1)
    (hP1 : s1.readU64 (ixPtr + 1) = 5_000_000)
    (hS1 : s1.readU8 (ixPtr + 9) = 0)
    (hF1 : s1.readU64 (ixPtr + 10) = 0)
    (hOldP : s1.readU64 (mData + Market.markPriceOff) = 1_000_000)
    (hOiL1 : s1.readU64 (mData + Market.oiLongOff) = 0)
    (hOiS1 : s1.readU64 (mData + Market.oiShortOff) = 0)
    (hRL1 : s1.readU64 (mData + Market.rawBasisLongOff) = 0)
    (hRS1 : s1.readU64 (mData + Market.rawBasisShortOff) = 0)
    (hKL1 : s1.readU64 (mData + Market.kLongOff) = K_ZERO)
    (hKS_after : (s1.writeU64 (mData + Market.kLongOff)
      (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)).readU64 (mData + Market.kShortOff) = K_ZERO) :
    ∃ t, (do
      let lastSlot ← Market.get_lastOracleSlot mData
      SolanaM.require ((2 : UInt64) > lastSlot) PErr.oracleSameSlot
      let newPrice ← loadU64 ixPtr 1
      let fundSign ← loadU8 ixPtr 9
      let fundE6 ← loadU64 ixPtr 10
      SolanaM.require (newPrice > 0 && newPrice <= MAX_PRICE) PErr.invalidParams
      let oldPrice ← Market.get_markPrice mData
      let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
      let oiL ← Market.get_oiLong mData
      let oiS ← Market.get_oiShort mData
      let rL ← Market.get_rawBasisLong mData
      let rS ← Market.get_rawBasisShort mData
      let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
      if isEmpty then
        SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
      else
        let rawMaxMove ← Market.get_maxMoveBps mData
        let effMaxMove := if (2 : UInt64) == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
        let maxAllowed ← Math.mulDiv64 oldPrice effMaxMove BPS_DEN
        SolanaM.require (diff <= maxAllowed) PErr.oracleClamp
        let fundingCfg ← Market.get_fundingCfg mData
        if fundingCfg == 0 then
          SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
        else
          let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
          let remBudget := maxAllowed - diff
          let dt := (2 : UInt64) - lastSlot
          let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
          let maxFundDelta ←
            if dtCap == 0 || remBudget == 0 then pure 0
            else Math.mulDiv64 oldPrice (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)
          let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
          SolanaM.require (fundSign <= 1 && fundE6 <= fundCap) PErr.oracleClamp
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let (netLong, netDelta) : Bool × UInt64 :=
        if newPrice > oldPrice then
          if fundE6 == 0 then (true, diff)
          else if fundSign != 0 then (true, diff + fundE6)
          else if diff >= fundE6 then (true, diff - fundE6)
          else (false, fundE6 - diff)
        else if oldPrice > newPrice then
          if fundE6 == 0 then (false, diff)
          else if fundSign == 0 then (false, diff + fundE6)
          else if diff >= fundE6 then (false, diff - fundE6)
          else (true, fundE6 - diff)
        else
          (fundSign != 0, fundE6)
      if netDelta > 0 then
        applySidePay mData netLong netDelta
      let cfg ← Market.get_fundingCfg mData
      let premium ← Market.get_premiumEwma mData
      Market.set_premiumEwma mData (oraclePremium isEmpty cfg ((2 : UInt64) - lastSlot) premium)
      Market.set_markPrice mData newPrice
      Market.set_lastOracleSlot mData 2) s1 = .ok () t := by
  obtain ⟨s2, hSideRun⟩ := oracle_applySidePay_ok mData s1 hOiL1 hOiS1 hRL1 hRS1 hKL1 hKS_after
  rw [bind_ok (show Market.get_lastOracleSlot mData s1 = .ok 1 s1 from
    congrArg (fun v => SvmStep.ok v s1) hLast1)]
  rw [bind_ok (req_ok (by decide : decide ((2 : UInt64) > 1) = true))]
  rw [bind_ok (show loadU64 ixPtr 1 s1 = .ok 5_000_000 s1 from
    congrArg (fun v => SvmStep.ok v s1) hP1)]
  rw [bind_ok (show loadU8 ixPtr 9 s1 = .ok 0 s1 from
    congrArg (fun v => SvmStep.ok v s1) hS1)]
  rw [bind_ok (show loadU64 ixPtr 10 s1 = .ok 0 s1 from
    congrArg (fun v => SvmStep.ok v s1) hF1)]
  rw [bind_ok (req_ok (by decide :
    (decide ((5_000_000 : UInt64) > 0) && decide ((5_000_000 : UInt64) ≤ MAX_PRICE)) = true))]
  rw [bind_ok (show Market.get_markPrice mData s1 = .ok 1_000_000 s1 from
    congrArg (fun v => SvmStep.ok v s1) hOldP)]
  rw [bind_ok (show Market.get_oiLong mData s1 = .ok 0 s1 from
    congrArg (fun v => SvmStep.ok v s1) hOiL1)]
  rw [bind_ok (show Market.get_oiShort mData s1 = .ok 0 s1 from
    congrArg (fun v => SvmStep.ok v s1) hOiS1)]
  rw [bind_ok (show Market.get_rawBasisLong mData s1 = .ok 0 s1 from
    congrArg (fun v => SvmStep.ok v s1) hRL1)]
  rw [bind_ok (show Market.get_rawBasisShort mData s1 = .ok 0 s1 from
    congrArg (fun v => SvmStep.ok v s1) hRS1)]
  rw [ite_eq_left (by decide :
    ((0 : UInt64) == 0 && (0 : UInt64) == 0 && (0 : UInt64) == 0 && (0 : UInt64) == 0) = true)]
  rw [bind_ok (req_ok (by decide : ((0 : UInt8) == 0 && (0 : UInt64) == 0) = true))]
  rw [ite_eq_right (by decide : ¬ ((if (0 : UInt64) > 0 then (0 : UInt64) else 0) > 0))]
  rw [ite_eq_left (by decide : (5_000_000 : UInt64) ≥ 1_000_000)]
  rw [ite_eq_left (by decide : (5_000_000 : UInt64) > 1_000_000)]
  rw [ite_eq_left (by decide : ((0 : UInt64) == 0) = true)]
  dsimp -zeta only
  rw [ite_eq_left (by decide : (5_000_000 - 1_000_000 : UInt64) > 0)]
  dsimp only
  rw [bind_ok hSideRun]
  exact ⟨_, rfl⟩

private theorem op4_updateOracle_empty_fwd {c : Chain} {mkt oracleAuth pid : Pubkey} {ix : ByteArray}
    {m : ChainAcct}
    (S : LocalTxSetup c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle)
    (hIxSz : ix.size = 18)
    (hIxP : byteArrayReadU64 ix 1 = 5_000_000)
    (hIxS : byteArrayRead ix 9 = 0)
    (hIxF : byteArrayReadU64 ix 10 = 0)
    (hSlotC : c.slot = 2)
    (hm : c.accts mkt = some m) (hmo : m.owner = pid) (hms : m.data.size = Market.size.toNat)
    (hMag : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (hSt : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (hAuth : (Market.readBytes m.data).oracleAuth = oracleAuth)
    (hMark : (Market.readBytes m.data).markPrice = 1_000_000)
    (hLast : (Market.readBytes m.data).lastOracleSlot = 1)
    (hOiL : (Market.readBytes m.data).oiLong = 0)
    (hOiS : (Market.readBytes m.data).oiShort = 0)
    (hRL : (Market.readBytes m.data).rawBasisLong = 0)
    (hRS : (Market.readBytes m.data).rawBasisShort = 0)
    (hKL : (Market.readBytes m.data).kLong = K_ZERO)
    (hKS : (Market.readBytes m.data).kShort = K_ZERO) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid) = .ok () t := by
  have f₀ := S.facts 0 (by simp [updateOracleMetas])
  have f₁ := S.facts 1 (by simp [updateOracleMetas])
  have a₀ : S.slots.acct ⟨0, by simp [updateOracleMetas]⟩ = m := acct_of_lookup hm
  have sz₀ : (S.slots.acct ⟨0, by simp [updateOracleMetas]⟩).data.size = Market.size.toNat := a₀ ▸ hms
  have rd : Market.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) =
      Market.readBytes m.data := by
    have hPre := Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨0, by simp [updateOracleMetas]⟩)
      (Nat.le_of_eq sz₀.symm)
    rw [a₀] at hPre
    exact hPre.symm
  have sg₁ := f₁.signer_ne (List.mem_singleton_self _)
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, by simp [updateOracleMetas]⟩ rfl)
  have o₀ := f₀.owned (a₀ ▸ hmo)
  have l₀ := f₀.dataLen.trans (by rw [sz₀, UInt64.ofNat_toNat])
  have mag₀ : S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr 0)) = MAGIC_MARKET := by
    have h := (congrArg Market.magic rd).trans hMag
    dsimp only [Market.read] at h
    rwa [u64_add_0] at h
  have st₀ : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.statusOff) = STATUS_ACTIVE := by
    have h := (congrArg Market.status rd).trans hSt
    dsimp only [Market.read] at h
    exact h
  have hLenOk : decide (UInt64.ofNat ix.size ≥ 18) = true := by
    rw [hIxSz]
    rfl
  have hUnp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts (Nat.le_refl 2) (fun _ _ => rfl)
  obtain ⟨s1, hClkCert⟩ : ∃ s1, TxExecState (fun _ => False) Kernels.getClockSlot S.slots.sPre
      S.slots.sPre.slot s1 :=
    ⟨_, ((fwd_clock_of Core.Kernels.getClockSlot) S.slots.sPre (S.room (by decide))
      (show STACK_MEM_HI.toNat % 8 = 0 by decide)).1⟩
  have hSameM := Market.read_eq_of_memStackOr (f₀.spanValid (w := Market.size) (Nat.le_of_eq sz₀.symm))
    hClkCert.mem (fun _ _ h => h.elim)
  have hRd1 := hSameM.trans rd
  have hAgree := hClkCert.mem.accMemUnchanged S.slots.ixSpanValid (fun _ _ h => h)
  have hP1 : s1.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 5_000_000 :=
    (serializeTx_ix_readU64 S.bounds hAgree (off := 1) (by omega)).trans hIxP
  have hS1 : s1.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = 0 :=
    (serializeTx_ix_readU8 S.bounds hAgree (off := 9) (by omega)).trans hIxS
  have hF1 : s1.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 10) = 0 :=
    (serializeTx_ix_readU64 S.bounds hAgree (off := 10) (by omega)).trans hIxF
  have hLast1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.lastOracleSlotOff) = 1 := by
    have h := (congrArg Market.lastOracleSlot hRd1).trans hLast
    dsimp only [Market.read] at h
    exact h
  have hOldP : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.markPriceOff) = 1_000_000 := by
    have h := (congrArg Market.markPrice hRd1).trans hMark
    dsimp only [Market.read] at h
    exact h
  have hOiL1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.oiLongOff) = 0 := by
    have h := (congrArg Market.oiLong hRd1).trans hOiL
    dsimp only [Market.read] at h
    exact h
  have hOiS1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.oiShortOff) = 0 := by
    have h := (congrArg Market.oiShort hRd1).trans hOiS
    dsimp only [Market.read] at h
    exact h
  have hRL1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.rawBasisLongOff) = 0 := by
    have h := (congrArg Market.rawBasisLong hRd1).trans hRL
    dsimp only [Market.read] at h
    exact h
  have hRS1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.rawBasisShortOff) = 0 := by
    have h := (congrArg Market.rawBasisShort hRd1).trans hRS
    dsimp only [Market.read] at h
    exact h
  have hKL1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.kLongOff) = K_ZERO := by
    have h := (congrArg Market.kLong hRd1).trans hKL
    dsimp only [Market.read] at h
    exact h
  have hKS1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.kShortOff) = K_ZERO := by
    have h := (congrArg Market.kShort hRd1).trans hKS
    dsimp only [Market.read] at h
    exact h
  have hSpanM := f₀.spanValid (w := Market.size) (Nat.le_of_eq sz₀.symm)
  have hKDisj : (AccountView.dataPtr (S.slots.slotPtr 0) + Market.kLongOff).toNat + 8 ≤
      (AccountView.dataPtr (S.slots.slotPtr 0) + Market.kShortOff).toNat := by
    have h1 := (hSpanM.field_noWrap (off := Market.kLongOff) (w := 8) (by decide)).1
    have h2 := (hSpanM.field_noWrap (off := Market.kShortOff) (w := 8) (by decide)).1
    have hKLOff : Market.kLongOff.toNat = 256 := rfl
    have hKSOff : Market.kShortOff.toNat = 264 := rfl
    rw [h1, h2, hKLOff, hKSOff]
    omega
  have hKS_after : (s1.writeU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Market.kLongOff)
      (K_ZERO + (5_000_000 - 1_000_000) * K_SCALE)).readU64
      (AccountView.dataPtr (S.slots.slotPtr 0) + Market.kShortOff) = K_ZERO := by
    rw [readU64_writeU64_disjoint_span s1 _ _ _
      (hSpanM.field_noWrap (off := Market.kLongOff) (w := 8) (by decide)).2.1
      (hSpanM.field_noWrap (off := Market.kShortOff) (w := 8) (by decide)).2.1
      (Or.inl hKDisj)]
    exact hKS1
  have hClkK : TxExecState (fun _ => False) Kernels.getClockSlot S.slots.sPre 2 s1 := by
    have hSl : S.slots.sPre.slot = 2 := hSlotC
    rw [hSl] at hClkCert
    exact hClkCert
  have hPre1 : SolanaM.require (decide (UInt64.ofNat ix.size ≥ 18)) Err.invalidInstructionData S.slots.sPre =
      .ok () S.slots.sPre := (TxForward.fwd_require _ _ _ hLenOk).run
  have hPre2 : (AccountView.requireSigner (S.slots.slotPtr 1)) S.slots.sPre = .ok () S.slots.sPre := by
    unfold AccountView.requireSigner AccountView.isSigner SolanaM.require
    simp only [Bind.bind, SolanaM.bind, pure, Pure.pure, SolanaM.pure,
      rawLoadU8, bne_iff_ne, ne_eq, sg₁, not_false_eq_true, ↓reduceIte]
  have hPre3 : (AccountView.requireWritable (S.slots.slotPtr 0)) S.slots.sPre = .ok () S.slots.sPre := by
    unfold AccountView.requireWritable AccountView.isWritable SolanaM.require
    simp only [Bind.bind, SolanaM.bind, pure, Pure.pure, SolanaM.pure,
      rawLoadU8, bne_iff_ne, ne_eq, w₀, not_false_eq_true, ↓reduceIte]
  have hPre4 : checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
      S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkOwnedMagic
    rw [bind_ok (by
      unfold checkOwned
      rw [bind_ok ((requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨o₀, rfl⟩)]
      unfold AccountView.dataLen SolanaM.require
      simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
        rawLoadU64, l₀, beq_self_eq_true, ↓reduceIte]
      rfl)]
    unfold checkMagic AccountView.readDataU32 rawLoadU32 SolanaM.require
    have hMag0' : S.slots.sPre.readU32 (S.slots.slotPtr 0 + ABI.accDataOffset) = MAGIC_MARKET := mag₀
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
      u64_add_0, hMag0', beq_self_eq_true, ↓reduceIte]
  have hPre5 : (do
      let __st ← Market.get_status (AccountView.dataPtr (S.slots.slotPtr 0))
      SolanaM.require (__st == STATUS_ACTIVE) PErr.invalidStatus) S.slots.sPre = .ok () S.slots.sPre := by
    unfold Market.get_status loadU8 rawLoadU8 SolanaM.require
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
      st₀, beq_self_eq_true, ↓reduceIte]
  have hPre6 : Market.require_oracleAuth (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.unauthorized S.slots.sPre = .ok () S.slots.sPre :=
    (Market.require_oracleAuth_ok_iff _ _ _ _ _).mpr
      ⟨(congrArg Market.oracleAuth rd).trans (hAuth.trans f₁.key.symm), rfl⟩
  have hExec : ∃ t, handleUpdateOracle ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold handleUpdateOracle Lifecycle.UpdateOracleAccs.unpack
    rw [bind_ok (by
      rw [bind_ok hUnp.run]
      rfl)]
    dsimp only [TxBuilderAuto.ixSlice]
    rw [bind_ok hPre1, bind_ok hPre2, bind_ok hPre3, bind_ok hPre4]
    obtain ⟨_, sA, hA1, hA2⟩ := (bind_ok_iff ..).mp hPre5
    rw [bind_ok hA1, bind_ok hA2, bind_ok hPre6, bind_ok hClkK.run]
    exact oracle_after_clk_ok _ _ _ hLast1 hP1 hS1 hF1 hOldP hOiL1 hOiS1 hRL1 hRS1 hKL1 hKS_after
  obtain ⟨t, hT⟩ := hExec
  refine ⟨t, ?_⟩
  rw [dispatch_op_eq S hTag.1, hTag.2]
  exact hT

private abbrev oracleChain : Chain := WitnessAuto.mkChain 2 [emptyOracleMktAcct]
private abbrev oracleMs : List TxAccMeta := updateOracleMetas abiWMktKey abiWOwnerKey
private abbrev oracleIx : ByteArray := updateOracleIx 5_000_000 0 0

private theorem oracle_setup (sg : List Pubkey) :
    LocalTxSetup oracleChain oracleMs sg oracleIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem oracle_live : Live oracleChain oracleMs := by
  intro k _ a hA
  unfold oracleChain WitnessAuto.mkChain at hA
  simp only [List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · cases hA

private theorem emptyOracleMkt_props :
    emptyOracleMktAcct.data.size = Market.size.toNat ∧
    (Market.readBytes emptyOracleMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes emptyOracleMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes emptyOracleMktAcct.data).oracleAuth = abiWOwnerKey ∧
    (Market.readBytes emptyOracleMktAcct.data).markPrice = 1_000_000 ∧
    (Market.readBytes emptyOracleMktAcct.data).lastOracleSlot = 1 ∧
    (Market.readBytes emptyOracleMktAcct.data).oiLong = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).oiShort = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).rawBasisLong = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).rawBasisShort = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).kLong = K_ZERO ∧
    (Market.readBytes emptyOracleMktAcct.data).kShort = K_ZERO := by
  decide +kernel

private theorem oracle_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx oracleChain oracleMs [abiWOwnerKey] oracleIx abiVaultPid) = .ok () t := by
  obtain ⟨hSzM, hMagM, hStM, hAuthM, hMarkM, hSlotM, hOiLM, hOiSM, hRLM, hRSM, hKLM, hKSM⟩ :=
    emptyOracleMkt_props
  exact op4_updateOracle_empty_fwd (oracle_setup [abiWOwnerKey]) ⟨by decide, by decide⟩
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    rfl rfl hSzM hMagM hStM hAuthM hMarkM hSlotM hOiLM hOiSM hRLM hRSM hKLM hKSM

theorem updateOracleAuthAndBudgetNV_proved : UpdateOracleAuthAndBudgetNV := by
  obtain ⟨t, hDisp⟩ := oracle_dispatch_ok
  have hOk : coreOk oracleChain abiVaultPid oracleMs [abiWOwnerKey] oracleIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  obtain ⟨mkt, auth, rest, m0, m', hMs, hm0, _, _, _, _, _, _, _, hm',
    hMark, hSlot, hPrem, _⟩ :=
    updateOracleAuthAndBudget_proved oracleChain abiVaultPid oracleMs [abiWOwnerKey] oracleIx
      (oracle_setup [abiWOwnerKey]) oracle_live (by decide) (by decide) hOk
  simp only [oracleMs, updateOracleMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl⟩ := hMs
  have hM0Eq : m0 = emptyOracleMktAcct := Option.some.inj (hm0.symm.trans rfl)
  subst hM0Eq
  have hPRead : byteArrayReadU64 oracleIx 1 = 5_000_000 := by decide +kernel
  obtain ⟨_, _, _, _, hMarkM, _, hOiLM, hOiSM, hRLM, hRSM, _, _⟩ := emptyOracleMkt_props
  exact ⟨oracleChain, abiVaultPid, abiWMktKey, abiWOwnerKey, emptyOracleMktAcct, m', 5_000_000,
    oracle_setup [abiWOwnerKey], oracle_live, by decide, by decide, hm0,
    hOiLM, hOiSM, hMarkM ▸ (by decide), hOk, hm', hPRead ▸ hMark, hSlot,
    hPrem ⟨hOiLM, hOiSM, hRLM, hRSM⟩⟩

theorem updateOracleRejectsUnauthorizedOrSameSlotNV_proved :
    UpdateOracleRejectsUnauthorizedOrSameSlotNV := by
  have hS := oracle_setup []
  obtain ⟨hFail, hKeep⟩ := updateOracleRejectsUnauthorizedOrSameSlot_proved oracleChain abiVaultPid
    ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ [] [] oracleIx hS (by decide) (by decide)
    (Or.inl (by simp))
  obtain ⟨t, hDisp⟩ := oracle_dispatch_ok
  have hOk : coreOk oracleChain abiVaultPid oracleMs [abiWOwnerKey] oracleIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨oracleChain, abiVaultPid, abiWMktKey, abiWOwnerKey, emptyOracleMktAcct, 5_000_000,
    hS, by decide, by decide, rfl, emptyOracleMkt_props.2.2.2.1, hFail, hKeep, hOk⟩

/-! ### 4. Op 2 (`IxOp.createMarket`) Promises & Non-Vacuity Witnesses -/

theorem createMarketInitAndDexId_proved : CreateMarketInitAndDexId := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleCreateMarket ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨b, d0, m0, hd0, hm0, isDex, szM, uninit, wd, wm, frame, dexR, nextInc, vm, mktF⟩ :=
    createMarket_effect S.bounds hRun
  obtain ⟨_, _, _, _, _, _, hParse, hRules⟩ :=
    createMarket_birth _ _ _ (by decide : 400 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) hRun
  obtain ⟨_, b', rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound S.bounds hParse
  obtain ⟨hAdlShort, hFronted, _⟩ := hRules vm
  simp only [mktFields, Prod.mk.injEq] at mktF
  have hdFit : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := acctFit b.tx hd0 isDex.2.1
  have hmFit : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size := acctFit b.tx hm0 szM
  obtain ⟨hDirty, hUntouched⟩ := frameCommit2_local hLive b.tx ⟨0, by decide⟩ ⟨1, by decide⟩
    (b.allNonDup 0) (b.allNonDup 1) hdFit hmFit frame
  obtain ⟨d', hd', _, _, _, hdRead⟩ := Dex.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 0) hd0
    (Nat.le_of_eq isDex.2.1.symm) wd (hLive _ wd _ hd0)
  obtain ⟨m', hm', hmOwn, hmSz, _, hmRead⟩ := Market.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 1) hm0
    (Nat.le_of_eq szM.symm) wm (hLive _ wm _ hm0)
  have hDexEq : Dex.readBytes d'.data =
      { Dex.readBytes d0.data with nextMarketId := (Dex.readBytes d0.data).nextMarketId + 1 } :=
    hdRead.trans dexR
  have hMOwnPid : m0.owner = pid := by
    unfold handleCreateMarket at hRun
    obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b2, rfl, rfl, rfl, rfl, rfl, rfl⟩, hRun2⟩ :=
      via hRun (Lifecycle.CreateMarketAccs.unpack_sound S.bounds)
    dsimp only at hRun2
    svm_peel_step hRun2
    obtain ⟨⟨⟩, _, ⟨_, rfl⟩, hRun2⟩ := via hRun2 (b2.tx.lift_checkWritable (b2.allNonDup 0))
    obtain ⟨⟨⟩, _, ⟨rfl, _, _, _, _, _, _⟩, hRun2⟩ :=
      via hRun2 (b2.tx.lift_checkOwnedMagic (b2.allNonDup 0) (by decide))
    obtain ⟨⟨⟩, _, ⟨rfl, _, aM', hM', hMOwn, _, _, _⟩, _⟩ :=
      via hRun2 (freshChecked (hCpi := defaultCpiHandler) b2.tx (b2.allNonDup 1) (by decide))
    cases Option.some.inj (hm0.symm.trans hM')
    exact hMOwn
  have hLen : 4 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨mint, _ | ⟨oracleAuth, rest⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (dex :: mkt :: mint :: oracleAuth :: rest) sg ix =
        commitTx c (dex :: mkt :: mint :: oracleAuth :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    refine ⟨dex, mkt, mint, oracleAuth, rest, d0, m0, d', m', rfl, hd0, hm0, szM, uninit,
      hd', hDexEq, hdRead ▸ nextInc, ?_, hm', hmOwn.trans hMOwnPid,
      hmSz.trans szM, hmRead ▸ mktF.1, hmRead ▸ mktF.2.1, hmRead ▸ mktF.2.2.1,
      hmRead ▸ hAdlShort, hmRead ▸ mktF.2.2.2, hmRead ▸ hFronted, hUntouched⟩
    intro hSol
    rw [hDexEq]
    exact hSol

theorem createMarketRejectsBadParams_proved : CreateMarketRejectsBadParams := by
  intro c pid dex mkt mint oracleAuth rest sg ix
  dsimp only
  intro S hPos hOp hBad
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleCreateMarket ACC_MEM_LO
      (serializeTx c (dex :: mkt :: mint :: oracleAuth :: rest) sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  rcases hBad with hShort | hInit
  · unfold handleCreateMarket at hRun
    obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩, hRun⟩ :=
      via hRun (Lifecycle.CreateMarketAccs.unpack_sound S.bounds)
    obtain ⟨hLen, _⟩ := Verify.bind_require_ok hRun
    have hGe : 81 ≤ ix.size := by
      have hl : 81 ≤ UInt64.ofNat ix.size := of_decide_eq_true hLen
      exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hl) (Nat.mod_le ..)
    omega
  · obtain ⟨b, _, m0, _, hm0, _, _, hUninit, _⟩ := createMarket_effect S.bounds hRun
    have hAcc : c.acctOrEmpty mkt.key = m0 := AgaveAuto.acctOrEmpty_eq_of_lookup hm0
    rw [hAcc] at hInit
    exact hInit hUninit

private theorem createMarket_tail_ok (dData mData dexKey authKey ixPtr : Ptr)
    (ixLen : UInt64) (s : SvmState) (sZ : SvmState)
    (hLen81 : ixLen = 81)
    (hR1 : s.readU64 (ixPtr + 1) = 1_000_000)
    (hR9 : s.readU64 (ixPtr + 9) = 2000)
    (hR17 : s.readU64 (ixPtr + 17) = 1000)
    (hR25 : s.readU64 (ixPtr + 25) = 100)
    (hR33 : s.readU64 (ixPtr + 33) = 0)
    (hR41 : s.readU64 (ixPtr + 41) = 100)
    (hR49 : s.readU64 (ixPtr + 49) = 1_000_000)
    (hR65 : s.readU64 (ixPtr + 65) = 100)
    (hR73 : s.readU64 (ixPtr + 73) = 1000)
    (hMid0 : s.readU64 (dData + Dex.nextMarketIdOff) = 0)
    (hZeroOk : zeroWordsRun mData (Market.size >>> 3)
      (s.writeU64 (dData + Dex.nextMarketIdOff) 1) = .ok () sZ)
    (hZSp : sZ.stackSp = STACK_MEM_HI) :
    ∃ t, (do
      let initPrice ← loadU64 ixPtr 1
      let imBps ← loadU64 ixPtr 9
      let mmBps ← loadU64 ixPtr 17
      let liqFeeBps ← loadU64 ixPtr 25
      let tradeFeeBps ← loadU64 ixPtr 33
      let maxMoveBps ← loadU64 ixPtr 41
      let maxOi ← loadU64 ixPtr 49
      let maxStaleness ← loadU64 ixPtr 65
      let minMm ← loadU64 ixPtr 73
      let fundingCfg ← if ixLen >= 121 then loadU64 ixPtr 113 else pure 0
      let maxFrontBps ← if ixLen >= 123 then loadU16 ixPtr 121 else pure 0
      SolanaM.require (minMm > 0) PErr.invalidParams
      SolanaM.require (maxFrontBps.toUInt64 <= BPS_DEN) PErr.invalidParams
      if tradeFeeBps > 0 then
        SolanaM.require (ixLen >= 113) PErr.invalidParams
        SolanaM.require (!(← Kernels.pubkeyIsZero (ixPtr + 81))) PErr.invalidParams
      SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
      SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
      SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
      SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
      let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
      let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
      SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                       (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
      SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
      checkFundingCfg fundingCfg
      let initNot ← Math.mulDiv64Ceil maxOi initPrice POS_SCALE
      SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
      let mid ← Dex.get_nextMarketId dData
      Dex.set_nextMarketId dData (← checkedAdd64 mid 1)
      zeroWordsRun mData (Market.size >>> 3)
      Market.set_magic mData MAGIC_MARKET
      Market.set_status mData STATUS_ACTIVE
      Market.set_maxFrontBps mData maxFrontBps
      Market.set_marketId mData mid
      Market.copy_dex mData dexKey
      Market.copy_oracleAuth mData authKey
      Market.set_markPrice mData initPrice
      Market.set_lastOracleSlot mData (← Kernels.getClockSlot)
      Market.set_maxStaleness mData maxStaleness
      Market.set_imBps mData imBps
      Market.set_mmBps mData mmBps
      Market.set_liqFeeBps mData liqFeeBps
      Market.set_tradeFeeBps mData tradeFeeBps
      Market.set_maxMoveBps mData maxMoveBps
      Market.set_maxOi mData maxOi
      Market.set_adlLong mData ADL_ONE
      Market.set_adlShort mData ADL_ONE
      Market.set_kLong mData K_ZERO
      Market.set_kShort mData K_ZERO
      Market.set_minMm mData minMm
      if ixLen >= 113 then
        Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      Market.set_premiumEwma mData PREM_ZERO
      if ixLen >= 155 then
        Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then
        Market.copy_bufferAuth mData (ixPtr + 155)) s = .ok () t := by
  subst hLen81
  rw [bind_ok (show loadU64 ixPtr 1 s = .ok 1_000_000 s from congrArg (fun v => SvmStep.ok v s) hR1)]
  rw [bind_ok (show loadU64 ixPtr 9 s = .ok 2000 s from congrArg (fun v => SvmStep.ok v s) hR9)]
  rw [bind_ok (show loadU64 ixPtr 17 s = .ok 1000 s from congrArg (fun v => SvmStep.ok v s) hR17)]
  rw [bind_ok (show loadU64 ixPtr 25 s = .ok 100 s from congrArg (fun v => SvmStep.ok v s) hR25)]
  rw [bind_ok (show loadU64 ixPtr 33 s = .ok 0 s from congrArg (fun v => SvmStep.ok v s) hR33)]
  rw [bind_ok (show loadU64 ixPtr 41 s = .ok 100 s from congrArg (fun v => SvmStep.ok v s) hR41)]
  rw [bind_ok (show loadU64 ixPtr 49 s = .ok 1_000_000 s from congrArg (fun v => SvmStep.ok v s) hR49)]
  rw [bind_ok (show loadU64 ixPtr 65 s = .ok 100 s from congrArg (fun v => SvmStep.ok v s) hR65)]
  rw [bind_ok (show loadU64 ixPtr 73 s = .ok 1000 s from congrArg (fun v => SvmStep.ok v s) hR73)]
  simp -zeta only [
    ite_eq_right (by decide : ¬ ((81 : UInt64) ≥ 121)),
    ite_eq_right (by decide : ¬ ((81 : UInt64) ≥ 123)),
    ite_eq_right (by decide : ¬ ((0 : UInt64) > 0)),
    ite_eq_right (by decide : ¬ ((81 : UInt64) ≥ 113)),
    ite_eq_right (by decide : ¬ ((81 : UInt64) ≥ 155)),
    ite_eq_right (by decide : ¬ ((81 : UInt64) ≥ 187))]
  dsimp only
  rw [bind_ok (show (pure (0 : UInt64) : SolanaM UInt64) s = .ok 0 s from rfl)]
  rw [bind_ok (show (pure (0 : UInt16) : SolanaM UInt16) s = .ok 0 s from rfl)]
  rw [bind_ok (req_ok (by decide : decide ((1000 : UInt64) > 0) = true))]
  rw [bind_ok (req_ok (by decide : decide ((0 : UInt16).toUInt64 ≤ BPS_DEN) = true))]
  rw [bind_ok (req_ok (by decide :
    (decide ((1_000_000 : UInt64) > 0) && decide ((1_000_000 : UInt64) ≤ MAX_PRICE)) = true))]
  rw [bind_ok (req_ok (by decide :
    (decide ((100 : UInt64) ≥ 1) && decide ((100 : UInt64) ≤ MAX_STALENESS)) = true))]
  rw [bind_ok (req_ok (by decide :
    (decide ((1000 : UInt64) > 0) && decide ((1000 : UInt64) < 2000) &&
     decide ((2000 : UInt64) ≤ BPS_DEN)) = true))]
  rw [bind_ok (req_ok (by decide :
    (decide ((100 : UInt64) ≤ 1000) && decide ((100 : UInt64) ≤ 1500)) = true))]
  have hAdd1 : checkedAdd64 (5 * 100 + (100 * 100 * 12 + 9999) / 10000)
      (100 + (100 * (5 * 100 + (100 * 100 * 12 + 9999) / 10000) + 9999) / 10000) s =
      .ok ((5 * 100 + (100 * 100 * 12 + 9999) / 10000) +
        (100 + (100 * (5 * 100 + (100 * 100 * 12 + 9999) / 10000) + 9999) / 10000)) s := by
    unfold checkedAdd64
    rw [bind_ok (req_ok (by decide))]
    rfl
  have hAdd2 : checkedAdd64 1000 100 s = .ok (1000 + 100) s := by
    unfold checkedAdd64
    rw [bind_ok (req_ok (by decide))]
    rfl
  rw [bind_ok hAdd1, bind_ok hAdd2]
  rw [bind_ok (req_ok (by decide))]
  rw [bind_ok (req_ok (by decide :
    (decide ((0 : UInt64) ≤ 1000) && decide ((1_000_000 : UInt64) > 0) &&
     decide ((1_000_000 : UInt64) ≤ MAX_OI)) = true))]
  rw [bind_ok (show checkFundingCfg 0 s = .ok () s from rfl)]
  have hMulPure : Math.mulDiv64Ceil 1_000_000 1_000_000 POS_SCALE s = .ok 1_000_000 s :=
    mulDiv64Ceil_small 1_000_000 1_000_000 POS_SCALE 1_000_000 s (by decide) ⟨by decide, by decide⟩
      (by decide) (by decide) (by decide)
  rw [bind_ok hMulPure]
  rw [bind_ok (req_ok (by decide : decide ((1_000_000 : UInt64) ≤ MAX_MKT_NOTIONAL) = true))]
  rw [bind_ok (show Dex.get_nextMarketId dData s = .ok 0 s from congrArg (fun v => SvmStep.ok v s) hMid0)]
  have hAdd3 : checkedAdd64 0 1 s = .ok 1 s := by
    unfold checkedAdd64
    rw [bind_ok (req_ok (by decide))]
    rfl
  rw [bind_ok hAdd3]
  rw [bind_ok (show Dex.set_nextMarketId dData 1 s =
    .ok () (s.writeU64 (dData + Dex.nextMarketIdOff) 1) from rfl)]
  rw [bind_ok hZeroOk]
  have hPre7 : ∃ sPreClk, (do
      Market.set_magic mData MAGIC_MARKET
      Market.set_status mData STATUS_ACTIVE
      Market.set_maxFrontBps mData 0
      Market.set_marketId mData 0
      Market.copy_dex mData dexKey
      Market.copy_oracleAuth mData authKey
      Market.set_markPrice mData 1_000_000) sZ = .ok () sPreClk ∧
      sPreClk.stackSp = STACK_MEM_HI := ⟨_, rfl, hZSp⟩
  obtain ⟨sPreClk, hPre7Run, hPreClkSp⟩ := hPre7
  obtain ⟨_, s1, h1, hr⟩ := (bind_ok_iff ..).mp hPre7Run
  obtain ⟨_, s2, h2, hr⟩ := (bind_ok_iff ..).mp hr
  obtain ⟨_, s3, h3, hr⟩ := (bind_ok_iff ..).mp hr
  obtain ⟨_, s4, h4, hr⟩ := (bind_ok_iff ..).mp hr
  obtain ⟨_, s5, h5, hr⟩ := (bind_ok_iff ..).mp hr
  obtain ⟨_, s6, h6, h7⟩ := (bind_ok_iff ..).mp hr
  rw [bind_ok h1, bind_ok h2, bind_ok h3, bind_ok h4, bind_ok h5, bind_ok h6, bind_ok h7]
  have hRoom : MathSpecs.StackRoom sPreClk 41 := by
    unfold MathSpecs.StackRoom
    rw [hPreClkSp]
    exact ⟨by decide, Nat.le_refl _⟩
  have hAl : sPreClk.stackSp.toNat % 8 = 0 := by
    rw [hPreClkSp]
    decide
  obtain ⟨sClk, hClkRun⟩ : ∃ sClk, Kernels.getClockSlot sPreClk = .ok sPreClk.slot sClk :=
    ⟨_, ((fwd_clock_of Core.Kernels.getClockSlot) sPreClk hRoom hAl).1.run⟩
  rw [bind_ok hClkRun]
  exact ⟨_, rfl⟩

private theorem op2_createMarket_fwd {c : Chain} {dex mkt mint oracleAuth pid : Pubkey}
    {ix : ByteArray} {d m : ChainAcct}
    (S : LocalTxSetup c (createMarketMetas dex mkt mint oracleAuth) [] ix pid)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.createMarket)
    (hIxSz : ix.size = 81)
    (hIx1 : byteArrayReadU64 ix 1 = 1_000_000)
    (hIx9 : byteArrayReadU64 ix 9 = 2000)
    (hIx17 : byteArrayReadU64 ix 17 = 1000)
    (hIx25 : byteArrayReadU64 ix 25 = 100)
    (hIx33 : byteArrayReadU64 ix 33 = 0)
    (hIx41 : byteArrayReadU64 ix 41 = 100)
    (hIx49 : byteArrayReadU64 ix 49 = 1_000_000)
    (hIx65 : byteArrayReadU64 ix 65 = 100)
    (hIx73 : byteArrayReadU64 ix 73 = 1000)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (hdq : (Dex.readBytes d.data).quoteMint = mint)
    (hMid : (Dex.readBytes d.data).nextMarketId = 0)
    (hm : c.accts mkt = some m) (hmo : m.owner = pid) (hms : m.data.size = Market.size.toNat)
    (hmm : byteArrayReadU32 m.data 0 = 0) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (createMarketMetas dex mkt mint oracleAuth) [] ix pid) = .ok () t := by
  have f₀ := S.facts 0 (by simp [createMarketMetas])
  have f₁ := S.facts 1 (by simp [createMarketMetas])
  have f₂ := S.facts 2 (by simp [createMarketMetas])
  have a₀ : S.slots.acct ⟨0, by simp [createMarketMetas]⟩ = d := acct_of_lookup hd
  have a₁ : S.slots.acct ⟨1, by simp [createMarketMetas]⟩ = m := acct_of_lookup hm
  have sz₀ : (S.slots.acct ⟨0, by simp [createMarketMetas]⟩).data.size = Dex.size.toNat := a₀ ▸ hds
  have sz₁ : (S.slots.acct ⟨1, by simp [createMarketMetas]⟩).data.size = Market.size.toNat := a₁ ▸ hms
  have rd₀ := (f₀.readStruct (svm_codec Dex) (Nat.le_of_eq sz₀.symm)).trans
    (congrArg Dex.readBytes (congrArg ChainAcct.data a₀))
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, by simp [createMarketMetas]⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, by simp [createMarketMetas]⟩ rfl)
  have o₀ := f₀.owned (a₀ ▸ hdo)
  have o₁ := f₁.owned (a₁ ▸ hmo)
  have l₀ := f₀.dataLen.trans (by rw [sz₀, UInt64.ofNat_toNat])
  have l₁ := f₁.dataLen.trans (by rw [sz₁, UInt64.ofNat_toNat])
  have mag₀ : S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr 0)) = MAGIC_DEX := by
    rw [← u64_add_0 (AccountView.dataPtr (S.slots.slotPtr 0))]
    exact (congrArg Dex.magic rd₀).trans hdm
  have mag₁ : S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr 1)) = 0 := by
    have h := f₁.readU32 0 (Nat.le_trans (by decide) (Nat.le_of_eq sz₁.symm))
    rw [u64_add_0, a₁] at h
    exact h.trans hmm
  have hLen81 : UInt64.ofNat ix.size = 81 := by
    rw [hIxSz]
    rfl
  have hLen81Ge : decide (UInt64.ofNat ix.size ≥ 81) = true := by
    rw [hLen81]
    rfl
  have hUnp := TxForward.fwd_unpack4 S.slots PErr.aliasedAccounts (Nat.le_refl 4) (fun _ _ => rfl)
  have hR1 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 1_000_000 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 1) (by omega)).trans hIx1
  have hR9 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = 2000 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 9) (by omega)).trans hIx9
  have hR17 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 17) = 1000 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 17) (by omega)).trans hIx17
  have hR25 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 25) = 100 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 25) (by omega)).trans hIx25
  have hR33 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 33) = 0 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 33) (by omega)).trans hIx33
  have hR41 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 41) = 100 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 41) (by omega)).trans hIx41
  have hR49 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 49) = 1_000_000 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 49) (by omega)).trans hIx49
  have hR65 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 65) = 100 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 65) (by omega)).trans hIx65
  have hR73 : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 73) = 1000 :=
    (serializeTx_ix_readU64 S.bounds (fun _ _ => rfl) (off := 73) (by omega)).trans hIx73
  have hMid0 : S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.nextMarketIdOff) = 0 :=
    (congrArg Dex.nextMarketId rd₀).trans hMid
  let sSet := S.slots.sPre.writeU64 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.nextMarketIdOff) 1
  obtain ⟨⟨⟩, sZ, hZCert, hZSp⟩ := fwd_zeroWords (AccountView.dataPtr (S.slots.slotPtr 1)) 0
    (Market.size >>> 3) sSet (f₁.spanValid (w := Market.size) (Nat.le_of_eq sz₁.symm)).2
  have hStep1 : SolanaM.require (decide (UInt64.ofNat ix.size ≥ 81)) Err.invalidInstructionData S.slots.sPre =
      .ok () S.slots.sPre := req_ok hLen81Ge
  have hStep2 : (AccountView.requireWritable (S.slots.slotPtr 0)) S.slots.sPre = .ok () S.slots.sPre := by
    unfold AccountView.requireWritable AccountView.isWritable SolanaM.require
    simp only [Bind.bind, SolanaM.bind, pure, Pure.pure, SolanaM.pure,
      rawLoadU8, bne_iff_ne, ne_eq, w₀, not_false_eq_true, ↓reduceIte]
  have hStep3 : checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
      S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkOwnedMagic
    rw [bind_ok (by
      unfold checkOwned
      rw [bind_ok ((requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨o₀, rfl⟩)]
      unfold AccountView.dataLen SolanaM.require
      simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
        rawLoadU64, l₀, beq_self_eq_true, ↓reduceIte]
      rfl)]
    unfold checkMagic AccountView.readDataU32 rawLoadU32 SolanaM.require
    have hMag0' : S.slots.sPre.readU32 (S.slots.slotPtr 0 + ABI.accDataOffset) = MAGIC_DEX := mag₀
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
      u64_add_0, hMag0', beq_self_eq_true, ↓reduceIte]
  have hStep4 : (simplePrivate% checkFreshAccount) (S.slots.slotPtr 1) S.slots.progIdPtr Market.size
      S.slots.sPre = .ok () S.slots.sPre := by
    change (do
      AccountView.requireWritable (S.slots.slotPtr 1)
      checkOwned (S.slots.slotPtr 1) S.slots.progIdPtr Market.size
      checkUninitErr (S.slots.slotPtr 1)) S.slots.sPre = .ok () S.slots.sPre
    rw [bind_ok (by
      unfold AccountView.requireWritable AccountView.isWritable SolanaM.require
      simp only [Bind.bind, SolanaM.bind, pure, Pure.pure, SolanaM.pure,
        rawLoadU8, bne_iff_ne, ne_eq, w₁, not_false_eq_true, ↓reduceIte]
      rfl)]
    rw [bind_ok (by
      unfold checkOwned
      rw [bind_ok ((requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨o₁, rfl⟩)]
      unfold AccountView.dataLen SolanaM.require
      simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
        rawLoadU64, l₁, beq_self_eq_true, ↓reduceIte]
      rfl)]
    unfold checkUninitErr checkMagic AccountView.readDataU32 rawLoadU32 SolanaM.require
    have hMag1' : S.slots.sPre.readU32 (S.slots.slotPtr 1 + ABI.accDataOffset) = 0 := mag₁
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure,
      u64_add_0, hMag1', beq_self_eq_true, ↓reduceIte]
  have hStep5 : Dex.require_quoteMint (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.keyPtr (S.slots.slotPtr 2)) PErr.mintMismatch S.slots.sPre = .ok () S.slots.sPre :=
    (Dex.require_quoteMint_ok_iff _ _ _ _ _).mpr ⟨(congrArg Dex.quoteMint rd₀).trans (hdq.trans f₂.key.symm), rfl⟩
  have hExec : ∃ t, handleCreateMarket ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold handleCreateMarket Lifecycle.CreateMarketAccs.unpack
    rw [bind_ok (by
      rw [bind_ok hUnp.run]
      rfl)]
    dsimp only [TxBuilderAuto.ixSlice]
    rw [bind_ok hStep1, bind_ok hStep2, bind_ok hStep3, bind_ok hStep4, bind_ok hStep5]
    exact createMarket_tail_ok (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.keyPtr (S.slots.slotPtr 0))
      (AccountView.keyPtr (S.slots.slotPtr 3)) (afterAccsPtr ACC_MEM_LO S.slots.specs + 8)
      (UInt64.ofNat ix.size) S.slots.sPre sZ hLen81
      hR1 hR9 hR17 hR25 hR33 hR41 hR49 hR65 hR73 hMid0 hZCert.run hZSp.1
  obtain ⟨t, hT⟩ := hExec
  refine ⟨t, ?_⟩
  rw [dispatch_op_eq S hTag.1, hTag.2]
  exact hT

private abbrev cmAccts : List ChainAcct := [openDexAcct, freshMktAcct, abiMintAcct]
private abbrev cmChain : Chain := WitnessAuto.mkChain 10 cmAccts
private abbrev cmMs : List TxAccMeta := createMarketMetas abiDexKey abiWMktKey abiWMintKey abiWOwnerKey

private theorem cm_setup (ix : ByteArray) (hIx : ix.size ≤ PACKET_DATA_SIZE) :
    LocalTxSetup cmChain cmMs [] ix abiVaultPid :=
  ⟨by decide +kernel, by decide, hIx, by decide +kernel⟩

private theorem cm_live : Live cmChain cmMs := by
  intro k _ a hA
  unfold cmChain WitnessAuto.mkChain at hA
  simp only [cmAccts, List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · split at hA
    · cases hA
      decide
    · split at hA
      · cases hA
        decide
      · cases hA

private theorem freshMkt_size : freshMktAcct.data.size = Market.size.toNat := by
  simp [freshMktAcct, ByteArray.size, Array.size_replicate]

private theorem freshMkt_magic0 : byteArrayReadU32 freshMktAcct.data 0 = 0 :=
  byteArrayReadU32_replicate_zero Market.size.toNat 0

private theorem cm_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx cmChain cmMs [] validCreateMarketIx abiVaultPid) = .ok () t :=
  op2_createMarket_fwd (cm_setup validCreateMarketIx (by decide)) ⟨by decide, by decide⟩
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl freshMkt_size freshMkt_magic0

theorem createMarketInitAndDexIdNV_proved : CreateMarketInitAndDexIdNV := by
  obtain ⟨t, hDisp⟩ := cm_dispatch_ok
  have hOk : coreOk cmChain abiVaultPid cmMs [] validCreateMarketIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  obtain ⟨dex, mkt, mint, auth, rest, d0, m0, d', m', hMs, hd0, hm0, _, hUninit,
    hd', hdRead, _, _, hm', _, _, hMag, hSt, _⟩ :=
    createMarketInitAndDexId_proved cmChain abiVaultPid cmMs [] validCreateMarketIx
      (cm_setup validCreateMarketIx (by decide)) cm_live (by decide) (by decide) hOk
  simp only [cmMs, createMarketMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hMs
  exact ⟨cmChain, abiVaultPid, abiDexKey, abiWMktKey, abiWMintKey, abiWOwnerKey,
    d0, m0, d', m', validCreateMarketIx,
    cm_setup validCreateMarketIx (by decide), cm_live, by decide, by decide,
    hd0, hm0, hUninit, hOk, hd', hm', by rw [hdRead], hMag, hSt⟩

theorem createMarketRejectsBadParamsNV_proved : CreateMarketRejectsBadParamsNV := by
  have hS := cm_setup ⟨#[IxOp.createMarket]⟩ (by decide)
  obtain ⟨hFail, hKeep⟩ := createMarketRejectsBadParams_proved cmChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWMintKey, false⟩ ⟨abiWOwnerKey, false⟩ [] []
    ⟨#[IxOp.createMarket]⟩ hS (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨t, hDisp⟩ := cm_dispatch_ok
  have hOk : coreOk cmChain abiVaultPid cmMs [] validCreateMarketIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨cmChain, abiVaultPid, abiDexKey, abiWMktKey, abiWMintKey, abiWOwnerKey,
    openDexAcct, freshMktAcct, validCreateMarketIx,
    hS, by decide, by decide, rfl, rfl, freshMkt_magic0, hFail, hKeep, hOk⟩

/-! ### 5. Op 19 (`IxOp.closeAccount`) Promises & Non-Vacuity Witnesses -/

private theorem closeAccount_full_guards {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p) :
    let oldData := (c.acctOrEmpty b.accKey).data
    let p0 := PortfolioHeader.readBytes oldData
    let m0 := Market.readBytes oldData
    ((p0.magic = MAGIC_PORTFOLIO ∧ p0.owner = b.authorityKey ∧
        p0.capital = 0 ∧ p0.totalLockedMm = 0 ∧ p0.totalMm = 0 ∧ p0.totalIm = 0 ∧
        ∀ j : Nat, j < MAX_LEGS.toNat →
          (legAt oldData j).active = 0 ∧ (legAt oldData j).side = SIDE_FLAT) ∨
      (m0.magic = MAGIC_MARKET ∧ m0.status = STATUS_RESOLVED ∧
        m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0 ∧
        m0.insurance = 0 ∧ m0.insFronted = 0 ∧ m0.buffer = 0 ∧ m0.realizedPool = 0 ∧
        m0.rewardAccrued = 0 ∧ m0.activeLegs = 0 ∧ m0.totalPosPnl = 0)) := by
  open Percolator.Core.Impl.SimpleOpsDsl in
  obtain ⟨⟨_, _, _, _, _⟩, _, ⟨rfl, b', rfl, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds)
  dsimp only at run
  unfold runCloseAccount runDirectClose Query.Close.run at run
  let txAll : TxSlotBundle c metas signers ix p metas.length :=
    { hB := bounds, hLen := Nat.le_refl _,
      nonDup := fun i => !((txAccSpecs c metas signers)[i.val]'(by
        rw [txAccSpecs_length]
        exact i.isLt)).isDup,
      hNonDup := fun i h => by simpa only [Bool.not_eq_true'] using h }
  let idx : Slot3 → Fin metas.length := fun
    | .a0 => ⟨0, Nat.lt_of_lt_of_le (by decide) b'.tx.hLen⟩
    | .a1 => ⟨1, Nat.lt_of_lt_of_le (by decide) b'.tx.hLen⟩
    | .a2 => ⟨b'.destCanon.val, Nat.lt_of_lt_of_le b'.destCanon.isLt b'.tx.hLen⟩
  have full : ∀ i : Slot3, txAll.nonDup (idx i) = true := fun i => by
    cases i
    · have h0 := b'.tx.hNonDup ⟨0, by decide⟩ b'.acc_nonDup
      simp only [txAll, idx, h0, Bool.not_false]
    · have h1 := b'.tx.hNonDup ⟨1, by decide⟩ b'.authority_nonDup
      simp only [txAll, idx, h1, Bool.not_false]
    · have h2 := b'.tx.hNonDup b'.destCanon b'.dest_canon_nonDup
      simp only [txAll, idx, h2, Bool.not_false]
  obtain ⟨hIxReq, run⟩ := Verify.bind_require_ok run
  have hIx1 : 1 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hIxReq)
    have hSm := bounds.2.2
    have hLen : (UInt64.ofNat ix.size).toNat = ix.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    exact hLen ▸ hGe
  have hDec := Query.decodeSlots txAll idx full (MemStackOr.refl _ _) hIx1
  change (closeAccountHandler.read.run (Query.slotCursor txAll idx) >>= fun a => _) txAll.sPre = .ok () t at run
  have hReadValid := closeAccountHandler.read.valid hDec (closeAccount_read_bounded _)
  obtain ⟨isPfl, sR, hReadOk, _⟩ := (bind_ok_iff ..).mp run
  rw [hReadValid] at hReadOk
  cases hEv : closeAccountHandler.read.eval (Query.inputs c metas signers ix p idx) with
  | error _ =>
    rw [hEv] at hReadOk
    cases hReadOk
  | ok flag =>
    simp only [closeAccountHandler, requireSpec, requireDistinct, queryIf,
      Query.query_bind, Query.exists_unit, VerifiedHandler.AccountSpec.check_eval_ok_iff,
      Query.size, Query.check, Query.same, Query.tag, Query.Key.get,
      Query.succeeds_test, Except.ok.injEq, exists_eq_left',
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, and_true, Pure.pure, Query.pure] at hEv
    obtain ⟨_, _, _, _, _, hRest⟩ := hEv
    have hKey0 : b.accKey = (metas[0]'(Nat.lt_of_lt_of_le (by decide) b'.tx.hLen)).key := rfl
    have hKey1 : b.authorityKey = (metas[1]'(Nat.lt_of_lt_of_le (by decide) b'.tx.hLen)).key := rfl
    simp only [Query.inputs, idx] at hRest
    by_cases hPM : byteArrayReadU32 (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b'.tx.hLen)).key).data
        PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO
    · simp only [hPM, ↓reduceIte, Query.query_bind, Query.exists_unit, Query.word, Query.check,
        Query.succeeds_test, Except.ok.injEq, exists_eq_left', Bool.and_eq_true, beq_iff_eq,
        and_true, checkAllLegsFlat, checkLegFlat, Query.byte] at hRest
      obtain ⟨_, hOwnEq, ⟨⟨⟨hCap0, hLock0⟩, hMm0⟩, hIm0⟩,
        ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩, _⟩ := hRest
      left
      refine ⟨hKey0.symm ▸ hPM,
        by
          show byteArrayReadPubkey (c.acctOrEmpty b.accKey).data PortfolioHeader.ownerOff.toNat = b.authorityKey
          rw [hKey0, hKey1]
          exact of_decide_eq_true hOwnEq,
        hKey0.symm ▸ hCap0, hKey0.symm ▸ hLock0, hKey0.symm ▸ hMm0, hKey0.symm ▸ hIm0, ?_⟩
      have hToLeg (j : Nat) (hj : j < 8)
          (h : byteArrayRead (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b'.tx.hLen)).key).data
                (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat = 0 ∧
               byteArrayRead (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b'.tx.hLen)).key).data
                (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat = SIDE_FLAT) :
          (legAt (c.acctOrEmpty b.accKey).data j).active = 0 ∧
          (legAt (c.acctOrEmpty b.accKey).data j).side = SIDE_FLAT := by
        rw [hKey0]
        unfold legAt
        dsimp only [portfolioLayout, TypedStructArray.readSlotBytes, TypedStructArray.slotOffNat,
          Leg.readBytes, PortfolioHeader.size, Leg.size, Leg.activeOff, Leg.sideOff]
        change byteArrayRead (sliceBytes _ (144 + j * 104) 104) 0 = 0 ∧
          byteArrayRead (sliceBytes _ (144 + j * 104) 104) 1 = SIDE_FLAT
        rw [byteArrayRead_sliceBytes _ _ 104 0 (by decide),
          byteArrayRead_sliceBytes _ _ 104 1 (by decide), Nat.add_zero]
        have hOff : (PortfolioHeader.size + UInt64.ofNat j * Leg.size).toNat = 144 + j * 104 := by
          have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide
        have hAOff : (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat = 144 + j * 104 := by
          rw [show Leg.activeOff = 0 from rfl, u64_add_0, hOff]
        have hSOff : (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat = 144 + j * 104 + 1 := by
          have h1 : Leg.sideOff.toNat = 1 := rfl
          rw [u64_add_toNat_noWrap (by omega), hOff, h1]
        rw [hAOff, hSOff] at h
        exact h
      intro j hj
      have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
        have : j < 8 := hj
        omega
      rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hToLeg 0 (by decide) hL0
      · exact hToLeg 1 (by decide) hL1
      · exact hToLeg 2 (by decide) hL2
      · exact hToLeg 3 (by decide) hL3
      · exact hToLeg 4 (by decide) hL4
      · exact hToLeg 5 (by decide) hL5
      · exact hToLeg 6 (by decide) hL6
      · exact hToLeg 7 (by decide) hL7
    · simp only [hPM, ↓reduceIte] at hRest
      by_cases hMM : byteArrayReadU32 (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b'.tx.hLen)).key).data
          PortfolioHeader.magicOff.toNat = MAGIC_MARKET
      · simp only [hMM, ↓reduceIte, Query.query_bind, Query.exists_unit, Query.byte,
          Query.word, Query.succeeds_test, Except.ok.injEq, exists_eq_left', and_true] at hRest
        obtain ⟨_, hStRes, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩ := hRest
        right
        exact ⟨hKey0.symm ▸ hMM, hKey0.symm ▸ hStRes,
          hKey0.symm ▸ h1, hKey0.symm ▸ h2, hKey0.symm ▸ h3, hKey0.symm ▸ h4,
          hKey0.symm ▸ h5, hKey0.symm ▸ h6, hKey0.symm ▸ h7, hKey0.symm ▸ h8,
          hKey0.symm ▸ h9, hKey0.symm ▸ h10, hKey0.symm ▸ h11⟩
      · simp only [hMM, ↓reduceIte, Query.query_bind, Query.exists_unit, Query.succeeds_test] at hRest
        exact False.elim (Bool.false_ne_true hRest.1.1)

theorem closeAccountAuthAndRentReturn_proved : CloseAccountAuthAndRentReturn := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleCloseAccount ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    rw [dispatch_op_eq S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨b, hSig, hNe, _, wi, wj, _, sz, kind, len, fits, tail⟩ := closeAccount_effect S.bounds hRun
  have hGuards := closeAccount_full_guards S.bounds hRun b
  obtain ⟨hClosed, mid, hFr0, hLam, _⟩ := closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
    (fun eq => hNe ((congrArg b.tx.key eq).trans b.dest_canon_key))
    wi wj len fits (kind.elim (· ▸ by decide) (· ▸ by decide)) b.dest_canon_key tail
  have hFrame : MemStackOr b.tx.sPre t (b.tx.inDirtySlots [0, b.destCanon.val]) := by
    refine (hFr0.trans_union hLam).weaken ?_
    rintro x (⟨i, hMem, nd, hHit⟩ | hHit | hHit)
    · exact b.tx.inDirtyDataSlots_sub_inDirtySlots ⟨i, by simp [List.mem_singleton.mp hMem], nd, hHit⟩
    · exact ⟨b.destCanon, by simp, b.dest_canon_nonDup, lamports_inSlotFull b.dest_canon_nonDup hHit⟩
    · exact ⟨0, by simp, b.acc_nonDup, lamports_inSlotFull b.acc_nonDup hHit⟩
  have hUntouched : ∀ key, key ≠ b.accKey → key ≠ b.destKey →
      (c.accts key = none → metaIsWritable ms key = false) →
      (commitTx c ms sg t).accts key = c.accts key := by
    intro key hni hnj hnew
    exact b.tx.commitTx_untouched_of_memStackOr rfl hFrame
      (fun i _ he hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h0 | h1
        · exact hni (he.symm.trans (congrArg b.tx.key (Fin.ext h0)))
        · exact hnj (he.symm.trans ((congrArg b.tx.key (Fin.ext h1)).trans b.dest_canon_key)))
      hnew (hLive key)
  have hLen : 3 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨acc, _ | ⟨authority, _ | ⟨dest, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (acc :: authority :: dest :: rest) sg ix =
        commitTx c (acc :: authority :: dest :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    exact ⟨acc, authority, dest, rest, rfl, hSig, hNe, hGuards, hClosed.1, hClosed.2, hUntouched⟩

theorem closeAccountRejectsUnauthorizedOrNonEmpty_proved : CloseAccountRejectsUnauthorizedOrNonEmpty := by
  refine ⟨?_, ?_⟩
  · intro c pid acc authority dest rest sg ix
    dsimp only
    intro S hPos hOp hBad
    apply reject_of_no_ok
    intro t hDisp
    have hRun : handleCloseAccount ACC_MEM_LO
        (serializeTx c (acc :: authority :: dest :: rest) sg ix pid) = .ok () t := by
      rw [dispatch_op_eq S hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨b, hSig, _, _⟩ := closeAccount_effect S.bounds hRun
    have hGuards := closeAccount_full_guards S.bounds hRun b
    have hEqMag : (PortfolioHeader.readBytes (c.acctOrEmpty acc.key).data).magic =
        (Market.readBytes (c.acctOrEmpty acc.key).data).magic := rfl
    rcases hBad with hNoSg | ⟨hPMag, hPBad⟩ | ⟨hMMag, hMBad⟩
    · exact hNoSg hSig
    · rcases hGuards with ⟨_, hOwn, hCap, _⟩ | ⟨hM, _⟩
      · rcases hPBad with hOwnNe | hCapNe
        · exact hOwnNe hOwn
        · exact hCapNe hCap
      · exact absurd (hPMag.symm.trans (hEqMag.trans hM)) (by decide)
    · rcases hGuards with ⟨hP, _⟩ | ⟨_, hSt, _⟩
      · exact absurd (hMMag.symm.trans (hEqMag.symm.trans hP)) (by decide)
      · exact hMBad hSt
  · intro c pid acc authority dest rest sg ix
    dsimp only
    intro hBounds _ hOp hEq
    apply reject_of_no_ok
    intro t hDisp
    obtain ⟨o, hCode, hH⟩ := Percolator.Verify.TypedChainComposition.routeOK hBounds hDisp
    have hEqO : o = .closeAccount := by
      cases o
      all_goals try rfl
      all_goals exact absurd (hCode.symm.trans hOp) (by decide)
    subst hEqO
    have hRun : handleCloseAccount ACC_MEM_LO
        (serializeTx c (acc :: authority :: dest :: rest) sg ix pid) = .ok () t := hH
    obtain ⟨_, _, hNe, _⟩ := closeAccount_effect hBounds hRun
    exact hNe hEq

private abbrev closeAccts : List ChainAcct := [emptyClosePflAcct, closeDestAcct]
private abbrev closeChain : Chain := WitnessAuto.mkChain 1 closeAccts
private abbrev closeMs : List TxAccMeta := closeAccountMetas abiWPflKey abiWOwnerKey abiWDestKey

private theorem close_setup (sg : List Pubkey) :
    LocalTxSetup closeChain closeMs sg closeAccountIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem close_live : Live closeChain closeMs := by
  intro k _ a hA
  unfold closeChain WitnessAuto.mkChain at hA
  simp only [closeAccts, List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · split at hA
    · cases hA
      decide
    · cases hA

private theorem closePfl_props :
    emptyClosePflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).owner = abiWOwnerKey ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).capital = 0 ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).totalMm = 0 ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).totalIm = 0 ∧
    ∀ j < 8, (portfolioLayout.readSlotBytes emptyClosePflAcct.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes emptyClosePflAcct.data j).side = SIDE_FLAT := by
  decide +kernel

private theorem close_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx closeChain closeMs [abiWOwnerKey] closeAccountIx abiVaultPid) = .ok () t ∧
      CloseCommit closeChain (commitTx closeChain closeMs [abiWOwnerKey] t) abiWPflKey abiWDestKey := by
  obtain ⟨sz, mag, own, cap, lock, mm, im, flat⟩ := closePfl_props
  obtain ⟨t, hRun, _, hCommit⟩ := op19_closeAccount_constructive (P := witPolicy)
    (c := closeChain) (pfl := abiWPflKey) (owner := abiWOwnerKey) (dest := abiWDestKey)
    (ix := closeAccountIx) (pid := abiVaultPid) (a := emptyClosePflAcct)
    (close_setup [abiWOwnerKey]) (fun _ _ => ⟨trivial, id⟩) ⟨by decide, by decide⟩
    rfl rfl sz mag own cap lock mm im flat (by decide +kernel)
  exact ⟨t, hRun, hCommit⟩

theorem closeAccountAuthAndRentReturnNV_proved : CloseAccountAuthAndRentReturnNV := by
  obtain ⟨t, hDisp, hCommit⟩ := close_dispatch_ok
  have hOk : coreOk closeChain abiVaultPid closeMs [abiWOwnerKey] closeAccountIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  have hRc : runCore closeChain abiVaultPid closeMs [abiWOwnerKey] closeAccountIx =
      commitTx closeChain closeMs [abiWOwnerKey] t := runCore_of_ok hDisp
  have hp0 : closeChain.accts abiWPflKey = some emptyClosePflAcct := rfl
  have hd0 : closeChain.accts abiWDestKey = some closeDestAcct := rfl
  have hPos : 0 < (closeChain.acctOrEmpty abiWPflKey).lamports.toNat +
      (closeChain.acctOrEmpty abiWDestKey).lamports.toNat := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hp0, AgaveAuto.acctOrEmpty_eq_of_lookup hd0]
    decide
  obtain ⟨d', hd', hdLam⟩ := hCommit.dest hPos
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hp0, AgaveAuto.acctOrEmpty_eq_of_lookup hd0] at hdLam
  exact ⟨closeChain, abiVaultPid, abiWPflKey, abiWOwnerKey, abiWDestKey,
    emptyClosePflAcct, closeDestAcct, d',
    close_setup [abiWOwnerKey], close_live, by decide, by decide,
    hp0, hd0, by decide, hOk, hRc ▸ hCommit.1, hRc ▸ hd', hdLam⟩

private theorem closeAlias_bounds :
    AgaveTxBounds closeChain (closeAccountMetas abiWPflKey abiWOwnerKey abiWPflKey)
      [abiWOwnerKey] closeAccountIx := by
  unfold AgaveTxBounds
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro m hm
  simp only [closeAccountMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals decide +kernel

theorem closeAccountRejectsUnauthorizedOrNonEmptyNV_proved :
    CloseAccountRejectsUnauthorizedOrNonEmptyNV := by
  have hS := close_setup []
  obtain ⟨hFail, hKeep⟩ := closeAccountRejectsUnauthorizedOrNonEmpty_proved.1 closeChain abiVaultPid
    ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩ [] [] closeAccountIx
    hS (by decide) (by decide) (Or.inl (by simp))
  obtain ⟨hFailA, hKeepA⟩ := closeAccountRejectsUnauthorizedOrNonEmpty_proved.2 closeChain abiVaultPid
    ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWPflKey, true⟩ [] [abiWOwnerKey] closeAccountIx
    closeAlias_bounds (by decide) (by decide) rfl
  obtain ⟨t, hDisp, _⟩ := close_dispatch_ok
  have hOk : coreOk closeChain abiVaultPid closeMs [abiWOwnerKey] closeAccountIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨closeChain, abiVaultPid, abiWPflKey, abiWOwnerKey, abiWDestKey, emptyClosePflAcct,
    hS, closeAlias_bounds, by decide, by decide, rfl, closePfl_props.2.2.1,
    hFail, hKeep, hFailA, hKeepA, hOk⟩

/-! ### 6. Master Slice-1 Bundle -/

theorem adminAndOracle_complete : AdminAndOraclePromises :=
  ⟨initDexGenesisAndVault_proved, initDexRejectsAlreadyInitOrUnsigned_proved,
   initPortfolioFreshAndZeroLegs_proved, initPortfolioRejectsUnsigned_proved,
   updateOracleAuthAndBudget_proved, updateOracleRejectsUnauthorizedOrSameSlot_proved,
   createMarketInitAndDexId_proved, createMarketRejectsBadParams_proved,
   closeAccountAuthAndRentReturn_proved, closeAccountRejectsUnauthorizedOrNonEmpty_proved,
   initDexGenesisAndVaultNV_proved, initDexRejectsAlreadyInitOrUnsignedNV_proved,
   initPortfolioFreshAndZeroLegsNV_proved, initPortfolioRejectsUnsignedNV_proved,
   updateOracleAuthAndBudgetNV_proved, updateOracleRejectsUnauthorizedOrSameSlotNV_proved,
   createMarketInitAndDexIdNV_proved, createMarketRejectsBadParamsNV_proved,
   closeAccountAuthAndRentReturnNV_proved, closeAccountRejectsUnauthorizedOrNonEmptyNV_proved⟩

end Percolator.Core.Proofs
