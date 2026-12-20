import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.BufferAndIns
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.BufferAndInsSafety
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
open Percolator.Core.Impl (dexSolvent amountIx depositBufferHandler depositHandler VaultSlot)
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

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

private theorem depositBuffer_performs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    {r : Percolator.Core.Impl.DepositRead} {res : UInt64 × UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : depositBufferHandler.eval (Query.inputs c ms sg ix pid (vaultIndex hLen)) 0 =
      .ok (r, res, fs₁, fs₂)) :
    let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots (vaultIndex hLen)
    depositBufferHandler.run (pure 0) cur S.slots.sPre =
      wordStores (cur.slot .state).dataPtr fs₁
        (wordStores (cur.slot .dex).dataPtr fs₂
          (depositBufferHandler.after r 0 res cur)) S.slots.sPre := by
  intro cur
  let idx : VaultSlot → Fin ms.length := vaultIndex hLen
  let x := Query.inputs c ms sg ix pid idx
  have hIxFit : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hBound : depositBufferHandler.Bounded :=
    depositHandler_bounded Market.size MAGIC_MARKET Market.dexOff Market.bufferOff
      Dex.totalBufferOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have hP := depositBufferHandler.performs hBound hPacket hReads
    (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  dsimp only [x, idx] at hP
  rw [hEv] at hP
  exact hP

private theorem op24_dispatch_ok_of
    (S : LocalTxSetup bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op24_eq S (by decide) (by decide)
  have hL := bufIns_lookups
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  let idx : VaultSlot → Fin dBufMetas.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hP := bufIns_data_props
  have hEv : depositBufferHandler.eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6⟩, (240_000, 240_000, 1_040_000),
        [(Market.bufferOff, 240_000)],
        [(Dex.totalBufferOff, 240_000), (Dex.vaultBalanceOff, 1_040_000)]) := by
    unfold depositBufferHandler
    rw [depositHandler_eval_ok_iff]
    have hADex : x.acct .dex = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
    have hASt : x.acct .state = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
    have hAVault : x.acct .vault = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
    have hAMint : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
    rw [hADex, hASt, hAVault, hAMint]
    have hStByte : byteArrayRead bufInsMktAcct.data Market.statusOff.toNat = STATUS_ACTIVE := by
      have hEq : ∀ d, byteArrayRead d Market.statusOff.toNat = (Market.readBytes d).status := fun _ => rfl
      rw [hEq]
      exact hP.status
    have hBufWord : byteArrayReadU64 bufInsMktAcct.data Market.bufferOff.toNat = 200_000 := by
      have hEq : ∀ d, byteArrayReadU64 d Market.bufferOff.toNat = (Market.readBytes d).buffer := fun _ => rfl
      rw [hEq]
      exact hP.buf
    have hTotBufWord : byteArrayReadU64 bufInsDexAcct.data Dex.totalBufferOff.toNat = 200_000 := by
      have hEq : ∀ d, byteArrayReadU64 d Dex.totalBufferOff.toNat = (Dex.readBytes d).totalBuffer := fun _ => rfl
      rw [hEq]
      exact hP.totBuf
    have hVbWord : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := by
      have hEq : ∀ d, byteArrayReadU64 d Dex.vaultBalanceOff.toNat = (Dex.readBytes d).vaultBalance := fun _ => rfl
      rw [hEq]
      exact hP.vaultBal
    have hDecByte : byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 := by
      have hEq : ∀ d, byteArrayRead d Dex.decimalsOff.toNat = (Dex.readBytes d).decimals := fun _ => rfl
      rw [hEq]
      exact hP.decimals
    have hDexMag : byteArrayReadU32 bufInsDexAcct.data 0 = MAGIC_DEX := by
      have hEq : ∀ d, byteArrayReadU32 d 0 = (Dex.readBytes d).magic := fun _ => rfl
      rw [hEq]
      exact hP.dexMagic
    have hMktMag : byteArrayReadU32 bufInsMktAcct.data 0 = MAGIC_MARKET := by
      have hEq : ∀ d, byteArrayReadU32 d 0 = (Market.readBytes d).magic := fun _ => rfl
      rw [hEq]
      exact hP.mktMagic
    have hMktDexPk : byteArrayReadPubkey bufInsMktAcct.data Market.dexOff.toNat = abiDexKey := by
      have hEq : ∀ d, byteArrayReadPubkey d Market.dexOff.toNat = (Market.readBytes d).dex := fun _ => rfl
      rw [hEq]
      exact hP.mktDex
    have hQmPk : byteArrayReadPubkey bufInsDexAcct.data Dex.quoteMintOff.toNat = abiWMintKey := by
      have hEq : ∀ d, byteArrayReadPubkey d Dex.quoteMintOff.toNat = (Dex.readBytes d).quoteMint := fun _ => rfl
      rw [hEq]
      exact hP.quoteMint
    have hVpPk : byteArrayReadPubkey bufInsDexAcct.data Dex.vaultPdaOff.toNat = abiVaultKey := by
      have hEq : ∀ d, byteArrayReadPubkey d Dex.vaultPdaOff.toNat = (Dex.readBytes d).vaultPda := fun _ => rfl
      rw [hEq]
      exact hP.vaultPda
    refine ⟨by decide, by decide, by decide, by decide,
      (fun _ => ⟨by decide, by decide⟩),
      rfl, (by
        rw [hP.dexSz]
        rfl), hDexMag,
      rfl, (by
        rw [hP.mktSz]
        rfl), hMktMag,
      by decide, hMktDexPk, Or.inl rfl,
      hQmPk, hVpPk, rfl, rfl, by decide,
      (fun _ => Or.inl hStByte),
      (by
        simp only [Percolator.Core.Impl.DepositRead.mk.injEq]
        exact ⟨by decide +kernel, hBufWord.symm, hTotBufWord.symm, hVbWord.symm, hDecByte.symm⟩),
      by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
  have hPerf := depositBuffer_performs S (Nat.le_refl 7) hEv
  obtain ⟨s1, hs1⟩ : ∃ t, t = S.slots.sPre.writeU64 (S.slots.dataPtr 1 + Market.bufferOff) 240_000 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (S.slots.dataPtr 0 + Dex.totalBufferOff) 240_000 := ⟨_, rfl⟩
  obtain ⟨sMid, hsMid⟩ : ∃ t, t = s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 1_040_000 := ⟨_, rfl⟩
  have hp1 : s1 = { S.slots.sPre with mem := s1.mem, stackSp := S.slots.sPre.stackSp } := writeU64_plain hs1
  have hp2 : s2 = { S.slots.sPre with mem := s2.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hs2, hp1]
  have hp3 : sMid = { S.slots.sPre with mem := sMid.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hsMid, hp2]
  have hDexSz : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    rw [hA0]
    decide +kernel
  have hMktSz : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    rw [hA1]
    decide +kernel
  have hf1 : MemStackOr S.slots.sPre s1 (TxCommitFrame.dirtyData S.slots [⟨1, by decide⟩]) := by
    rw [hs1]
    exact writeU64_dirty_step S (k := ⟨1, by decide⟩) (off := Market.bufferOff) hMktSz (by decide)
  have hf2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData S.slots [⟨0, by decide⟩]) := by
    rw [hs2]
    exact writeU64_dirty_step S (k := ⟨0, by decide⟩) (off := Dex.totalBufferOff) hDexSz (by decide)
  have hf3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData S.slots [⟨0, by decide⟩]) := by
    rw [hsMid]
    exact writeU64_dirty_step S (k := ⟨0, by decide⟩) (off := Dex.vaultBalanceOff) hDexSz (by decide)
  have hFw : MemStackOr S.slots.sPre sMid (TxCommitFrame.dirtyData S.slots [⟨1, by decide⟩, ⟨0, by decide⟩]) :=
    writes_join hf1 (hf2.trans_same hf3)
  have hTI := S.transferInputs (tok := ⟨6, by decide⟩) (src := ⟨3, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨2, by decide⟩)
    (by decide) (S.metaWritable ⟨3, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    hA3 hA4 hA5 bufIns_deposit_splFacts
  have hJ := transferInputs_canonical_after S hTI
    (by
      rw [hA3]
      rfl)
    (by
      rw [hA5]
      rfl)
    hp3
    hFw (by
      intro i hi hMem
      simp only [Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false] at hi hMem
      rcases hi with h | h | h | h | h
      all_goals rcases hMem with hm | hm
      all_goals exact absurd (h.symm.trans hm) (by decide))
  have hAuthSig : SplTokenSpecs.accCallerSigner sMid (S.slots.slotPtr 2) = true := by
    have hPriv : sMid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by rw [hp3]
    have hMem2 : sMid.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
        S.slots.sPre.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) :=
      ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFw (S.nonDup ⟨2, by decide⟩))
        (S.slots.slotPtr 2 + ABI.accIsSignerOffset) (by
          have hSpan : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := hJ.authoritySpan.2
          have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hAdd : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
            u64_add_toNat_noWrap (by omega)
          change (S.slots.slotPtr 2).toNat ≤ (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat ∧
            (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat < (S.slots.slotPtr 2).toNat + 88
          omega)).symm
    have hEq : ∀ {s s' : SvmState} {acc : AccountView},
        s'.callerSlotPrivileges = s.callerSlotPrivileges →
        s'.mem (acc + ABI.accIsSignerOffset) = s.mem (acc + ABI.accIsSignerOffset) →
        SplTokenSpecs.accCallerSigner s' acc = SplTokenSpecs.accCallerSigner s acc := by
      intro s s' acc hp hm
      unfold SplTokenSpecs.accCallerSigner
      rw [hp, hm]
    exact (hEq hPriv hMem2).trans (S.accCallerSigner (i := ⟨2, by decide⟩) (List.mem_singleton_self _))
  have hRoom : StackRoom sMid 377 := by
    have hR : StackRoom S.slots.sPre 377 := S.room (by decide)
    unfold StackRoom at hR ⊢
    rw [hp3]
    exact hR
  obtain ⟨⟨⟩, t, eXfer, _, _⟩ := tokenTransferChecked_succeeds hJ hRoom hAuthSig
  refine ⟨t, ?_⟩
  rw [hDisp]
  unfold handleDepositBuffer runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (by decide) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hFun :
      (fun i : VaultSlot => match i with
          | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
          | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
          | .tokProg => S.slots.slotPtr 6) = cur.slot := by
    funext i
    cases i
    all_goals rfl
  have hRunEq :
      depositBufferHandler.run (pure 0)
        { slot := fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
            | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6
          ix := TxBuilderAuto.ixSlice S.slots, pid := S.slots.progIdPtr } S.slots.sPre =
      depositBufferHandler.run (pure 0) cur S.slots.sPre := by
    rw [hFun]
    rfl
  refine hRunEq.trans ?_
  rw [hPerf]
  dsimp only [depositBufferHandler, depositHandler, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after, Percolator.Core.Impl.depositSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil]
  have hD1 : AccountView.dataPtr (S.slots.slotPtr ↑(1 : Fin 7)) = S.slots.dataPtr 1 := rfl
  have hD0 : AccountView.dataPtr (S.slots.slotPtr ↑(0 : Fin 7)) = S.slots.dataPtr 0 := rfl
  rw [hD1, ← hs1, wordStores_cons, hD0, ← hs2, wordStores_cons, wordStores_nil, ← hsMid]
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run]
  exact eXfer.run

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
