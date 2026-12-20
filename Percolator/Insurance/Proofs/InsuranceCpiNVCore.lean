import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Core.Proofs.Cash
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceCpiNVCore

Real `Percolator.Core.dispatch` Op 8 (`DepositInsurance`) + real `defaultCpiHandler` SPL Token v1
forward witness on `cpiDepositZeroChain`, backing `DepositZeroDilutionAndBooksNV`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core.VaultOps Percolator.Core.Kernels
open Percolator.Insurance.Audit Percolator.Insurance.Abi

private theorem core_mkInsChain_mem {slot : UInt64} {accts : List ChainAcct} {k : Pubkey}
    {a : ChainAcct} (h : (mkInsChain slot accts).accts k = some a) : a ∈ accts := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hMem := List.mem_of_find?_eq_some hFind
  have hMap := List.mem_map.mp hMem
  obtain ⟨orig, hOrig, hPair⟩ := hMap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hEqOrig : orig = a := by
    cases orig
    exact hEq
  exact hEqOrig ▸ hOrig

private abbrev depCoreMs : List TxAccMeta :=
  coreDepositMetas insDexKey insMktKey insOwnerKey insUserTokKey insMintKey
    insVaultKey splTokenProgId

private theorem depCore_localSetup :
    LocalTxSetup cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := core_mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

private theorem depCore_vaultLive :
    Percolator.Core.Audit.VaultLive cpiDepositZeroChain depCoreMs := by
  refine ⟨fun k _ a ha => ?_, fun k _ a ha hOwn hSz hNat => ?_⟩
  · have hMem := core_mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]
  · have hMem := core_mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hNat (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd hNat (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)

private theorem depCore_splFacts :
    SplTransferFacts
      (mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000)
      (mkSplMintAcct insMintKey 6)
      (mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000)
      insMintKey insOwnerKey 5_000 6 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by decide +kernel), ?_, ?_, rfl, rfl⟩
  all_goals decide +kernel

private theorem depCore_add_ok {p off amt err : UInt64} {s : SvmState}
    (hFit : (s.readU64 (p + off)).toNat + amt.toNat < 2 ^ 64) :
    addU64AtErr p off amt err s = .ok (s.readU64 (p + off) + amt)
      (s.writeU64 (p + off) (s.readU64 (p + off) + amt)) :=
  (addU64AtErr_ok_iff p off amt err (s.readU64 (p + off) + amt) s _).mpr
    ⟨hFit, rfl, u64_add_toNat_noWrap hFit, rfl⟩

private theorem depCore_custody_ok {s : SvmState} {dData mint vault tok : Ptr}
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

private theorem depCore_dex_acct :
    cpiDepositZeroChain.acctOrEmpty insDexKey = mkCpiDexAcct 10_000 10_000 := rfl

private theorem depCore_mkt_acct :
    cpiDepositZeroChain.acctOrEmpty insMktKey =
      mkCpiMktAcct insInstantPoolKey insMktId 10_000 0 := rfl

private theorem depCore_src_acct :
    cpiDepositZeroChain.acctOrEmpty insUserTokKey =
      mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl

private theorem depCore_mint_acct :
    cpiDepositZeroChain.acctOrEmpty insMintKey = mkSplMintAcct insMintKey 6 := rfl

private theorem depCore_vault_acct :
    cpiDepositZeroChain.acctOrEmpty insVaultKey =
      mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

private theorem depCore_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
      .ok () t := by
  let S := depCore_localSetup
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
      handleDepositInsurance ACC_MEM_LO
        (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) := by
    unfold Percolator.Core.dispatch
    rw [bind_ok (S.bounds.valid_input insCoreProgKey).parseIxOnly_valid]
    dsimp only
    have hGe1 : decide (UInt64.ofNat (coreDepositIx 5_000).size ≥ 1) = true := by decide
    rw [bind_ok (by simp [SolanaM.require, hGe1, SolanaM.pure] :
      SolanaM.require (UInt64.ofNat (coreDepositIx 5_000).size ≥ 1) Err.invalidInstructionData
        (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
        .ok () (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey))]
    have hOp8 : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs cpiDepositZeroChain depCoreMs [insOwnerKey]) + 8)
        0 (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
        .ok IxOp.depositInsurance
          (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) := by
      have h1 : (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs cpiDepositZeroChain depCoreMs [insOwnerKey]) + 8 + 0) =
          byteArrayRead (coreDepositIx 5_000) (0 : UInt64).toNat := S.ixByte 0 (by decide)
      rw [u64_add_0] at h1
      simpa [loadU8, rawLoadU8, u64_add_0] using congrArg
        (fun v => SvmStep.ok v (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey]
          (coreDepositIx 5_000) insCoreProgKey))
        (h1.trans (by decide : byteArrayRead (coreDepositIx 5_000) 0 = IxOp.depositInsurance))
    rw [bind_ok hOp8]
    rfl
  have hA0 : S.slots.acct ⟨0, by decide⟩ = mkCpiDexAcct 10_000 10_000 := depCore_dex_acct
  have hA1 : S.slots.acct ⟨1, by decide⟩ = mkCpiMktAcct insInstantPoolKey insMktId 10_000 0 := depCore_mkt_acct
  have hA3 : S.slots.acct ⟨3, by decide⟩ = mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 :=
    depCore_src_acct
  have hA4 : S.slots.acct ⟨4, by decide⟩ = mkSplMintAcct insMintKey 6 := depCore_mint_acct
  have hA5 : S.slots.acct ⟨5, by decide⟩ = mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 :=
    depCore_vault_acct
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := by
    rw [hA0]
    decide +kernel
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := by
    rw [hA1]
    decide +kernel
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) =
      Dex.readBytes (mkCpiDexAcct 10_000 10_000).data := by
    rw [← hA0]
    exact f0.readStruct (svm_codec Dex) (Nat.le_of_eq hSz0.symm)
  have hRdM : Market.read S.slots.sPre (S.slots.dataPtr 1) =
      Market.readBytes (mkCpiMktAcct insInstantPoolKey insMktId 10_000 0).data := by
    rw [← hA1]
    exact f1.readStruct (svm_codec Market) (Nat.le_of_eq hSz1.symm)
  have hTI := S.transferInputs (tok := ⟨6, by decide⟩) (src := ⟨3, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨2, by decide⟩)
    (by decide) (S.metaWritable ⟨3, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    hA3 hA4 hA5 depCore_splFacts
  have hAuthSig : SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr 2) = true :=
    S.accCallerSigner (i := ⟨2, by decide⟩) (List.mem_singleton_self _)
  obtain ⟨⟨⟩, u, eXfer, _, _⟩ := tokenTransferChecked_succeeds hTI (S.room (by decide)) hAuthSig
  have hInsPre : S.slots.sPre.readU64 (S.slots.dataPtr 1 + Market.insuranceOff) = 10_000 :=
    (congrArg Market.insurance hRdM).trans (by decide +kernel)
  have hTiPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) = 10_000 :=
    (congrArg Dex.totalInsurance hRdD).trans (by decide +kernel)
  have hVbPre : S.slots.sPre.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 10_000 :=
    (congrArg Dex.vaultBalance hRdD).trans (by decide +kernel)
  have hDecPre : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.decimalsOff) = 6 := by
    have h1 := f0.readU8 Dex.decimalsOff (by
      rw [hSz0]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hStPre : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 1) + Market.statusOff) =
      STATUS_ACTIVE := by
    have h1 := f1.readU8 Market.statusOff (by
      rw [hSz1]
      decide)
    rw [hA1] at h1
    exact h1.trans (by decide +kernel)
  have hFs3 : 72 ≤ (S.slots.acct ⟨3, by decide⟩).data.size := by
    rw [hA3]
    decide +kernel
  have hFs5 : 72 ≤ (S.slots.acct ⟨5, by decide⟩).data.size := by
    rw [hA5]
    decide +kernel
  have hKeep (k : Fin 7) (hk3 : k ≠ ⟨3, by decide⟩) (hk5 : k ≠ ⟨5, by decide⟩)
      (off : UInt64) (hFit : off.toNat + 8 ≤ (S.slots.acct k).data.size) :
      u.readU64 (S.slots.dataPtr k.val + off) = S.slots.sPre.readU64 (S.slots.dataPtr k.val + off) := by
    have hSubK := FrameAuto.slot_data_subspan (off := off) (w := 8) (S.nonDup k)
      (Nat.le_trans hFit (Nat.le_add_right _ _))
    have hSub3 := FrameAuto.slot_data_subspan (off := 64) (w := 8) (S.nonDup ⟨3, by decide⟩)
      (Nat.le_trans hFs3 (Nat.le_add_right _ _))
    have hSub5 := FrameAuto.slot_data_subspan (off := 64) (w := 8) (S.nonDup ⟨5, by decide⟩)
      (Nat.le_trans hFs5 (Nat.le_add_right _ _))
    exact readU64_outside_writes eXfer.mem (FrameAuto.slot_spanValid hSubK (S.nonDup k))
      (Avoids.spans₂
        (FrameAuto.slots_disjoint hSubK hSub3 hk3 (S.nonDup k) (S.nonDup _))
        (FrameAuto.slots_disjoint hSubK hSub5 hk5 (S.nonDup k) (S.nonDup _)))
  have hInsU : u.readU64 (S.slots.dataPtr 1 + Market.insuranceOff) = 10_000 :=
    (hKeep ⟨1, by decide⟩ (by decide) (by decide) Market.insuranceOff (by
      change Market.insuranceOff.toNat + 8 ≤ (S.slots.acct ⟨1, by decide⟩).data.size
      rw [hSz1]
      decide)).trans hInsPre
  have hTiU : u.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) = 10_000 :=
    (hKeep ⟨0, by decide⟩ (by decide) (by decide) Dex.totalInsuranceOff (by
      change Dex.totalInsuranceOff.toNat + 8 ≤ (S.slots.acct ⟨0, by decide⟩).data.size
      rw [hSz0]
      decide)).trans hTiPre
  have hVbU : u.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 10_000 :=
    (hKeep ⟨0, by decide⟩ (by decide) (by decide) Dex.vaultBalanceOff (by
      change Dex.vaultBalanceOff.toNat + 8 ≤ (S.slots.acct ⟨0, by decide⟩).data.size
      rw [hSz0]
      decide)).trans hVbPre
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
  have hWMins := FrameAuto.slot_data_subspan (off := Market.insuranceOff) (w := 8)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDti := FrameAuto.slot_data_subspan (off := Dex.totalInsuranceOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDvb := FrameAuto.slot_data_subspan (off := Dex.vaultBalanceOff) (w := 8)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  let u1 := u.writeU64 (S.slots.dataPtr 1 + Market.insuranceOff)
    (u.readU64 (S.slots.dataPtr 1 + Market.insuranceOff) + 5_000)
  have hF1 : MemStackOr u u1 (inSpan (S.slots.dataPtr 1 + Market.insuranceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanM (off := Market.insuranceOff) (by decide)).2)
  have hTiU1 : u1.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) = 10_000 :=
    (readU64_outside_writes hF1 (FrameAuto.slot_spanValid hWDti (S.nonDup _))
      (Avoids.span (FrameAuto.slots_disjoint hWDti hWMins (by decide) (S.nonDup _) (S.nonDup _)))).trans hTiU
  let u2 := u1.writeU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff)
    (u1.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) + 5_000)
  have hF2 : MemStackOr u1 u2 (inSpan (S.slots.dataPtr 0 + Dex.totalInsuranceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.totalInsuranceOff) (by decide)).2)
  have hVbU2 : u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 10_000 :=
    (readU64_outside_writes (hF1.trans hF2) (FrameAuto.slot_spanValid hWDvb (S.nonDup _))
      (Avoids.spans₂ (FrameAuto.slots_disjoint hWDvb hWMins (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))).trans hVbU
  have hLen9 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ (by decide : 9 ≤ (coreDepositIx 5_000).size)))
  have hIxWord : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 5_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  refine ⟨u2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)
    (u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) + 5_000), ?_⟩
  rw [hDisp]
  unfold handleDepositInsurance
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
    ((congrArg Dex.magic hRdD).trans (by decide +kernel)))).run).trans ?_
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f1.owned (by
    rw [hA1]
    rfl))
    (f1.dataLen.trans (by
      rw [hSz1]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Market.magic hRdM).trans (by decide +kernel)))).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f0.key.trans
    ((congrArg Market.dex hRdM).trans (by decide +kernel)).symm)).run).trans ?_
  refine (bind_ok (depCore_custody_ok f4.marker f5.marker f6.marker f6.key
    (f4.key.trans ((congrArg Dex.quoteMint hRdD).trans (by decide +kernel)).symm)
    (f5.key.trans ((congrArg Dex.vaultPda hRdD).trans (by decide +kernel)).symm)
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
  unfold Market.add_insurance Dex.add_totalInsurance Dex.add_vaultBalance
  refine (bind_ok (depCore_add_ok (by
    change (u.readU64 (S.slots.dataPtr 1 + Market.insuranceOff)).toNat + (5_000 : UInt64).toNat < 2 ^ 64
    rw [hInsU]
    decide))).trans ?_
  refine (bind_ok (depCore_add_ok (by
    change (u1.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff)).toNat + (5_000 : UInt64).toNat < 2 ^ 64
    rw [hTiU1]
    decide))).trans ?_
  refine (bind_ok (depCore_add_ok (by
    change (u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)).toNat + (5_000 : UInt64).toNat < 2 ^ 64
    rw [hVbU2]
    decide))).trans ?_
  rfl

private theorem qinputs_key_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {h : n ≤ ms.length} (i : Fin n) {k : Pubkey}
    (hk : (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt h)).key = k) :
    (Query.inputs c ms sg ix pid (prefixIndex n h)).key i = k := hk

private theorem qinputs_acct_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {h : n ≤ ms.length} (i : Fin n) {k : Pubkey}
    (hk : (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt h)).key = k) :
    (Query.inputs c ms sg ix pid (prefixIndex n h)).acct i = c.acctOrEmpty k :=
  congrArg c.acctOrEmpty hk

private theorem depCore_eval_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hLen : 7 ≤ ms.length}
    {rd : Percolator.Core.Impl.DepositInsuranceRead} {res : UInt64 × UInt64 × UInt64}
    {fs₁ fs₂ : Contract.Words}
    (hEval : Percolator.Core.Impl.depositInsuranceHandler.eval
      (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c.slot = .ok (rd, res, fs₁, fs₂)) :
    rd = ⟨byteArrayReadU64 ix 1,
      byteArrayReadU64 (c.acctOrEmpty (ms[1]'(by omega)).key).data Market.insuranceOff.toNat,
      byteArrayReadU64 (c.acctOrEmpty (ms[0]'(by omega)).key).data Dex.totalInsuranceOff.toNat,
      byteArrayReadU64 (c.acctOrEmpty (ms[0]'(by omega)).key).data Dex.vaultBalanceOff.toNat,
      byteArrayRead (c.acctOrEmpty (ms[0]'(by omega)).key).data Dex.decimalsOff.toNat⟩ ∧
    res = (rd.mktIns + rd.amount, rd.totIns + rd.amount, rd.vaultBal + rd.amount) := by
  obtain ⟨_, hQ, hC, _, _⟩ := (Query.CpiUpdate2.eval_ok
    Percolator.Core.Impl.depositInsuranceHandler.toCpiUpdate2
    (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c.slot rd res fs₁ fs₂).mp hEval
  have hRdEq : rd = ⟨byteArrayReadU64 ix 1,
      byteArrayReadU64 (c.acctOrEmpty (ms[1]'(by omega)).key).data Market.insuranceOff.toNat,
      byteArrayReadU64 (c.acctOrEmpty (ms[0]'(by omega)).key).data Dex.totalInsuranceOff.toNat,
      byteArrayReadU64 (c.acctOrEmpty (ms[0]'(by omega)).key).data Dex.vaultBalanceOff.toNat,
      byteArrayRead (c.acctOrEmpty (ms[0]'(by omega)).key).data Dex.decimalsOff.toNat⟩ := by
    unfold VerifiedCpiHandler2.toCpiUpdate2 Percolator.Core.Impl.depositInsuranceHandler at hQ
    dsimp only at hQ
    rw [guardedRead_eval_ok_iff] at hQ
    have hRead := hQ.2.2
    simp only [Query.bind, Query.size, Query.check, Query.same, Query.byte, Query.arg,
      Query.word, Query.pure, Bind.bind, Pure.pure, Except.bind] at hRead
    split at hRead
    · cases hRead
    · split at hRead
      · cases hRead
      · split at hRead
        · cases hRead
        · split at hRead
          · cases hRead
          · split at hRead
            · cases hRead
            · split at hRead
              · cases hRead
              · exact (Except.ok.inj hRead).symm
  have hResEq : res = (rd.mktIns + rd.amount, rd.totIns + rd.amount, rd.vaultBal + rd.amount) := by
    unfold VerifiedCpiHandler2.toCpiUpdate2 Percolator.Core.Impl.depositInsuranceHandler at hC
    dsimp only at hC
    simp only [Scalar.require, Scalar.add, Scalar.bind, Scalar.pure, Bind.bind, Pure.pure,
      Except.bind] at hC
    by_cases h1 : rd.amount > 0
    · simp only [decide_eq_true h1, ↓reduceIte] at hC
      by_cases h2 : rd.mktIns.toNat + rd.amount.toNat < 2 ^ 64
      · simp only [h2, ↓reduceIte] at hC
        by_cases h3 : rd.totIns.toNat + rd.amount.toNat < 2 ^ 64
        · simp only [h3, ↓reduceIte] at hC
          by_cases h4 : rd.vaultBal.toNat + rd.amount.toNat < 2 ^ 64
          · simp only [h4, ↓reduceIte] at hC
            exact (Except.ok.inj hC).symm
          · simp only [h4, ↓reduceIte] at hC
            cases hC
        · simp only [h3, ↓reduceIte] at hC
          cases hC
      · simp only [h2, ↓reduceIte] at hC
        cases hC
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at hC
      cases hC
  exact ⟨hRdEq, hResEq⟩

/-- Real compiled `Percolator.Core.dispatch` runner (kept strictly in cross-program `Proofs/`). -/
abbrev runCoreStd (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Chain :=
  executeChainTxn c corePid Percolator.Core.dispatch ms sg ix

abbrev coreStdOk (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix corePid))

/-- Real `Percolator.Core.dispatch` Op 8 (`DepositInsurance`) + real SPL Token v1 settlement on
    `cpiDepositZeroChain`, mutating `mkt`, `dex`, `srcTok`, and `vault`. -/
theorem depCore_settled :
    coreStdOk cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey] (coreDepositIx 5_000) = true ∧
    ∃ m' d' src' v',
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insMktKey = some m' ∧
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insDexKey = some d' ∧
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insUserTokKey = some src' ∧
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insVaultKey = some v' ∧
      (Market.readBytes m'.data).insurance =
        (Market.readBytes (cpiDepositZeroChain.acctOrEmpty insMktKey).data).insurance + 5_000 ∧
      (Dex.readBytes d'.data).totalInsurance =
        (Dex.readBytes (cpiDepositZeroChain.acctOrEmpty insDexKey).data).totalInsurance + 5_000 ∧
      (Dex.readBytes d'.data).vaultBalance =
        (Dex.readBytes (cpiDepositZeroChain.acctOrEmpty insDexKey).data).vaultBalance + 5_000 ∧
      src'.splAmount = (cpiDepositZeroChain.acctOrEmpty insUserTokKey).splAmount - 5_000 ∧
      v'.splAmount = (cpiDepositZeroChain.acctOrEmpty insVaultKey).splAmount + 5_000 := by
  obtain ⟨tCore, hCoreRun⟩ := depCore_dispatch_ok
  have hCoreOk : coreStdOk cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
      (coreDepositIx 5_000) = true := by
    unfold coreStdOk LeanSVM.Verify.HandlerContract.Contract.succeeded
    rw [hCoreRun]
  have hCoreRunEq : runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
      (coreDepositIx 5_000) = commitTx cpiDepositZeroChain depCoreMs [insOwnerKey] tCore := by
    unfold runCoreStd executeChainTxn
    dsimp only
    rw [hCoreRun]
  obtain ⟨hLen, rd, res, fs₁, fs₂, d', m', _, hEval, _, _, _, _, hd', hdRead, hm', hmRead, hSpl⟩ :=
    Percolator.Core.Proofs.depositInsurance_handler_refines_dispatch depCore_localSetup
      depCore_vaultLive (by decide) (by decide) (by decide) hCoreRun
  have hK0 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).key 0 = insDexKey := qinputs_key_eq 0 rfl
  have hK1 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).key 1 = insMktKey := qinputs_key_eq 1 rfl
  have hK3 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).key 3 = insUserTokKey := qinputs_key_eq 3 rfl
  have hK5 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).key 5 = insVaultKey := qinputs_key_eq 5 rfl
  have hK6 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).key 6 = splTokenProgId := qinputs_key_eq 6 rfl
  have hA3 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).acct 3 = cpiDepositZeroChain.acctOrEmpty insUserTokKey :=
    qinputs_acct_eq 3 rfl
  have hA5 : (Query.inputs cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000)
      insCoreProgKey (prefixIndex 7 hLen)).acct 5 = cpiDepositZeroChain.acctOrEmpty insVaultKey :=
    qinputs_acct_eq 5 rfl
  obtain ⟨_, ⟨src', hsrc', _, hSrcBal⟩, ⟨v', hv', _, hVBal⟩, _⟩ := hSpl hK6
  rw [hK0] at hd'
  rw [hK1] at hm'
  rw [hK3] at hsrc'
  rw [hK5] at hv'
  rw [hA3] at hSrcBal
  rw [hA5] at hVBal
  obtain ⟨hRdEq, hResEq⟩ := depCore_eval_extract hEval
  have hIx1 : byteArrayReadU64 (coreDepositIx 5_000) 1 = 5_000 := by decide +kernel
  have hAmt : rd.amount = 5_000 := (congrArg Percolator.Core.Impl.DepositInsuranceRead.amount hRdEq).trans hIx1
  have hMktIns : rd.mktIns = (Market.readBytes (cpiDepositZeroChain.acctOrEmpty insMktKey).data).insurance :=
    congrArg Percolator.Core.Impl.DepositInsuranceRead.mktIns hRdEq
  have hTotIns : rd.totIns = (Dex.readBytes (cpiDepositZeroChain.acctOrEmpty insDexKey).data).totalInsurance :=
    congrArg Percolator.Core.Impl.DepositInsuranceRead.totIns hRdEq
  have hVBal0 : rd.vaultBal = (Dex.readBytes (cpiDepositZeroChain.acctOrEmpty insDexKey).data).vaultBalance :=
    congrArg Percolator.Core.Impl.DepositInsuranceRead.vaultBal hRdEq
  refine ⟨hCoreOk, m', d', src', v',
    hCoreRunEq.symm ▸ hm', hCoreRunEq.symm ▸ hd', hCoreRunEq.symm ▸ hsrc', hCoreRunEq.symm ▸ hv',
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmRead, hResEq, hMktIns, hAmt]
  · rw [hdRead, hResEq, hTotIns, hAmt]
  · rw [hdRead, hResEq, hVBal0, hAmt]
  · rw [hSrcBal, hAmt]
  · rw [hVBal, hAmt]

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
