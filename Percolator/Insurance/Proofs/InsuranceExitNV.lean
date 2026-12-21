/-
  Percolator.Insurance.Proofs.InsuranceExitNV
  Concrete outer-existential (`∃`) non-vacuity witnesses directly matching the exact `insCpiOk` +
  `CoreAccepts` + `CpiNoForgePid` premises of `Percolator.Insurance.Audit.InsuranceCpi`:
  - `withdraw_cash_only_and_bounds_nv : WithdrawCashOnlyAndBoundsNV`
  - `withdraw_rejects_invalid_call_nv : WithdrawRejectsInvalidCallNV`
  - `withdraw_live_nv : WithdrawLiveNV`
  - `delayed_exit_live_nv : DelayedExitLiveNV`
  - `share_ledger_genesis_nv : ShareLedgerGenesisNV`
  - `owner_only_receipt_frame_nv : OwnerOnlyReceiptFrameNV`
-/
import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceOp0NV
import Percolator.Insurance.Proofs.InsuranceExitFwd
import Percolator.Insurance.Proofs.InsuranceDelayedExitFwd
import Percolator.Insurance.Proofs.InsuranceShareLedger
import Percolator.Insurance.Proofs.InsuranceOwnerFrame

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit Percolator.Insurance.Abi

/-! ### Generic `withdrawCoreCheckCpi` Premise Lemmas -/

private theorem memEq32Across_refl (mem : UInt64 → UInt8) (p : Ptr) :
    memEq32Across mem mem p p = true := by
  unfold memEq32Across
  simp

private theorem cpiCommittedWritebackOk_refl (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiCommittedWritebackOk mem mem inv = true := by
  unfold cpiCommittedWritebackOk
  dsimp only
  simp only [beq_self_eq_true, Bool.true_and]
  rw [List.all_eq_true]
  intro info _
  rw [memEq32Across_refl]
  simp

private theorem cpiTotalDataIncrease_refl (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (infos : List CpiAccountInfo)
    (hLen : ∀ info ∈ infos, memReadU64 mem (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease mem mem inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiTotalDataIncrease
    have h1 := hLen info List.mem_cons_self
    have hRest := ih (fun x hx => hLen x (List.mem_cons_of_mem _ hx))
    rw [hRest, h1]
    have hNotGt : ¬ (info.dataLen > info.dataLen) := Nat.lt_irrefl _
    simp [hNotGt]

/-- `withdrawCoreCheckCpi core op pay` inhabits `CoreAccepts core op pay`. -/
theorem withdrawCoreCheckCpi_coreAccepts (core : Pubkey) (op : UInt8) (pay : UInt64) :
    CoreAccepts core op pay (withdrawCoreCheckCpi core op pay) := by
  intro mem inv hProg hLen hOp hAmt hInf hMet _ hDL hSelf
  have hCond : (memReadPubkey mem inv.progKeyPtr == core && inv.dataLen == 9 &&
      mem inv.dataPtr == op && memReadU64 mem (inv.dataPtr + 1) == pay &&
      inv.infos.length == 7 && inv.metasLen == 7) = true := by
    simp [hProg, hLen, hOp, hAmt, hInf, hMet]
  have hRes : withdrawCoreCheckCpi core op pay mem inv = (0, mem) := by
    unfold withdrawCoreCheckCpi
    rw [ite_eq_left hCond]
  dsimp only
  rw [hRes]
  refine ⟨rfl, hDL, cpiCommittedWritebackOk_refl mem inv, ?_⟩
  have hInc0 : cpiTotalDataIncrease mem mem inv (cpiActiveInfos mem inv) = 0 :=
    cpiTotalDataIncrease_refl mem inv (cpiActiveInfos mem inv)
      (fun info hm => hSelf info (cpiActiveInfos_mem hm))
  rw [hInc0]
  decide

/-- `withdrawCoreCheckCpi` never modifies memory, hence trivially satisfies `CpiNoForgePid`. -/
theorem withdrawCoreCheckCpi_noForge (pid core : Pubkey) (op : UInt8) (pay : UInt64) :
    CpiNoForgePid pid (withdrawCoreCheckCpi core op pay) := by
  intro mem inv info _ hNe
  unfold withdrawCoreCheckCpi
  split
  · exact hNe
  · exact hNe

/-! ### Shared Fixture Lookups & `LocalTxSetup` / `InsLive` -/

private theorem mkInsChain_mem' {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (h : (mkInsChain slot accts).accts k = some a) : a ∈ accts := by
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

private theorem mkInsChain_key_eq {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (h : (mkInsChain slot accts).accts k = some a) : k = a.key := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hBeq := List.find?_some hFind
  have hK : ek = a.key := congrArg ChainAcct.key hEq
  exact (beq_iff_eq.mp hBeq).symm.trans hK

private theorem wd_pool_acct : cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey =
    mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl
private theorem wd_rec_acct : cpiWithdrawFrontedChain.acctOrEmpty insReceiptKey =
    mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl
private theorem wd_dex_acct : cpiWithdrawFrontedChain.acctOrEmpty insDexKey =
    mkCpiDexAcct 10_000 10_000 := rfl
private theorem wd_mkt_acct : cpiWithdrawFrontedChain.acctOrEmpty insMktKey =
    mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000 := rfl
private theorem wd_dest_acct : cpiWithdrawFrontedChain.acctOrEmpty insUserTokKey =
    mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl
private theorem wd_vault_acct : cpiWithdrawFrontedChain.acctOrEmpty insVaultKey =
    mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

private theorem insCpiOk_congr {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi1 cpi2 : VerifyCpiHandler} (h : cpi1 = cpi2) :
    insCpiOk c pid ms sg ix cpi1 = insCpiOk c pid ms sg ix cpi2 := h ▸ rfl

private theorem runInsCpi_accts_congr {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi1 cpi2 : VerifyCpiHandler} (h : cpi1 = cpi2) :
    (runInsCpi c pid ms sg ix cpi1).accts = (runInsCpi c pid ms sg ix cpi2).accts := h ▸ rfl

private theorem wdFixture_setup (sg : List Pubkey) :
    LocalTxSetup cpiWithdrawFrontedChain
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
      sg (withdrawIx 500) insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

private theorem wdFixture_live :
    InsLive cpiWithdrawFrontedChain
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey) := by
  intro k _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
    mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]

private theorem wdFixture_poolBound :
    PoolBound cpiWithdrawFrontedChain insPid insInstantPoolKey insCoreProgKey
      insDexKey insMktKey insMintKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wd_pool_acct]
    rfl
  · rw [wd_pool_acct]
    simp only [mkCpiPoolAcct, size_patchFieldList]
    decide
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel

private theorem wdFixture_recBound :
    RecBound cpiWithdrawFrontedChain insPid insReceiptKey insInstantPoolKey insOwnerKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wd_rec_acct]
    rfl
  · rw [wd_rec_acct]
    simp only [mkCpiReceiptAcct, size_patchFieldList]
  · rw [wd_rec_acct]
    decide +kernel
  · rw [wd_rec_acct]
    decide +kernel
  · rw [wd_rec_acct]
    decide +kernel

private theorem wdFixture_payout :
    insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500 = 2_500 := by
  unfold insWithdrawPayout insWithdrawCash
  rw [wd_pool_acct, wd_rec_acct, wd_mkt_acct]
  decide +kernel

private theorem wdFixture_op :
    poolWithdrawOp (InsPoolView.readBytes
      (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind = IxOp.withdrawInsurance := by
  rw [wd_pool_acct]
  decide +kernel

private theorem wdFixture_pda :
    pdaDerive (insPoolSeedBytes
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind
      insMktKey
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).cooldown
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).delay
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).bump)
      (pubkeyToBytes insPid) = pubkeyToBytes insInstantPoolKey := by
  rw [wd_pool_acct]
  decide +kernel

private theorem insInstantPoolKey_offCurve : ConcreteIsOffCurvePda insInstantPoolKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

private theorem insPoolKey_offCurve : ConcreteIsOffCurvePda insPoolKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

private theorem wdFixture_live_pass :
    insCpiOk cpiWithdrawFrontedChain insPid
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
      [insOwnerKey] (withdrawIx 500)
      (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500) = true ∧
    ∃ p' r',
      (runInsCpi cpiWithdrawFrontedChain insPid
        (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
          insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
        [insOwnerKey] (withdrawIx 500)
        (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)).accts
        insInstantPoolKey = some p' ∧
      (runInsCpi cpiWithdrawFrontedChain insPid
        (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
          insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
        [insOwnerKey] (withdrawIx 500)
        (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)).accts
        insReceiptKey = some r' ∧
      InsPoolView.readBytes p'.data =
        withdrawnPool 500 (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data) ∧
      InsReceiptView.readBytes r'.data =
        withdrawnReceipt (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data) 500
          (InsReceiptView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insReceiptKey).data) := by
  refine withdraw_live cpiWithdrawFrontedChain insPid insInstantPoolKey insReceiptKey insOwnerKey
    insDexKey insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey 500
    (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)
    (wdFixture_setup [insOwnerKey]) wdFixture_live wdFixture_poolBound wdFixture_recBound
    (by decide)
    (by
      rw [wd_rec_acct]
      decide +kernel)
    (by
      rw [wd_rec_acct, wd_pool_acct]
      decide +kernel)
    (fun h => absurd h (by
      rw [wd_pool_acct]
      decide +kernel))
    (fun h => absurd h (by
      rw [wd_pool_acct]
      decide +kernel))
    (fun _ => ⟨Or.inl rfl,
      ⟨by
        rw [wd_dex_acct]
        rfl,
       by
        rw [wd_mkt_acct]
        rfl,
       by
        rw [wd_dest_acct]
        rfl,
       by
        rw [wd_vault_acct]
        rfl⟩,
      wdFixture_pda, insInstantPoolKey_offCurve, ?_⟩)
  rw [wdFixture_op, wdFixture_payout]
  exact withdrawCoreCheckCpi_coreAccepts insCoreProgKey IxOp.withdrawInsurance 2_500

/-! ### 1. `WithdrawCashOnlyAndBoundsNV`, `WithdrawRejectsInvalidCallNV`, `WithdrawLiveNV` -/

theorem withdraw_cash_only_and_bounds_nv : WithdrawCashOnlyAndBoundsNV := by
  obtain ⟨hOk, p', r', hP', hR', hPRd, hRRd⟩ := wdFixture_live_pass
  have hCpi : withdrawCoreCheckCpi insCoreProgKey
      (poolWithdrawOp (InsPoolView.readBytes
        (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind)
      (insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500) =
      withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500 := by
    rw [wdFixture_op, wdFixture_payout]
  refine ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500, p', r',
    wdFixture_setup [insOwnerKey], wdFixture_live, by decide, by decide, by decide,
    by
      rw [wdFixture_payout]
      decide,
    by
      rw [wd_mkt_acct]
      decide +kernel,
    (insCpiOk_congr hCpi).trans hOk,
    (congrFun (runInsCpi_accts_congr hCpi) insInstantPoolKey).trans hP',
    (congrFun (runInsCpi_accts_congr hCpi) insReceiptKey).trans hR',
    hPRd, hRRd⟩

theorem withdraw_rejects_invalid_call_nv : WithdrawRejectsInvalidCallNV := by
  let cpi := withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500
  have hCpi : withdrawCoreCheckCpi insCoreProgKey
      (poolWithdrawOp (InsPoolView.readBytes
        (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind)
      (insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500) =
      cpi := by
    rw [wdFixture_op, wdFixture_payout]
  have hRej := withdraw_rejects_invalid_call cpiWithdrawFrontedChain insPid
    ⟨insInstantPoolKey, true⟩ ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩ ⟨insDexKey, true⟩
    ⟨insMktKey, true⟩ ⟨insUserTokKey, true⟩ ⟨insMintKey, false⟩ ⟨insVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨insCoreProgKey, false⟩ [] [] (withdrawIx 500) cpi
    (wdFixture_setup []) (by decide) (by decide) (Or.inl (by simp))
  have hOk := wdFixture_live_pass.1
  refine ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500,
    wdFixture_setup [], wdFixture_setup [insOwnerKey], by decide, by decide, by decide,
    by
      rw [wdFixture_payout]
      decide,
    (insCpiOk_congr hCpi).trans hRej.1,
    (runInsCpi_accts_congr hCpi).trans hRej.2,
    (insCpiOk_congr hCpi).trans hOk⟩

theorem withdraw_live_nv : WithdrawLiveNV := by
  obtain ⟨hOk, p', r', hP', hR', hPRd, hRRd⟩ := wdFixture_live_pass
  refine ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500,
    withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500, p', r',
    wdFixture_setup [insOwnerKey], wdFixture_live, wdFixture_poolBound, wdFixture_recBound,
    by
      rw [wd_pool_acct]
      decide +kernel,
    by
      rw [wd_mkt_acct]
      decide +kernel,
    by decide,
    by
      rw [wdFixture_payout]
      decide,
    ?_, hOk, hP', hR', hPRd, hRRd⟩
  rw [wdFixture_op, wdFixture_payout]
  exact withdrawCoreCheckCpi_coreAccepts insCoreProgKey IxOp.withdrawInsurance 2_500

/-! ### 2. `DelayedExitLiveNV` (`Op 4 RequestWithdraw` → Tick Clock → Paying `Op 2 Withdraw`) -/

private def cpiDelayedAccts : List ChainAcct :=
  [ mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId
  , mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0
  , mkSysAcct insOwnerKey 500_000
  , mkCpiDexAcct 10_000 10_000
  , mkCpiMktAcct insPoolKey insMktId 10_000 2_000
  , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
  , mkSplMintAcct insMintKey 6
  , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
  , mkSplProgAcct
  , mkCoreProgAcct ]

private def cpiDelayedChain : Chain := mkInsChain 80 cpiDelayedAccts

private theorem del_pool_some : cpiDelayedChain.accts insPoolKey =
    some (mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId) := rfl
private theorem del_rec_some : cpiDelayedChain.accts insReceiptKey =
    some (mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0) := rfl
private theorem del_pool_acct : cpiDelayedChain.acctOrEmpty insPoolKey =
    mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId := rfl
private theorem del_rec_acct : cpiDelayedChain.acctOrEmpty insReceiptKey =
    mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl
private theorem del_dex_acct : cpiDelayedChain.acctOrEmpty insDexKey =
    mkCpiDexAcct 10_000 10_000 := rfl
private theorem del_mkt_acct : cpiDelayedChain.acctOrEmpty insMktKey =
    mkCpiMktAcct insPoolKey insMktId 10_000 2_000 := rfl
private theorem del_dest_acct : cpiDelayedChain.acctOrEmpty insUserTokKey =
    mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl
private theorem del_vault_acct : cpiDelayedChain.acctOrEmpty insVaultKey =
    mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

private theorem delayed_setup (ms : List TxAccMeta) (ix : ByteArray)
    (hMsLen : ms.length ≤ 10) (hIxLen : ix.size ≤ 64) (hNd : (ms.map TxAccMeta.key).Nodup) :
    LocalTxSetup cpiDelayedChain ms [insOwnerKey] ix insPid := by
  refine LocalTxSetup.ofLookups ?_ (Nat.le_trans hMsLen (by decide))
    (Nat.le_trans hIxLen (by decide)) hNd
  intro m _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiDelayedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

private theorem delayed_live (ms : List TxAccMeta) : InsLive cpiDelayedChain ms := by
  intro k _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiDelayedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
    mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]

private theorem del_poolBound :
    PoolBound cpiDelayedChain insPid insPoolKey insCoreProgKey insDexKey insMktKey insMintKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [del_pool_acct]
    rfl
  · rw [del_pool_acct]
    simp only [mkCpiPoolAcct, size_patchFieldList]
    decide
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel

private theorem del_recBound :
    RecBound cpiDelayedChain insPid insReceiptKey insPoolKey insOwnerKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [del_rec_acct]
    rfl
  · rw [del_rec_acct]
    simp only [mkCpiReceiptAcct, size_patchFieldList]
  · rw [del_rec_acct]
    decide +kernel
  · rw [del_rec_acct]
    decide +kernel
  · rw [del_rec_acct]
    decide +kernel

private theorem del_pda :
    pdaDerive (insPoolSeedBytes
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).kind
      insMktKey
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).cooldown
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).delay
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).bump)
      (pubkeyToBytes insPid) = pubkeyToBytes insPoolKey := by
  rw [del_pool_acct]
  decide +kernel

private theorem acctOrEmpty_of_accts_eq {c1 c2 : Chain} {k : Pubkey}
    (h : c1.accts k = c2.accts k) : c1.acctOrEmpty k = c2.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [h]

private theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

private theorem del_pay2 :
    insWithdrawPayout
      { runIns cpiDelayedChain insPid
          (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey)
          [insOwnerKey] (requestWithdrawIx 500) with slot := 180 }
      insPoolKey insReceiptKey insMktKey 500 = 2_500 := by
  let reqMs := requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey
  let reqIx := requestWithdrawIx 500
  let c2 := { runIns cpiDelayedChain insPid reqMs [insOwnerKey] reqIx with slot := 180 }
  have hSReq : LocalTxSetup cpiDelayedChain reqMs [insOwnerKey] reqIx insPid :=
    delayed_setup reqMs reqIx (by decide) (by decide) (by decide)
  obtain ⟨_, ⟨recPost, hRecLk, hRecRd⟩, hOther⟩ :=
    requestWithdrawLocksQueueAndExitCap_proved.1 cpiDelayedChain insPid insPoolKey insReceiptKey
      insOwnerKey insMktKey 500
      (mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId)
      (mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0)
      hSReq (delayed_live reqMs) del_pool_some rfl
      (by
        simp only [mkCpiPoolAcct, size_patchFieldList]
        decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      del_rec_some rfl
      (by simp only [mkCpiReceiptAcct, size_patchFieldList])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel)
      (by
        unfold insPoolNav
        rw [del_pool_acct, del_mkt_acct]
        decide +kernel)
      (by decide +kernel)
  have hPoolEq : c2.acctOrEmpty insPoolKey = cpiDelayedChain.acctOrEmpty insPoolKey :=
    acctOrEmpty_of_accts_eq (hOther insPoolKey (by decide))
  have hMktEq : c2.acctOrEmpty insMktKey = cpiDelayedChain.acctOrEmpty insMktKey :=
    acctOrEmpty_of_accts_eq (hOther insMktKey (by decide))
  have hRecEq : c2.acctOrEmpty insReceiptKey = recPost :=
    acctOrEmpty_of_some hRecLk
  change insWithdrawPayout c2 insPoolKey insReceiptKey insMktKey 500 = 2_500
  unfold insWithdrawPayout insWithdrawCash
  rw [hPoolEq, hMktEq, hRecEq, hRecRd]
  unfold requestedReceipt insPoolNav
  rw [del_pool_acct, del_mkt_acct]
  decide +kernel

private theorem delayed_exit_live_nv_of
    (c : Chain) (pid pool receipt owner dex mkt dest mint vault core : Pubkey)
    (reqShares slot2 : UInt64) (cpi : VerifyCpiHandler)
    (hSReq : LocalTxSetup c (requestWithdrawMetas pool receipt owner mkt) [owner]
      (requestWithdrawIx reqShares) pid)
    (hLReq : InsLive c (requestWithdrawMetas pool receipt owner mkt))
    (hSWd : LocalTxSetup c
      (withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core)
      [owner] (withdrawIx reqShares) pid)
    (hLWd : InsLive c
      (withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core))
    (hPB : PoolBound c pid pool core dex mkt mint)
    (hRB : RecBound c pid receipt pool owner)
    (hDelPos : 0 < (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay)
    (hPend0 : (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).pending = 0)
    (hReqPos : 0 < reqShares)
    (hReqLe : reqShares ≤ (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares)
    (hShLe : (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares ≤
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares)
    (hCapFit : floorMulDivNat reqShares.toNat (insPoolNav c pool mkt).toNat
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares.toNat < 2 ^ 64)
    (hSlotFit : c.slot.toNat + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay.toNat < 2 ^ 64)
    (hSlot2Ge : c.slot + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay ≤ slot2)
    (hCd : 0 < (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown →
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).depositSlot.toNat +
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown.toNat ≤ slot2.toNat)
    (hPayPos : 0 < insWithdrawPayout
      { runIns c pid (requestWithdrawMetas pool receipt owner mkt) [owner]
          (requestWithdrawIx reqShares) with slot := slot2 }
      pool receipt mkt reqShares)
    (hNonExec : NonExec4 c dex mkt dest vault)
    (hPda : pdaDerive (insPoolSeedBytes
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind mkt
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).bump)
      (pubkeyToBytes pid) = pubkeyToBytes pool)
    (hOff : ConcreteIsOffCurvePda pool)
    (hCoreAcc : CoreAccepts core
      (poolWithdrawOp (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind)
      (insWithdrawPayout
        { runIns c pid (requestWithdrawMetas pool receipt owner mkt) [owner]
            (requestWithdrawIx reqShares) with slot := slot2 }
        pool receipt mkt reqShares) cpi) :
    DelayedExitLiveNV := by
  obtain ⟨hReqOk, hWdOk, p', r', hP', hR', hPRd, hRRd⟩ :=
    delayed_exit_live c pid pool receipt owner dex mkt dest mint vault splTokenProgId core
      reqShares slot2 cpi hSReq hLReq hSWd hLWd hPB hRB hDelPos hPend0 hReqPos hReqLe hShLe
      hCapFit hSlotFit hSlot2Ge hCd (fun _ => ⟨Or.inl rfl, hNonExec, hPda, hOff, hCoreAcc⟩)
  exact ⟨c, pid, pool, receipt, owner, dex, mkt, dest, mint, vault, core, reqShares, slot2,
    cpi, p', r', hSReq, hLReq, hSWd, hLWd, hDelPos, hPend0, hReqPos, hSlot2Ge, hPayPos,
    hCoreAcc, hReqOk, hWdOk, hP', hR', hPRd, hRRd⟩

theorem delayed_exit_live_nv : DelayedExitLiveNV := by
  have hOp : poolWithdrawOp (InsPoolView.readBytes
      (cpiDelayedChain.acctOrEmpty insPoolKey).data).kind = IxOp.withdrawInsurance := by
    rw [del_pool_acct]
    decide +kernel
  refine delayed_exit_live_nv_of cpiDelayedChain insPid insPoolKey insReceiptKey insOwnerKey
    insDexKey insMktKey insUserTokKey insMintKey insVaultKey insCoreProgKey 500 180
    (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)
    (delayed_setup _ _ (by decide) (by decide) (by decide))
    (delayed_live _)
    (delayed_setup _ _ (by decide) (by decide) (by decide))
    (delayed_live _)
    del_poolBound del_recBound
    (by
      rw [del_pool_acct]
      decide +kernel)
    (by
      rw [del_rec_acct]
      decide +kernel)
    (by decide)
    (by
      rw [del_rec_acct]
      decide +kernel)
    (by
      rw [del_rec_acct, del_pool_acct]
      decide +kernel)
    (by
      unfold insPoolNav
      rw [del_pool_acct, del_mkt_acct]
      decide +kernel)
    (by
      rw [del_pool_acct]
      decide +kernel)
    (by
      rw [del_pool_acct]
      decide +kernel)
    (fun _ => by
      rw [del_rec_acct, del_pool_acct]
      decide +kernel)
    (by
      rw [del_pay2]
      decide)
    ⟨by
      rw [del_dex_acct]
      rfl,
     by
      rw [del_mkt_acct]
      rfl,
     by
      rw [del_dest_acct]
      rfl,
     by
      rw [del_vault_acct]
      rfl⟩
    del_pda insPoolKey_offCurve ?_
  rw [hOp, del_pay2]
  exact withdrawCoreCheckCpi_coreAccepts insCoreProgKey IxOp.withdrawInsurance 2_500

/-! ### 3. `ShareLedgerGenesisNV` & `OwnerOnlyReceiptFrameNV` -/

private theorem wdFixture_coreDist : CoreDistinctFromPid cpiWithdrawFrontedChain insPid := by
  intro k a ha hOwn hSz hMag
  have hMem := mkInsChain_mem' ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact absurd hMag (by decide +kernel)
  all_goals exact absurd hOwn (by decide)

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {signers sRev : List Pubkey} :
    ∀ {ms : List TxAccMeta}, (∀ m ∈ ms, c1.accts m.key = c2.accts m.key) →
      txAccSpecsAux c1 allMetas signers sRev ms = txAccSpecsAux c2 allMetas signers sRev ms
  | [], _ => rfl
  | m :: rest, h => by
    unfold txAccSpecsAux
    have hA : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key :=
      acctOrEmpty_of_accts_eq (h m List.mem_cons_self)
    rw [hA, txAccSpecsAux_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem readAccsMem_congr {c1 c2 : Chain} :
    ∀ (rel : Nat) (pairs : List (TxAccMeta × SerializedAccSpec)),
      (∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) →
      readAccsMem c1 rel pairs = readAccsMem c2 rel pairs
  | _, [], _ => rfl
  | rel, (m, spec) :: rest, h => by
    unfold readAccsMem
    have hA : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key :=
      acctOrEmpty_of_accts_eq (h (m, spec) List.mem_cons_self)
    rw [hA, readAccsMem_congr _ rest (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem serializeTx_congr_mkInsChain {slot : UInt64} {l1 l2 : List ChainAcct}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : ∀ m ∈ ms, (mkInsChain slot l1).accts m.key = (mkInsChain slot l2).accts m.key) :
    serializeTx (mkInsChain slot l1) ms sg ix pid =
      serializeTx (mkInsChain slot l2) ms sg ix pid := by
  have hSp : txAccSpecs (mkInsChain slot l1) ms sg = txAccSpecs (mkInsChain slot l2) ms sg :=
    txAccSpecsAux_congr h
  have hMem : serializeMem (mkInsChain slot l1) ms sg ix pid =
      serializeMem (mkInsChain slot l2) ms sg ix pid := by
    funext addr
    unfold serializeMem
    dsimp only
    rw [hSp]
    have hRead : ∀ r, readAccsMem (mkInsChain slot l1) r (ms.zip (txAccSpecs (mkInsChain slot l2) ms sg)) =
        readAccsMem (mkInsChain slot l2) r (ms.zip (txAccSpecs (mkInsChain slot l2) ms sg)) :=
      fun r => readAccsMem_congr r _ (fun p hp => h p.1 (List.of_mem_zip hp).1)
    simp only [hRead]
  unfold serializeTx
  rw [hMem, hSp]
  rfl

private def existingPoolAcct : ChainAcct :=
  mkCpiPoolAcct insInstantPoolKey insInstantBump 0 0 0 insMktId

private def initPoolWithExistingAccts : List ChainAcct :=
  initPoolPreFundedAccts ++ [existingPoolAcct]

private def initPoolWithExistingChain : Chain :=
  mkInsChain 10 initPoolWithExistingAccts

theorem share_ledger_genesis_nv : ShareLedgerGenesisNV := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Concrete `Op 0 InitPool` Genesis establishing `ShareLedgerInv c' pid pool []`
    let c := mkInsChain 10 initPoolPreFundedAccts
    let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
    let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
    have hS : LocalTxSetup c ms [insPayerKey] ix insPid := by
      refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
      intro m _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    have hL : InsLive c ms := by
      intro k _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    have hNoRec : ∀ k, isInsReceipt c insPid insPoolKey k = false := by
      intro k
      unfold isInsReceipt
      cases hLk : c.accts k with
      | none => rfl
      | some a =>
        have hMem := mkInsChain_mem' hLk
        simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact Or.inl (Or.inl (Or.inl (by decide)))
    obtain ⟨pool, rest, hMsEq, hGen⟩ :=
      share_ledger_genesis.1 c insPid ms [insPayerKey] ix hS hL
        (by decide) (by decide) (by decide) initPool_genesis_ok
    have hPoolEq : pool.key = insPoolKey := by
      have := congrArg (fun l => l[0]?.map TxAccMeta.key) hMsEq
      simpa [ms, initPoolMetas] using this.symm
    have hNoRec' : ∀ k, isInsReceipt c insPid pool.key k = false := by
      rw [hPoolEq]
      exact hNoRec
    exact ⟨c, insPid, ms, [insPayerKey], ix, pool, rest,
      hS, hL, by decide, by decide, by decide, initPool_genesis_ok, hMsEq, hNoRec', hGen hNoRec'⟩
  · -- Part 2: Concrete `Op 0 InitPool` preservation (`cpi = defaultCpiHandler`, initializing a 2nd pool)
    let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
    let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
    have hS : LocalTxSetup initPoolWithExistingChain ms [insPayerKey] ix insPid := by
      refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
      intro m _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · simp only [existingPoolAcct, mkCpiPoolAcct, size_patchFieldList]
        decide
    have hL : InsLive initPoolWithExistingChain ms := by
      intro k _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [mkSysAcct, mkInsMktAcct, mkInsDexAcct, mkMintAcct, mkCoreProgAcct,
        mkSysProgAcct, existingPoolAcct, mkCpiPoolAcct, insPoolRent]
    have hCD : CoreDistinctFromPid initPoolWithExistingChain insPid := by
      intro k a ha hOwn hSz hMag
      have hMem := mkInsChain_mem' ha
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · decide +kernel
    have hSerEq : serializeTx initPoolWithExistingChain ms [insPayerKey] ix insPid =
        serializeTx (mkInsChain 10 initPoolPreFundedAccts) ms [insPayerKey] ix insPid := by
      refine serializeTx_congr_mkInsChain fun m hm => ?_
      simp only [ms, initPoolMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    have hOk0 : insCpiOk initPoolWithExistingChain insPid ms [insPayerKey] ix defaultCpiHandler = true := by
      have hEq : serializeTxWithCpi initPoolWithExistingChain ms [insPayerKey] ix insPid defaultCpiHandler =
          serializeTx (mkInsChain 10 initPoolPreFundedAccts) ms [insPayerKey] ix insPid := by
        unfold serializeTxWithCpi
        rw [hSerEq]
        rfl
      unfold insCpiOk
      rw [hEq]
      exact initPool_genesis_ok
    have hPoolPre : ∃ p, initPoolWithExistingChain.accts insInstantPoolKey = some p ∧
        p.owner = insPid ∧ InsPoolOff.size.toNat ≤ p.data.size ∧
        (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL := by
      refine ⟨existingPoolAcct, rfl, rfl, ?_, by decide +kernel⟩
      simp only [existingPoolAcct, mkCpiPoolAcct, size_patchFieldList]
      decide
    have hInvPre : ShareLedgerInv initPoolWithExistingChain insPid insInstantPoolKey [] := by
      refine ⟨List.nodup_nil, ?_, Nat.zero_le _⟩
      intro k hR
      obtain ⟨a, hLk, hOwn, _, hMag, _⟩ := isInsReceipt_true_iff.mp hR
      have hMem := mkInsChain_mem' hLk
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hMag (by decide +kernel)
    obtain ⟨keys', hInvPost⟩ :=
      share_ledger_genesis.2 initPoolWithExistingChain insPid insInstantPoolKey []
        ms [insPayerKey] ix defaultCpiHandler hS hL (by decide) hCD
        (fun _ hNe => absurd (by decide) hNe) (fun _ _ => rfl) hPoolPre hInvPre
    exact ⟨initPoolWithExistingChain, insPid, insInstantPoolKey, [], keys',
      ms, [insPayerKey], ix, hS, hL, by decide, hCD, by decide, by decide, hOk0, hInvPre, hInvPost⟩
  · -- Part 3: Concrete passing `Op 2 Withdraw` preserving `ShareLedgerInv` under `CpiNoForgePid`
    let cpi := withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500
    have hInvPre : ShareLedgerInv cpiWithdrawFrontedChain insPid insInstantPoolKey [insReceiptKey] := by
      refine ⟨by decide, ?_, ?_⟩
      · intro k hR
        obtain ⟨a, hLk, hOwn, hSz, hMag, _⟩ := isInsReceipt_true_iff.mp hR
        have hMem := mkInsChain_mem' hLk
        simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hMag (by decide +kernel)
        · have hEqK : k = insReceiptKey := mkInsChain_key_eq hLk
          exact hEqK ▸ List.mem_cons_self
        all_goals exact absurd hOwn (by decide)
      · unfold liveReceiptSum receiptSharesOf isInsReceipt
        dsimp only [List.foldl]
        have hRLk : cpiWithdrawFrontedChain.accts insReceiptKey =
            some (mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0) := rfl
        rw [hRLk, wd_rec_acct, wd_pool_acct]
        decide +kernel
    have hPoolPre : ∃ p, cpiWithdrawFrontedChain.accts insInstantPoolKey = some p ∧
        p.owner = insPid ∧ InsPoolOff.size.toNat ≤ p.data.size ∧
        (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL := by
      refine ⟨mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId, rfl, rfl, ?_, by decide +kernel⟩
      simp only [mkCpiPoolAcct, size_patchFieldList]
      decide
    let wdMs := withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
      insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey
    obtain ⟨keys', hInvPost⟩ :=
      share_ledger_genesis.2 cpiWithdrawFrontedChain insPid insInstantPoolKey [insReceiptKey]
        wdMs [insOwnerKey] (withdrawIx 500) cpi
        (wdFixture_setup [insOwnerKey]) wdFixture_live (by decide) wdFixture_coreDist
        (fun _ _ => withdrawCoreCheckCpi_noForge insPid insCoreProgKey IxOp.withdrawInsurance 2_500)
        (fun _ h0 => absurd h0 (by decide)) hPoolPre hInvPre
    exact ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, [insReceiptKey], keys',
      wdMs, [insOwnerKey], withdrawIx 500, cpi,
      wdFixture_setup [insOwnerKey], wdFixture_live, by decide, wdFixture_coreDist,
      by decide, by decide,
      withdrawCoreCheckCpi_noForge insPid insCoreProgKey IxOp.withdrawInsurance 2_500,
      wdFixture_live_pass.1, hInvPre, hInvPost⟩

private abbrev insReceipt2Key : Pubkey := ⟨49, 50, 51, 52⟩

private def cpiOtherReceiptAcct : ChainAcct :=
  ⟨insReceipt2Key, insPid, 1_500_000,
    patchFieldList InsRecOff.size.toNat
      [ (InsRecOff.magic.toNat, u32ToLeBytes MAGIC_INS_RECPT)
      , (InsRecOff.shares.toNat, u64ToLeBytes 500)
      , (InsRecOff.pool.toNat, pubkeyToBytes insInstantPoolKey)
      , (InsRecOff.owner.toNat, pubkeyToBytes insOtherKey)
      , (InsRecOff.lastDepositSlot.toNat, u64ToLeBytes 10)
      , (InsRecOff.startSlot.toNat, u64ToLeBytes 10)
      , (InsRecOff.minShares.toNat, u64ToLeBytes 500) ], false⟩

private def cpiFrameChain : Chain :=
  mkInsChain 80 (cpiLiquidityAccts 10_000 2_000 20_000 10_000 ++ [cpiOtherReceiptAcct])

private theorem fr_pool_acct : cpiFrameChain.acctOrEmpty insInstantPoolKey =
    mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl
private theorem fr_rec_acct : cpiFrameChain.acctOrEmpty insReceiptKey =
    mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl
private theorem fr_dex_acct : cpiFrameChain.acctOrEmpty insDexKey =
    mkCpiDexAcct 10_000 10_000 := rfl
private theorem fr_mkt_acct : cpiFrameChain.acctOrEmpty insMktKey =
    mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000 := rfl
private theorem fr_dest_acct : cpiFrameChain.acctOrEmpty insUserTokKey =
    mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl
private theorem fr_vault_acct : cpiFrameChain.acctOrEmpty insVaultKey =
    mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

theorem owner_only_receipt_frame_nv : OwnerOnlyReceiptFrameNV := by
  let cpi := withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500
  let wdMs := withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
    insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey
  have hS : LocalTxSetup cpiFrameChain wdMs [insOwnerKey] (withdrawIx 500) insPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m _ a ha
    have hMem := mkInsChain_mem' ha
    simp only [cpiLiquidityAccts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
        mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, cpiOtherReceiptAcct,
        size_patchFieldList]
      decide
  have hL : InsLive cpiFrameChain wdMs := by
    intro k _ a ha
    have hMem := mkInsChain_mem' ha
    simp only [cpiLiquidityAccts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, cpiOtherReceiptAcct, insPoolRent]
  have hCD : CoreDistinctFromPid cpiFrameChain insPid := by
    intro k a ha hOwn hSz hMag
    have hMem := mkInsChain_mem' ha
    simp only [cpiLiquidityAccts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · exact absurd hMag (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hMag (by decide +kernel)
  have hPB : PoolBound cpiFrameChain insPid insInstantPoolKey insCoreProgKey
      insDexKey insMktKey insMintKey := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fr_pool_acct]
      rfl
    · rw [fr_pool_acct]
      simp only [mkCpiPoolAcct, size_patchFieldList]
      decide
    · rw [fr_pool_acct]
      decide +kernel
    · rw [fr_pool_acct]
      decide +kernel
    · rw [fr_pool_acct]
      decide +kernel
    · rw [fr_pool_acct]
      decide +kernel
    · rw [fr_pool_acct]
      decide +kernel
  have hRB : RecBound cpiFrameChain insPid insReceiptKey insInstantPoolKey insOwnerKey := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fr_rec_acct]
      rfl
    · rw [fr_rec_acct]
      simp only [mkCpiReceiptAcct, size_patchFieldList]
    · rw [fr_rec_acct]
      decide +kernel
    · rw [fr_rec_acct]
      decide +kernel
    · rw [fr_rec_acct]
      decide +kernel
  have hPay : insWithdrawPayout cpiFrameChain insInstantPoolKey insReceiptKey insMktKey 500 = 2_500 := by
    unfold insWithdrawPayout insWithdrawCash
    rw [fr_pool_acct, fr_rec_acct, fr_mkt_acct]
    decide +kernel
  have hOp : poolWithdrawOp (InsPoolView.readBytes
      (cpiFrameChain.acctOrEmpty insInstantPoolKey).data).kind = IxOp.withdrawInsurance := by
    rw [fr_pool_acct]
    decide +kernel
  have hOk : insCpiOk cpiFrameChain insPid wdMs [insOwnerKey] (withdrawIx 500) cpi = true :=
    (withdraw_live cpiFrameChain insPid insInstantPoolKey insReceiptKey insOwnerKey
      insDexKey insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey 500
      cpi hS hL hPB hRB (by decide)
      (by
        rw [fr_rec_acct]
        decide +kernel)
      (by
        rw [fr_rec_acct, fr_pool_acct]
        decide +kernel)
      (fun h => absurd h (by
        rw [fr_pool_acct]
        decide +kernel))
      (fun h => absurd h (by
        rw [fr_pool_acct]
        decide +kernel))
      (fun _ => ⟨Or.inl rfl,
        ⟨by
          rw [fr_dex_acct]
          rfl,
         by
          rw [fr_mkt_acct]
          rfl,
         by
          rw [fr_dest_acct]
          rfl,
         by
          rw [fr_vault_acct]
          rfl⟩,
        by
          rw [fr_pool_acct]
          decide +kernel,
        insInstantPoolKey_offCurve, by
          rw [hOp, hPay]
          exact withdrawCoreCheckCpi_coreAccepts insCoreProgKey IxOp.withdrawInsurance 2_500⟩)).1
  have hRLk : cpiFrameChain.accts insReceipt2Key = some cpiOtherReceiptAcct := rfl
  have hROwn : cpiOtherReceiptAcct.owner = insPid := rfl
  have hRSz : cpiOtherReceiptAcct.data.size = InsRecOff.size.toNat := by
    simp only [cpiOtherReceiptAcct, size_patchFieldList]
  have hRMag : (InsReceiptView.readBytes cpiOtherReceiptAcct.data).magic = MAGIC_INS_RECPT := by
    decide +kernel
  have hRLam : cpiOtherReceiptAcct.lamports ≠ 0 := by decide
  have hNoSig : (InsReceiptView.readBytes cpiOtherReceiptAcct.data).owner ∉ [insOwnerKey] := by
    decide +kernel
  obtain ⟨rec', hPostLk, hPostOwn, hPostData⟩ :=
    owner_only_receipt_frame cpiFrameChain insPid insReceipt2Key cpiOtherReceiptAcct
      wdMs [insOwnerKey] (withdrawIx 500) cpi hS hL (by decide) hCD
      (fun _ h0 => absurd h0 (by decide)) hRLk hROwn hRSz hRMag hRLam hNoSig
  exact ⟨cpiFrameChain, insPid, insReceipt2Key, cpiOtherReceiptAcct, rec',
    wdMs, [insOwnerKey], withdrawIx 500, cpi,
    hS, hL, by decide, hCD, hOk, hRLk, hROwn, hRSz, hRMag, hRLam, hNoSig,
    hPostLk, hPostOwn, hPostData⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
