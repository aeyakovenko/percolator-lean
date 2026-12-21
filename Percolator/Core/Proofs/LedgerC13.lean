import Percolator.Core.Audit.Ledger
import Percolator.Core.Proofs.AdminAndOracle
import Percolator.Core.Proofs.TradeAndLiq
import Percolator.Verify.PromiseCoreWaveHandlersLiq

/-!
# Percolator.Core.Proofs.LedgerC13

Kernel-pure proofs for **C13 (`CoreBucketVaultLedger`)** and the shared 21-opcode step preservation
bridge (`core_step_preserves_ledger`) over REAL compiled `Percolator.Core.dispatch`:
1. Exact equivalence between `coreChainLedgerInv` (`Audit/Ledger.lean`) and `TypedWorld.Inv`
   (`CustodyInv ChainAcct.isInitSplTokenV1`).
2. On-the-fly `TypedWorld` construction from `vaultPdaScoped` + `vaultKey ∉ sg` + `pid ≠ splToken2022ProgId`.
3. Universal all-opcode step preservation (`core_step_preserves_ledger`) discharging all 21 live
   Core opcodes via `PromiseCoreWaveHandlersLiq.core_wave_handlers` (plus dead/failing ops via rollback).
4. `InitDex` Genesis (`coreBucketVaultLedger_genesis`) and full `coreBucketVaultLedger_proved`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersLiq
open Percolator.Verify.TypedToken2022Guard

/-! ### 1. Exact Equivalence: `coreChainLedgerInv` ↔ `CustodyInv ChainAcct.isInitSplTokenV1` -/

theorem sumActiveLegField_eq_legSum (f : Leg → UInt64) (a : ChainAcct) :
    sumActiveLegField f a.data = legSum f a := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl (fun s j =>
        let l := legAt a.data j
        if l.active = 0 then s else s + (f l).toNat) acc =
      acc + (ls.map fun j =>
        if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat).sum := by
    intro ls
    induction ls with
    | nil =>
      intro acc
      simp
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      change (if (legOf a j).active = 0 then acc else acc + (f (legOf a j)).toNat) + _ =
        acc + ((if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat) + _)
      by_cases ha : (legOf a j).active = 0
      · simp [ha]
      · simp [ha]
        omega
  unfold sumActiveLegField legSum
  rw [hAux, Nat.zero_add]

theorem pflTotalsExact_iff_mmMargin (a : ChainAcct) :
    pflTotalsExact a.data ↔ PflMmExact a ∧ PflMarginExact a := by
  unfold pflTotalsExact PflMmExact PflMarginExact PflFlatZero LegFlatZero
  rw [sumActiveLegField_eq_legSum, sumActiveLegField_eq_legSum, sumActiveLegField_eq_legSum]
  constructor
  · rintro ⟨hL, hM, hI, hF⟩
    exact ⟨hL, hM, hI, fun j hj hf =>
      let ⟨hl, hm, hi⟩ := hF j hj hf
      ⟨hm, hi, hl⟩⟩
  · rintro ⟨hL, hM, hI, hF⟩
    exact ⟨hL, hM, hI, fun j hj hf =>
      let ⟨hm, hi, hl⟩ := hF j hj hf
      ⟨hl, hm, hi⟩⟩

theorem dexBucketSum_eq_conserved (d : Dex) :
    dexBucketSum d = d.vaultBalance.toNat ↔ DexBucketsConserved d := Iff.rfl

theorem coreChainLedgerInv_iff_custodyInv (c : Chain) (pid dexKey vaultKey : Pubkey) :
    coreChainLedgerInv c pid dexKey vaultKey ↔
      CustodyInv ChainAcct.isInitSplTokenV1 pid vaultKey c dexKey := by
  constructor
  · rintro ⟨⟨dA, vA, hD, hDOwn, hDSz, hDMag, hDVp, hDBuk, hV, hVOwn, hVSz, hVSt,
        hVMint, hVSOwn, hVDel, hVCls, hVLe, _⟩, hMkts, hPfls⟩
    refine ⟨dA, vA, hD, ⟨hDOwn, hDSz, hDMag⟩, hDVp, hDBuk, hV, ⟨hVOwn, hVSz, hVSt⟩,
      hVMint, hVSOwn, hVDel, hVCls, hVLe, ?_, ?_⟩
    · intro k a ha ⟨hO, hS, hM⟩ hDx
      exact hMkts k a ha hO hS hM hDx
    · intro k a ha ⟨hO, hS, hM⟩ hDx
      rw [portfolioLayout_totalSize] at hS
      exact (pflTotalsExact_iff_mmMargin a).mp (hPfls k a ha hO hS hM hDx)
  · rintro ⟨dA, vA, hD, ⟨hDOwn, hDSz, hDMag⟩, hDVp, hDBuk, hV, ⟨hVOwn, hVSz, hVSt⟩,
      hVMint, hVSOwn, hVDel, hVCls, hVLe, hMkts, hPfls⟩
    refine ⟨⟨dA, vA, hD, hDOwn, hDSz, hDMag, hDVp, hDBuk, hV, hVOwn, hVSz, hVSt,
        hVMint, hVSOwn, hVDel, hVCls, hVLe, Nat.le_trans (Nat.le_of_eq hDBuk) hVLe⟩, ?_, ?_⟩
    · intro k a ha hO hS hM hDx
      exact hMkts k a ha ⟨hO, hS, hM⟩ hDx
    · intro k a ha hO hS hM hDx
      exact (pflTotalsExact_iff_mmMargin a).mpr
        (hPfls k a ha ⟨hO, hS.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm), hM⟩ hDx)

/-! ### 2. Single-Transaction Scoped `TypedWorld` & Universal All-Op Preservation -/

private def scopedTypedWorld (pid dexKey vaultKey : Pubkey) (vaultBump : UInt8)
    (ms : List TxAccMeta) (hNe22 : pid ≠ splToken2022ProgId)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) : TypedWorld where
  progId := pid
  dexKey := dexKey
  vaultKey := vaultKey
  vaultBump := vaultBump
  allowedSigners := fun k => k ≠ vaultKey
  allowedInboundPdas := fun k => k ≠ vaultKey
  hVaultOff := (concreteIsOffCurvePda_iff_isOffCurveBytes vaultKey).mpr hSc.1
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := hSc.2.1
  vaultSeedDomain := fun seeds =>
    (∃ b : UInt8, seeds = dexVaultSeeds dexKey b) ∨
    (∃ m b, ms[0]? = some m ∧ seeds = dexVaultSeeds m.key b)
  hVaultInDomain := Or.inl ⟨vaultBump, rfl⟩
  hVaultUnique := by
    intro otherSeeds hDom hDer
    rcases hDom with ⟨b, rfl⟩ | ⟨m, b, hm, rfl⟩
    · exact congrArg (dexVaultSeeds dexKey) (hSc.2.2.1 b hDer)
    · obtain ⟨hEqK, hEqB⟩ := hSc.2.2.2 m b hm hDer
      rw [hEqK, hEqB]
      rfl
  hProgNe2022 := hNe22

private theorem extendedSignerOk_of_not_mem (vaultKey : Pubkey) {sg : List Pubkey}
    (hNot : vaultKey ∉ sg) :
    ExtendedSignerOk ConcreteIsOffCurvePda (fun k => k ≠ vaultKey) (fun k => k ≠ vaultKey) sg := by
  intro k hk
  have hNe : k ≠ vaultKey := fun h => hNot (h ▸ hk)
  by_cases hOff : ConcreteIsOffCurvePda k
  · exact Or.inr ⟨hNe, hOff⟩
  · exact Or.inl ⟨hNe, hOff⟩

private theorem transferFunds_of_vaultLive {c : Chain} {ms : List TxAccMeta}
    (hLive : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hLive.1, hLive.2⟩

private theorem stepScope_of_scoped {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8}
    {c : Chain} {ms : List TxAccMeta} (hNe22 : pid ≠ splToken2022ProgId)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) (hLive : VaultLive c ms) (o : LiveOp) :
    (scopedTypedWorld pid dexKey vaultKey vaultBump ms hNe22 hSc).StepScope o c ms :=
  ⟨transferFunds_of_vaultLive hLive, fun _ hi bump =>
    Or.inr ⟨ms[0]'hi, bump, by simp [hi], rfl⟩⟩

private theorem liveOp_isOutflow_eq_false_of_not {o : LiveOp}
    (hNot : ¬ isCoreOutflowOp o.code) : o.isOutflow = false := by
  cases o
  all_goals first
    | rfl
    | exact absurd (by
        unfold isCoreOutflowOp LiveOp.code
        decide) hNot

/-- Exact equivalence between pure-SDK `token2022CpiIsolated` and `Token2022NoOwnerEscalation`. -/
theorem token2022CpiIsolated_iff (pid : Pubkey) (h : VerifyCpiHandler) :
    token2022CpiIsolated h ↔ Token2022NoOwnerEscalation pid h :=
  ⟨fun hIso mem mem' inv h22 hOk =>
    let ⟨hM, hD⟩ := hIso mem mem' inv h22 hOk
    ⟨hM, hD⟩,
   fun hEsc mem mem' inv h22 hOk =>
    let f := hEsc mem mem' inv h22 hOk
    ⟨f.metadata, f.dataOnly⟩⟩

/-- `defaultCpiHandler` vacuously satisfies `token2022CpiIsolated` (it rejects Token-2022). -/
theorem token2022CpiIsolated_default : token2022CpiIsolated defaultCpiHandler :=
  (token2022CpiIsolated_iff Pubkey.zero defaultCpiHandler).mpr
    (defaultCpiHandler_token2022NoOwnerEscalation Pubkey.zero)

/-- **Universal 21-Opcode + Op 23 + Dead/Failing-Tx Core Ledger Step Preservation (`runCoreWithCpi`):**
    Every `runCoreWithCpi` step on REAL `Percolator.Core.dispatch` under ANY `CpiPolicyAgave` and
    `token2022CpiIsolated` handler — covering all 21 live Core opcodes **including Op 23
    (`TradeWithMatcher`)** plus dead/failing opcodes — preserves `coreChainLedgerInv` (C13
    bucket↔vault solvency + market risk invariant + C14 `pflTotalsExact` on all portfolios),
    the vault-flow inequality, and SPL vault non-decrease for non-outflow opcodes. -/
theorem core_step_preserves_ledger_withCpi {c : Chain} {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey)
    (hB : AgaveTxBounds c ms sg ix) (hLive : VaultLive c ms)
    (hPol : CpiPolicyAgave pid hCpi) (h22 : token2022CpiIsolated hCpi)
    (hNe22 : pid ≠ splToken2022ProgId) (hNoVaultSg : vaultKey ∉ sg)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) :
    let c' := runCoreWithCpi c pid ms sg ix hCpi
    coreChainLedgerInv c' pid dexKey vaultKey ∧
    dexBucketVaultSolvent c' pid dexKey vaultKey ∧
    (c.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c'.acctOrEmpty dexKey).data).vaultBalance.toNat ≤
    (c'.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c.acctOrEmpty dexKey).data).vaultBalance.toNat ∧
    ((ix.size = 0 ∨ ¬ isCoreOutflowOp (byteArrayRead ix 0)) →
      (c.acctOrEmpty vaultKey).splAmount.toNat ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat) := by
  let w := scopedTypedWorld pid dexKey vaultKey vaultBump ms hNe22 hSc
  cases hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
  | err e sPost =>
    have hEq : runCoreWithCpi c pid ms sg ix hCpi = c := by
      unfold runCoreWithCpi executeChainTxnWithCpi
      change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
        | .ok () sPost => commitTx c ms sg sPost
        | .err _ _ => c) = c
      rw [hDisp]
    dsimp only
    rw [hEq]
    exact ⟨hInv, hInv.1, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | ok u post =>
    cases u
    have hEq : runCoreWithCpi c pid ms sg ix hCpi = commitTx c ms sg post := by
      unfold runCoreWithCpi executeChainTxnWithCpi
      change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
        | .ok () sPost => commitTx c ms sg sPost
        | .err _ _ => c) = commitTx c ms sg post
      rw [hDisp]
    obtain ⟨o, hCode, hHand⟩ := routeOK hB hDisp
    have hWInv : w.Inv c := (coreChainLedgerInv_iff_custodyInv c pid dexKey vaultKey).mp hInv
    have hFacts := (core_wave_handlers w).get o c ms sg ix hCpi post
      hB hWInv hPol ((token2022CpiIsolated_iff pid hCpi).mp h22)
      (extendedSignerOk_of_not_mem vaultKey hNoVaultSg) hHand
      (stepScope_of_scoped hNe22 hSc hLive o)
    have hInv' : coreChainLedgerInv (commitTx c ms sg post) pid dexKey vaultKey :=
      (coreChainLedgerInv_iff_custodyInv (commitTx c ms sg post) pid dexKey vaultKey).mpr hFacts.1
    dsimp only
    rw [hEq]
    refine ⟨hInv', hInv'.1, hFacts.2.2.1, fun hNonOut => ?_⟩
    have hNotOutOp : ¬ isCoreOutflowOp o.code := by
      rcases hNonOut with hZero | hNot
      · have hB0 : byteArrayRead ix 0 = 0 := by
          unfold byteArrayRead
          simp [hZero]
        rw [← hCode, hB0]
        unfold isCoreOutflowOp
        decide
      · rw [← hCode]
        exact hNot
    exact hFacts.2.2.2 (liveOp_isOutflow_eq_false_of_not hNotOutOp)

/-- Specialization of `core_step_preserves_ledger_withCpi` to `defaultCpiHandler` (`runCore`). -/
theorem core_step_preserves_ledger {c : Chain} {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey)
    (hSetup : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms)
    (hNe22 : pid ≠ splToken2022ProgId) (hNoVaultSg : vaultKey ∉ sg)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) :
    let c' := runCore c pid ms sg ix
    coreChainLedgerInv c' pid dexKey vaultKey ∧
    dexBucketVaultSolvent c' pid dexKey vaultKey ∧
    (c.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c'.acctOrEmpty dexKey).data).vaultBalance.toNat ≤
    (c'.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c.acctOrEmpty dexKey).data).vaultBalance.toNat ∧
    ((ix.size = 0 ∨ ¬ isCoreOutflowOp (byteArrayRead ix 0)) →
      (c.acctOrEmpty vaultKey).splAmount.toNat ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat) :=
  core_step_preserves_ledger_withCpi hInv hSetup.bounds hLive
    (defaultCpiHandler_satisfies_cpiPolicyAgave pid) token2022CpiIsolated_default hNe22 hNoVaultSg hSc

/-! ### 3. C13 Master Theorem (`CoreBucketVaultLedger`) -/

/-- **C13 Core Bucket↔Vault Solvency Ledger (Genesis + All-21-Op `runCoreWithCpi` Step Preservation).** -/
theorem coreBucketVaultLedger_proved : CoreBucketVaultLedger := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hLive hPos hOp hOk
    obtain ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d0, d', v',
      hMs, _, _, _, _, _, _, _, hd', hDOwn, hDSz,
      hMag, hQMin, hVp, _, _, hVb, hTc, hTi, hTr, hTf, hTb, _,
      _, hv', hVOwn, hVSz, _, hVMint, hVSOwn, hVSt, hVDel, hVCls, _, hFrame⟩ :=
      initDexGenesisAndVault_proved c pid ms sg ix S hLive hPos hOp hOk
    have hSum0 : dexBucketSum (Dex.readBytes d'.data) = 0 := by
      unfold dexBucketSum
      rw [hTc, hTi, hTr, hTf, hTb]
      rfl
    have hVbNat : (Dex.readBytes d'.data).vaultBalance.toNat = 0 := by
      rw [hVb]
      rfl
    have hSolv : dexBucketVaultSolvent (runCore c pid ms sg ix) pid dex.key vault.key :=
      ⟨d', v', hd', hDOwn, hDSz, hMag, hVp, hSum0.trans hVbNat.symm,
        hv', hVOwn, hVSz, hVSt, hVMint.trans hQMin.symm, hVSOwn, hVDel, hVCls,
        hVbNat.symm ▸ Nat.zero_le _, hSum0.symm ▸ Nat.zero_le _⟩
    refine ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d', v', hMs,
      hd', hv', hVb, hTc, hTi, hTr, hTf, hTb, hSum0, Nat.zero_le _, hSolv, ?_⟩
    intro hNoPre hNoNew hAdm
    refine ⟨hSolv, ?_, ?_⟩
    · intro k a ha hOwn hSz hMMag hMDex
      by_cases hkd : k = dex.key
      · subst hkd
        have haEq : a = d' := Option.some.inj (ha.symm.trans hd')
        subst haEq
        exact absurd (hSz.symm.trans hDSz) (by decide)
      · by_cases hkv : k = vault.key
        · subst hkv
          have haEq : a = v' := Option.some.inj (ha.symm.trans hv')
          subst haEq
          exact absurd (hSz.symm.trans hVSz) (by decide)
        · by_cases hka : k = admin.key
          · subst hka
            rcases hAdm with hNone | hNeOwn
            · cases (ha.symm.trans hNone)
            · exact absurd hOwn (hNeOwn a ha)
          · have hEqPre : (runCore c pid ms sg ix).accts k = c.accts k :=
              hFrame k hkd hka hkv (fun hNone => hNoNew k hkd hka hkv hNone)
            have haPre : c.accts k = some a := hEqPre.symm.trans ha
            exact absurd hMDex ((hNoPre k a hkd hka hkv haPre hOwn).1 ⟨hSz, hMMag⟩)
    · intro k a ha hOwn hSz hPMag hPDex
      by_cases hkd : k = dex.key
      · subst hkd
        have haEq : a = d' := Option.some.inj (ha.symm.trans hd')
        subst haEq
        exact absurd (hSz.symm.trans hDSz) (by decide)
      · by_cases hkv : k = vault.key
        · subst hkv
          have haEq : a = v' := Option.some.inj (ha.symm.trans hv')
          subst haEq
          exact absurd (hSz.symm.trans hVSz) (by decide)
        · by_cases hka : k = admin.key
          · subst hka
            rcases hAdm with hNone | hNeOwn
            · cases (ha.symm.trans hNone)
            · exact absurd hOwn (hNeOwn a ha)
          · have hEqPre : (runCore c pid ms sg ix).accts k = c.accts k :=
              hFrame k hkd hka hkv (fun hNone => hNoNew k hkd hka hkv hNone)
            have haPre : c.accts k = some a := hEqPre.symm.trans ha
            exact absurd hPDex ((hNoPre k a hkd hka hkv haPre hOwn).2 ⟨hSz, hPMag⟩)
  · intro c pid dexKey vaultKey vaultBump ms sg ix hCpi hInv hB hLive hPol h22 hNe22 hNoSg hSc
    exact core_step_preserves_ledger_withCpi hInv hB hLive hPol h22 hNe22 hNoSg hSc

end Percolator.Core.Proofs
