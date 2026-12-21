import Percolator.Verify.LedgerTraceOpAccounting
import Percolator.Core.Proofs.LedgerC13
import Percolator.Core.Proofs.Withdraw

/-!
# C13 Multi-Step Genesis-to-Trace Theorem & C14 IM Bridge (`percolator-lean#229`, `#247`)

1. **`core_step_preserves_ledger_withCpi`:** Upgrades C13 single-step preservation to
   `runCoreWithCpi` under arbitrary `CpiPolicyAgave pid hCpi` and `Token2022NoOwnerEscalation pid hCpi`,
   so all 21 live Core opcodes including Op 23 (`TradeWithMatcher`) preserve full `coreChainLedgerInv`
   (`dexBucketVaultSolvent` + market risk invariant + C14 `pflTotalsExact`).
2. **`CoreGenesisTrace` & `coreGenesisTrace_safety`:** Restates C13 as a multi-step trace theorem
   starting from **Genesis (`InitDex`, Op 0)** + initial `LedgerFunds c0` (classic SPL scope,
   non-native collateral mint `mint.key ≠ nativeMintPubkey`), interleaving compiled Core steps
   (including failing/rollback txs and policy-compliant matcher CPIs), clock ticks, arbitrary
   foreign-program `AgaveExternalIxStep` steps, and non-native external SPL `TransferChecked` steps
   (`SplTokenSpecs`), with **zero** per-step re-assumption of `VaultLive`, `TransferFunds`,
   `NativeAccounting`, or external SPL lamport survival.
3. **`pflTotalsExact_implies_sumOpenCachedIm_le_totalIm`:** Direct bridge from C14 `pflTotalsExact`
   to `sumOpenCachedIm a.data ≤ (PortfolioHeader.readBytes a.data).totalIm.toNat`, discharging the
   antecedent of `WithdrawCollateralIMAtCurrentMarks`.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisLedgerTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Proofs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_wave_handlers)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.LedgerTraceInitDexAccounting
open Percolator.Verify.LedgerTraceOpAccounting

/-! ## 1. Upgraded C13 preservation over `runCoreWithCpi` (covers Op 23 `TradeWithMatcher`) -/

private def worldOfScoped (pid dexKey vaultKey : Pubkey) (vaultBump : UInt8)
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

private theorem extSignerOk_of_not_mem (vaultKey : Pubkey) {sg : List Pubkey}
    (hNot : vaultKey ∉ sg) :
    ExtendedSignerOk ConcreteIsOffCurvePda (fun k => k ≠ vaultKey) (fun k => k ≠ vaultKey) sg := by
  intro k hk
  have hNe : k ≠ vaultKey := fun h => hNot (h ▸ hk)
  by_cases hOff : ConcreteIsOffCurvePda k
  · exact Or.inr ⟨hNe, hOff⟩
  · exact Or.inl ⟨hNe, hOff⟩

private theorem liveOp_isOutflow_false_of_not {o : LiveOp}
    (hNot : ¬ isCoreOutflowOp o.code) : o.isOutflow = false := by
  cases o
  all_goals first
    | rfl
    | exact absurd (by
        unfold isCoreOutflowOp LiveOp.code
        decide) hNot

/-- **Upgraded C13 Clause 2 over `runCoreWithCpi` (`#247`):**
    Starting from any `coreChainLedgerInv` state, EVERY `runCoreWithCpi` transaction under
    `CpiPolicyAgave pid hCpi` and `Token2022NoOwnerEscalation pid hCpi` — covering all 21 live Core
    opcodes **including Op 23 (`TradeWithMatcher`)** plus dead/failing opcodes — preserves full
    `coreChainLedgerInv` (`dexBucketVaultSolvent` + market risk invariant + C14 `pflTotalsExact`),
    the vault-flow inequality, and SPL vault non-decrease outside the 5 outflow opcodes. -/
theorem core_step_preserves_ledger_withCpi {c : Chain} {pid dexKey vaultKey : Pubkey}
    {vaultBump : UInt8} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey)
    (hB : AgaveTxBounds c ms sg ix) (hLive : VaultLive c ms)
    (hPol : CpiPolicyAgave pid hCpi) (h22 : Token2022NoOwnerEscalation pid hCpi)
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
  let w := worldOfScoped pid dexKey vaultKey vaultBump ms hNe22 hSc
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
    have hScope : w.StepScope o c ms :=
      ⟨⟨hLive.1, hLive.2⟩, fun _ hi bump => Or.inr ⟨ms[0]'hi, bump, by simp [hi], rfl⟩⟩
    have hFacts := (core_wave_handlers w).get o c ms sg ix hCpi post
      hB hWInv hPol h22 (extSignerOk_of_not_mem vaultKey hNoVaultSg) hHand hScope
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
    exact hFacts.2.2.2 (liveOp_isOutflow_false_of_not hNotOutOp)

/-! ## 2. C13 Multi-Step Genesis-to-Trace Theorem (zero per-step reserve re-assumption) -/

/-- Pre-state Genesis `InitDex` certificate establishing `w.Inv c1` and `LedgerFunds c1` from a
    pre-genesis chain `c0` with `LedgerFunds c0` (classic SPL, non-native collateral mint). -/
structure CoreGenesisInit (w : TypedWorld) (c0 c1 : Chain) where
  ms : List TxAccMeta
  sg : List Pubkey
  ix : ByteArray
  setup : LocalTxSetup c0 ms sg ix w.progId
  ixPos : 0 < ix.size
  isInitDex : byteArrayRead ix 0 = IxOp.initDex
  ok : coreOk c0 w.progId ms sg ix = true
  dexSlot : slotKey ms 0 = w.dexKey
  vaultSlot : slotKey ms 3 = w.vaultKey
  nonNativeMint : slotKey ms 2 ≠ nativeMintPubkey
  noPreMktPfl : ∀ k a, k ≠ slotKey ms 0 → k ≠ slotKey ms 1 → k ≠ slotKey ms 3 →
    c0.accts k = some a → a.owner = w.progId →
    ((a.data.size = Market.size.toNat ∧ (Market.readBytes a.data).magic = MAGIC_MARKET →
        (Market.readBytes a.data).dex ≠ w.dexKey) ∧
     (a.data.size = PflOff.size.toNat ∧ (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
        (PortfolioHeader.readBytes a.data).dex ≠ w.dexKey))
  noFreshWrt : ∀ k, k ≠ slotKey ms 0 → k ≠ slotKey ms 1 → k ≠ slotKey ms 3 →
    c0.accts k = none → metaIsWritable ms k = false
  adminNotCore : c1.accts (slotKey ms 1) = none ∨
    ∀ aA, c1.accts (slotKey ms 1) = some aA → aA.owner ≠ w.progId
  postEq : c1 = runCore c0 w.progId ms sg ix

/-- Genesis `InitDex` (Op 0, non-native classic SPL mint) establishes BOTH `w.Inv c1`
    (`coreChainLedgerInv c1 w.progId w.dexKey w.vaultKey`) AND `LedgerFunds c1` from `LedgerFunds c0`
    alone (discharging `NativeAccounting` via `initDex_accounting_nonNative`). -/
theorem coreGenesisInit_establishes {w : TypedWorld} {c0 c1 : Chain}
    (gen : CoreGenesisInit w c0 c1) (funded0 : LedgerFunds c0) :
    LedgerFunds c1 ∧ w.Inv c1 ∧ coreChainLedgerInv c1 w.progId w.dexKey w.vaultKey := by
  have hOk := gen.ok
  unfold coreOk at hOk
  cases hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c0 gen.ms gen.sg gen.ix w.progId) with
  | err _ _ => simp [hDisp, LeanSVM.Verify.HandlerContract.Contract.succeeded] at hOk
  | ok u t =>
  cases u
  have hRun : Percolator.Core.SimpleOps.handleInitDex ACC_MEM_LO
      (serializeTx c0 gen.ms gen.sg gen.ix w.progId) = .ok () t := by
    obtain ⟨o, hCode, hHand⟩ := routeOK gen.setup.bounds hDisp
    rw [gen.isInitDex] at hCode
    cases o
    all_goals first
      | exact hHand
      | exact absurd hCode (by decide)
  have hRc : runCore c0 w.progId gen.ms gen.sg gen.ix = commitTx c0 gen.ms gen.sg t := by
    unfold runCore executeChainTxn
    change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c0 gen.ms gen.sg gen.ix w.progId) with
      | .ok () sPost => commitTx c0 gen.ms gen.sg sPost
      | .err _ _ => c0) = commitTx c0 gen.ms gen.sg t
    rw [hDisp]
  have hAcc : NativeAccounting c0 (commitTx c0 gen.ms gen.sg t) :=
    initDex_accounting_nonNative gen.setup.bounds (funded0.transfer gen.ms).existing hRun gen.nonNativeMint
  have hFunded1 : LedgerFunds c1 := by
    rw [gen.postEq, hRc]
    exact funded0.commit hAcc
  have hLive0 : Live c0 gen.ms := (funded0.transfer gen.ms).existing
  obtain ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d', v', hMs,
    _, _, _, _, _, _, _, _, _, _, _, hInvFn⟩ :=
    coreBucketVaultLedger_proved.1 c0 w.progId gen.ms gen.sg gen.ix gen.setup hLive0
      gen.ixPos gen.isInitDex gen.ok
  have hS0 : slotKey gen.ms 0 = dex.key := by simp [slotKey, hMs]
  have hS1 : slotKey gen.ms 1 = admin.key := by simp [slotKey, hMs]
  have hS3 : slotKey gen.ms 3 = vault.key := by simp [slotKey, hMs]
  have hDexEq : dex.key = w.dexKey := hS0.symm.trans gen.dexSlot
  have hVaultEq : vault.key = w.vaultKey := hS3.symm.trans gen.vaultSlot
  have hCoreInv1 : coreChainLedgerInv c1 w.progId w.dexKey w.vaultKey := by
    rw [gen.postEq, ← hDexEq, ← hVaultEq]
    refine hInvFn ?_ ?_ ?_
    · intro k a hk0 hk1 hk3 ha hOwn
      have hRes := gen.noPreMktPfl k a (hS0.symm ▸ hk0) (hS1.symm ▸ hk1) (hS3.symm ▸ hk3) ha hOwn
      rw [← hDexEq] at hRes
      exact hRes
    · intro k hk0 hk1 hk3 hNone
      exact gen.noFreshWrt k (hS0.symm ▸ hk0) (hS1.symm ▸ hk1) (hS3.symm ▸ hk3) hNone
    · rw [← gen.postEq]
      simpa [hS1] using gen.adminNotCore
  exact ⟨hFunded1, (coreChainLedgerInv_iff_custodyInv c1 w.progId w.dexKey w.vaultKey).mp hCoreInv1, hCoreInv1⟩

/-- Multi-step post-Genesis trace for classic SPL Core (`#229` item (c) + `#247` items 1 & 2) with
    **zero** per-step `VaultLive` / `TransferFunds` / `NativeAccounting` / external SPL survival
    premises:
    * `start`: begins at the post-Genesis chain `c1`.
    * `idle`: clock ticks preserving `accts`.
    * `externalNonSpl`: any non-Core, non-SPL external `AgaveExternalIxStep`.
    * `externalSplTransfer`: non-native external SPL Token v1 `TransferChecked` via `SplTokenSpecs`.
    * `core`: any live Core transaction (`DirectOp`, classic-SPL `TokenOp`, `InitDex` with non-native
      mint / positive rent, `Liquidate` mode 0 / zero-fee / classic-SPL fee, or `TradeWithMatcher`
      with non-native matcher ctx). -/
inductive CorePostGenesisTrace (w : TypedWorld) (c1 : Chain) : List StepRec → Chain → Prop where
  | start : CorePostGenesisTrace w c1 [] c1
  | idle {log c next} (tr : CorePostGenesisTrace w c1 log c) (same : next.accts = c.accts) :
      CorePostGenesisTrace w c1 (log ++ [⟨.idle, c, next⟩]) next
  | externalNonSpl {log c raw ext} (tr : CorePostGenesisTrace w c1 log c)
      (neCore : ext ≠ w.progId) (neSpl : ext ≠ splTokenProgId)
      (step : AgaveExternalIxStep ext w.isOffCurve (· = w.vaultKey) w.allowedSigners c raw) :
      CorePostGenesisTrace w c1 (log ++ [⟨.idle, c, reapLedger raw⟩]) (reapLedger raw)
  | externalSplTransfer {log c ms sg ix progId sPost} {amount : UInt64} {decimals : UInt8}
      (tr : CorePostGenesisTrace w c1 log c) (hSplNe : splTokenProgId ≠ w.progId)
      (hB : AgaveTxBounds c ms sg ix)
      (hSigValid : ExternalSignersValid w.isOffCurve (· = w.vaultKey) w.allowedSigners sg)
      (S : SplTransferSlots c ms sg ix progId (serializeTx c ms sg ix progId))
      (hOk : CPI.tokenTransferChecked
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iTok)
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc)
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iMint)
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst)
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iAuth)
          amount decimals (serializeTx c ms sg ix progId) = .ok () sPost) :
      CorePostGenesisTrace w c1 (log ++ [⟨.idle, c, commitTx c ms sg sPost⟩]) (commitTx c ms sg sPost)
  | core {log c ms sg ix h post} (o : LiveOp) (tr : CorePostGenesisTrace w c1 log c)
      (bounds : AgaveTxBounds c ms sg ix) (policy : CpiPolicyAgave w.progId h)
      (guard : Token2022NoOwnerEscalation w.progId h)
      (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (run : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .ok () post)
      (seed : w.VaultSeedScope o ms)
      (hOp :
        DirectOp o ∨
        (TokenOp o ∧ slotKey ms 6 = splTokenProgId) ∨
        (TokenOp o ∧ slotKey ms 6 = splToken2022ProgId ∧ NonNativeSplLedger c) ∨
        (o = .initDex ∧ h = defaultCpiHandler ∧
          (slotKey ms 2 ≠ nativeMintPubkey ∨
            (0 < rentExemptMinBalance c.rent 165 ∧ rentExemptMinBalance c.rent 165 < 2 ^ 64))) ∨
        (o = .liquidate ∧ (byteArrayRead ix 1 ≠ 1 ∨ slotKey ms 6 = splTokenProgId)) ∨
        (o = .tradeWithMatcher ∧
          ∃ j, j < (c.acctOrEmpty (slotKey ms 5)).data.size ∧
            byteArrayRead (c.acctOrEmpty (slotKey ms 5)).data j ≠ 0)) :
      CorePostGenesisTrace w c1 (log ++ [⟨.live o, c, commitTx c ms sg post⟩]) (commitTx c ms sg post)

/-- **Unrestricted rollback lifting lemma (`P2.1`):** any failing or dead-opcode `runCoreWithCpi`
    transaction rolls back to `c` and appends directly onto `CorePostGenesisTrace` via `.idle`
    with **zero** eligibility or CPI-policy premises. -/
theorem CorePostGenesisTrace.coreDispatchRollback {w : TypedWorld} {c1 c : Chain} {log : List StepRec}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {h : VerifyCpiHandler}
    {e : UInt64} {sErr : SvmState}
    (tr : CorePostGenesisTrace w c1 log c)
    (hFail : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .err e sErr) :
    CorePostGenesisTrace w c1 (log ++ [⟨.idle, c, runCoreWithCpi c w.progId ms sg ix h⟩])
      (runCoreWithCpi c w.progId ms sg ix h) := by
  have hEq : runCoreWithCpi c w.progId ms sg ix h = c := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) with
      | .ok () sPost => commitTx c ms sg sPost
      | .err _ _ => c) = c
    rw [hFail]
  rw [hEq]
  exact CorePostGenesisTrace.idle tr rfl

/-- **Dispatch lifting lemma (`P2.1`):** lifts a `runCoreWithCpi` transaction onto
    `CorePostGenesisTrace` — unconditionally on rollback (`.err` → `.idle`), and on successful
    dispatch (`.ok () post` → `.core o`) subject only to the dispatched opcode's (`o.code =
    byteArrayRead ix 0`) vault seed scope and accounting eligibility. -/
theorem CorePostGenesisTrace.coreDispatch {w : TypedWorld} {c1 c : Chain} {log : List StepRec}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {h : VerifyCpiHandler}
    (tr : CorePostGenesisTrace w c1 log c)
    (bounds : AgaveTxBounds c ms sg ix) (policy : CpiPolicyAgave w.progId h)
    (guard : Token2022NoOwnerEscalation w.progId h)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hLiveOk : ∀ o post,
      Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .ok () post →
      o.code = byteArrayRead ix 0 →
      o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .ok () post →
      w.VaultSeedScope o ms ∧
      (DirectOp o ∨
        (TokenOp o ∧ slotKey ms 6 = splTokenProgId) ∨
        (TokenOp o ∧ slotKey ms 6 = splToken2022ProgId ∧ NonNativeSplLedger c) ∨
        (o = .initDex ∧ h = defaultCpiHandler ∧
          (slotKey ms 2 ≠ nativeMintPubkey ∨
            (0 < rentExemptMinBalance c.rent 165 ∧ rentExemptMinBalance c.rent 165 < 2 ^ 64))) ∨
        (o = .liquidate ∧ (byteArrayRead ix 1 ≠ 1 ∨ slotKey ms 6 = splTokenProgId)) ∨
        (o = .tradeWithMatcher ∧
          ∃ j, j < (c.acctOrEmpty (slotKey ms 5)).data.size ∧
            byteArrayRead (c.acctOrEmpty (slotKey ms 5)).data j ≠ 0))) :
    ∃ tag, CorePostGenesisTrace w c1 (log ++ [⟨tag, c, runCoreWithCpi c w.progId ms sg ix h⟩])
      (runCoreWithCpi c w.progId ms sg ix h) := by
  cases hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) with
  | err _ _ =>
    exact ⟨.idle, CorePostGenesisTrace.coreDispatchRollback tr hDisp⟩
  | ok u post =>
    cases u
    have hEq : runCoreWithCpi c w.progId ms sg ix h = commitTx c ms sg post := by
      unfold runCoreWithCpi executeChainTxnWithCpi
      change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) with
        | .ok () sPost => commitTx c ms sg sPost
        | .err _ _ => c) = commitTx c ms sg post
      rw [hDisp]
    obtain ⟨o, hCode, hHand⟩ := routeOK bounds hDisp
    obtain ⟨seed, hOp⟩ := hLiveOk o post hDisp hCode.symm hHand
    refine ⟨.live o, ?_⟩
    rw [hEq]
    exact CorePostGenesisTrace.core o tr bounds policy guard signed hHand seed hOp

/-- Lift any `CorePostGenesisTrace` into `LedgerTrace`, discharging every Core `NativeAccounting`
    and external SPL `token` obligation inductively from `LedgerFunds c1` and `w.Inv c1`. -/
theorem CorePostGenesisTrace.toLedgerTrace {w : TypedWorld} {c1 next : Chain} {log : List StepRec}
    (hist : CorePostGenesisTrace w c1 log next) (funded1 : LedgerFunds c1) (inv1 : w.Inv c1) :
    LedgerTrace w c1 log next := by
  induction hist with
  | start => exact .start
  | idle _ same ih => exact .idle ih same
  | externalNonSpl _ neCore neSpl step ih =>
    exact .external ih neCore step (fun eq => (neSpl eq).elim)
  | externalSplTransfer _ hSplNe hB hSigValid S hOk ih =>
    exact ledgerTrace_externalNonNativeSplTransfer ih funded1 hSplNe hB hSigValid S hOk
  | core o _ bounds policy guard signed run seed hOp ih =>
    exact ledgerTrace_handler_extended ih funded1 inv1 bounds policy guard signed run seed hOp

/-- **C13 Multi-Step Genesis-to-Trace Safety Theorem (`percolator-lean#229`, `#247`):**
    From ANY pre-genesis chain `c0` with `LedgerFunds c0` (classic SPL scope, zero per-step
    reserve or `NativeAccounting` re-assumption!), a passing non-native Genesis `InitDex`
    (`c0 → c1`), and any multi-step `CorePostGenesisTrace` (`c1 →* cN`, interleaving Core ops,
    clock ticks, foreign external programs, and non-native external SPL `TransferChecked`):
    1. `LedgerFunds cN` holds at the final chain,
    2. `coreChainLedgerInv cN w.progId w.dexKey w.vaultKey` and `dexBucketVaultSolvent` hold
       (`SPL(vault) ≥ C + I + R + F + B` in exact `Nat`, no wrap, plus market risk invariant and
       C14 `pflTotalsExact` on all portfolios),
    3. `reaped_trace_safety` preserves market IDs and frozen rules across zero-lamport reaping,
    4. `typedChainTrace_vault_never_insolvent` guarantees vault backing across the entire trace, and
    5. `typedChainTrace_bounty_not_claimable` enforces the no-unauthorized-outflow bound across
       interleaved foreign and SPL transactions. -/
theorem coreGenesisTrace_safety {w : TypedWorld} {c0 c1 cN : Chain} {log : List StepRec}
    (funded0 : LedgerFunds c0) (gen : CoreGenesisInit w c0 c1)
    (hist : CorePostGenesisTrace w c1 log cN) :
    let hGen := coreGenesisInit_establishes gen funded0
    let lt := hist.toLedgerTrace hGen.1 hGen.2.1
    let tr := (lt.typed hGen.1).2
    LedgerFunds cN ∧
    coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey ∧
    type_of% (reaped_trace_safety tr hGen.2.1) ∧
    type_of% (typedChainTrace_vault_never_insolvent (core_wave_handlers w) tr hGen.2.1) ∧
    type_of% (typedChainTrace_bounty_not_claimable (core_wave_handlers w) tr hGen.2.1) := by
  intro hGen lt tr
  have hTyped := lt.typed hGen.1
  have hSafe := lt.safety hGen.1 hGen.2.1
  have hCoreInvN : coreChainLedgerInv cN w.progId w.dexKey w.vaultKey :=
    (coreChainLedgerInv_iff_custodyInv cN w.progId w.dexKey w.vaultKey).mpr hSafe.1.1
  exact ⟨hTyped.1, hCoreInvN, hCoreInvN.1, hSafe.1, hSafe.2.1, hSafe.2.2⟩

/-! ## 3. C14 Bridge: `pflTotalsExact` → `sumOpenCachedIm ≤ totalIm` (`#247`) -/

/-- **C14 → `WithdrawCollateralIMAtCurrentMarks` antecedent bridge:**
    `pflTotalsExact a.data` implies `sumOpenCachedIm a.data = (PortfolioHeader.readBytes a.data).totalIm.toNat`
    and hence `sumOpenCachedIm a.data ≤ (PortfolioHeader.readBytes a.data).totalIm.toNat`, directly
    discharging the antecedent of `WithdrawCollateralIMAtCurrentMarks`. -/
theorem pflTotalsExact_implies_sumOpenCachedIm_le_totalIm (a : ChainAcct)
    (hExact : pflTotalsExact a.data) :
    sumOpenCachedIm a.data ≤ (PortfolioHeader.readBytes a.data).totalIm.toNat := by
  have hM : PflMarginExact a := ((pflTotalsExact_iff_mmMargin a).mp hExact).2
  exact Nat.le_of_eq (sumOpenCachedIm_eq_totalIm_of_pflMarginExact hM)

end Percolator.Verify.CoreGenesisLedgerTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisLedgerTrace."
