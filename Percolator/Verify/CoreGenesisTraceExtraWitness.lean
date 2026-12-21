import Percolator.Verify.CoreGenesisTraceExtraFix
import Percolator.Verify.CoreGenesisTraceWitness
import Percolator.Core.Proofs.LiquidateDslNVMode0ArmA
import Percolator.Core.Proofs.TradeMatcherNV
import Percolator.Core.Proofs.BufferAndIns

/-!
# Additional Concrete Witnesses on `CorePostGenesisTrace` (`percolator-lean#229`, `#247`)

Closes all remaining witness-coverage items on REAL compiled `Percolator.Core.dispatch`:
1. **`coreGenesisTrace_externalNonSpl_witness`:** Restores `.externalNonSpl` coverage directly on
   Genesis `InitDex` (`gwC0 → c1 → c2`, crediting `abiDexKey` from `1` to `2` lamports via a
   non-Core, non-SPL `AgaveExternalIxStep Pubkey.zero`), instantiating `coreGenesisTrace_safety`.
2. **`corePostGenesisTrace_op12_liquidate_witness`:** Executes live Op 12 (`Liquidate` Mode 0) on
   `liqChainA` (`concreteTypedWorld`), instantiating `CorePostGenesisTrace.safety`.
3. **`corePostGenesisTrace_op23_matcher_witness`:** Proves `CpiPolicyAgave (wk 1) twmStub`,
   `Token2022NoOwnerEscalation (wk 1) twmStub`, and non-vacuous `MatcherCtxZeroAtExit (wk 1) twmStub`,
   then executes live Op 23 (`TradeWithMatcher`) under `twmStub` via the **pure-Agave first disjunct**
   (nonzero pre-state byte `31` on `twmCtxAcct`, ZERO `MatcherCtxZeroAtExit` needed in the step),
   instantiating `CorePostGenesisTrace.safety`.
4. **`corePostGenesisTrace_token2022_witness`:** Executes live Op 9 (`WithdrawInsurance 40_000`) with
   `slotKey ms 6 = splToken2022ProgId` under REAL `token2022CpiHandler` on a 170-byte `ImmutableOwner`
   Token-2022 ATA alongside a disjoint classic-SPL tracked DEX (`t22TrackedWorld`), exercising the
   Token-2022 arm of `CorePostGenesisTrace` and instantiating `CorePostGenesisTrace.safety`.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceExtraWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Proofs Percolator.Core.Abi
open Percolator.Core.Proofs.TradeMatcherWitness
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher (MatcherCtxZeroAtExit)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.CoreGenesisLedgerTrace
open Percolator.Verify.CoreGenesisTraceWitnessBase
open Percolator.Verify.CoreGenesisTraceWitness
open Percolator.Verify.CoreGenesisTraceExtraFix

/-! ## 1. Restored `.externalNonSpl` Witness on Genesis `InitDex` -/

private theorem postGenesis_safety_proj {w : TypedWorld} {c1 cN : Chain} {log : List StepRec}
    (hist : CorePostGenesisTrace w c1 log cN) (funded1 : LedgerFunds c1) (inv1 : w.Inv c1) :
    LedgerFunds cN ∧ coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey :=
  let h := hist.safety funded1 inv1
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem genesis_safety_proj {w : TypedWorld} {c0 c1 cN : Chain} {log : List StepRec}
    (funded0 : LedgerFunds c0) (gen : CoreGenesisInit w c0 c1)
    (hist : CorePostGenesisTrace w c1 log cN) :
    LedgerFunds cN ∧ coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey :=
  let h := coreGenesisTrace_safety funded0 gen hist
  ⟨h.1, h.2.1, h.2.2.1⟩

private def creditAcctChain (c : Chain) (targetKey : Pubkey) : Chain :=
  { c with
    slot := c.slot + 1
    accts := fun k =>
      if k == targetKey then
        (c.accts k).map fun a => { a with lamports := a.lamports + 1 }
      else c.accts k
    keysConsistent := by
      intro k a ha
      by_cases hk : k = targetKey
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte] at ha
        cases hPre : c.accts k with
        | none => simp [hPre] at ha
        | some a0 =>
          simp only [hPre, Option.map_some, Option.some.injEq] at ha
          rw [← ha]
          exact c.keysConsistent k a0 hPre
      · simp only [beq_iff_eq, hk, ↓reduceIte] at ha
        exact c.keysConsistent k a ha }

private theorem creditAcct_external_step {w : TypedWorld} {c : Chain}
    (hSlot : c.slot.toNat + 1 < 2 ^ 64)
    (hNoWrap : ∀ a, c.accts w.dexKey = some a → a.lamports.toNat + 1 < 2 ^ 64) :
    AgaveExternalIxStep Pubkey.zero w.isOffCurve (· = w.vaultKey) w.allowedSigners
      c (creditAcctChain c w.dexKey) := by
  refine ⟨?_, ?_, ?_, fun h => absurd h (by decide)⟩
  · have h1 : (1 : UInt64).toNat = 1 := rfl
    change c.slot.toNat ≤ (c.slot + 1).toNat
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hSlot]
    omega
  · intro k a ha _
    by_cases hk : k = w.dexKey
    · subst hk
      have hLt := hNoWrap a ha
      refine ⟨a.lamports + 1, ?_, ?_⟩
      · have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hLt]
        omega
      · simp [creditAcctChain, ha]
    · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
      simp [creditAcctChain, beq_iff_eq, hk, ha]
  · intro targetProg k a' _ hFresh hPost hOwn
    by_cases hk : k = w.dexKey
    · subst hk
      simp only [creditAcctChain, beq_self_eq_true, ↓reduceIte] at hPost
      cases hPre : c.accts w.dexKey with
      | none => simp [hPre] at hPost
      | some a =>
        simp only [hPre, Option.map_some, Option.some.injEq] at hPost
        rcases hFresh with hNone | ⟨a0, ha0, hNeOwn⟩
        · rw [hNone] at hPre
          cases hPre
        · cases Option.some.inj (ha0.symm.trans hPre)
          have hOwnEq : a'.owner = a.owner := by
            rw [← hPost]
          exact absurd (hOwnEq.symm.trans hOwn) hNeOwn
    · simp only [creditAcctChain, beq_iff_eq, hk, ↓reduceIte] at hPost
      rcases hFresh with hNone | ⟨a0, ha0, hNeOwn⟩
      · rw [hNone] at hPost
        cases hPost
      · cases Option.some.inj (ha0.symm.trans hPost)
        exact absurd hOwn hNeOwn

/-- **Restored `.externalNonSpl` Witness (`percolator-lean#229`):**
    Starts from pre-Genesis `gwC0`, runs Genesis `InitDex` (`gwC0 → c1`), then appends a live
    non-Core, non-SPL `.externalNonSpl` step (`AgaveExternalIxStep Pubkey.zero` crediting
    `abiDexKey` from `1` to `2` lamports), instantiating `coreGenesisTrace_safety`. -/
private theorem runCore_slot (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : (runCore c pid ms sg ix).slot = c.slot := by
  unfold runCore executeChainTxn
  change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | .ok () sPost => commitTx c ms sg sPost
    | .err _ _ => c).slot = c.slot
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => rfl
  | ok u _ =>
    cases u
    rfl

private theorem extStep_of_gen {c1 : Chain} {d1 : ChainAcct}
    (gen : CoreGenesisInit concreteTypedWorld gwC0 c1)
    (hd1 : c1.accts abiDexKey = some d1) (hLam1 : d1.lamports = 1) (hSlot1 : c1.slot = 1) :
    ∃ (c2 : Chain) (d2 : ChainAcct),
      let log : List StepRec := [⟨.idle, c1, c2⟩]
      c1.accts abiDexKey = some d1 ∧ d1.lamports = 1 ∧
      c2 = reapLedger (creditAcctChain c1 abiDexKey) ∧
      c2.accts abiDexKey = some d2 ∧ d2.lamports = 2 ∧
      CorePostGenesisTrace concreteTypedWorld c1 log c2 ∧
      LedgerFunds c2 ∧
      coreChainLedgerInv c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  have hNoWrap : ∀ a, c1.accts concreteTypedWorld.dexKey = some a → a.lamports.toNat + 1 < 2 ^ 64 := by
    intro a ha
    have hEq := Option.some.inj (ha.symm.trans hd1)
    rw [hEq, hLam1]
    decide
  let raw := creditAcctChain c1 abiDexKey
  let c2 := reapLedger raw
  have hExt : AgaveExternalIxStep Pubkey.zero concreteTypedWorld.isOffCurve
      (· = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners c1 raw :=
    creditAcct_external_step (hSlot1 ▸ by decide) hNoWrap
  have hTr : CorePostGenesisTrace concreteTypedWorld c1 ([] ++ [⟨.idle, c1, c2⟩]) c2 :=
    CorePostGenesisTrace.externalNonSpl .start (by decide) (by decide) hExt
  have hSafe := genesis_safety_proj gwC0_ledgerFunds gen hTr
  have hRawD : raw.accts abiDexKey = some { d1 with lamports := d1.lamports + 1 } := by
    change (if (abiDexKey == abiDexKey) = true then
      (c1.accts abiDexKey).map fun a => { a with lamports := a.lamports + 1 } else c1.accts abiDexKey) = _
    rw [beq_self_eq_true, ite_eq_left rfl, hd1]
    rfl
  have hLam2 : (d1.lamports + 1) = 2 := by
    rw [hLam1]
    decide
  have hNz2 : ({ d1 with lamports := d1.lamports + 1 } : ChainAcct).lamports ≠ 0 := by
    change d1.lamports + 1 ≠ 0
    rw [hLam2]
    decide
  have hc2D : c2.accts abiDexKey = some { d1 with lamports := d1.lamports + 1 } :=
    reapLedger_some.mpr ⟨hRawD, hNz2⟩
  exact ⟨c2, { d1 with lamports := d1.lamports + 1 },
    hd1, hLam1, rfl, hc2D, hLam2, hTr, hSafe.1, hSafe.2.1, hSafe.2.2⟩

theorem coreGenesisTrace_externalNonSpl_witness :
    ∃ (c1 c2 : Chain) (d1 d2 : ChainAcct),
      let log : List StepRec := [⟨.idle, c1, c2⟩]
      c1 = runCore gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0 ∧
      c1.accts abiDexKey = some d1 ∧ d1.lamports = 1 ∧
      c2 = reapLedger (creditAcctChain c1 abiDexKey) ∧
      c2.accts abiDexKey = some d2 ∧ d2.lamports = 2 ∧
      CorePostGenesisTrace concreteTypedWorld c1 log c2 ∧
      LedgerFunds c2 ∧
      coreChainLedgerInv c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  obtain ⟨gen, d1, _, _, st1, _⟩ := gw_step0_gen
  obtain ⟨c2, d2, hRest⟩ := extStep_of_gen gen st1.hd st1.hDLam
    (runCore_slot gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0)
  exact ⟨_, c2, d1, d2, rfl, hRest⟩

/-! ## 2. Op 12 (`Liquidate`) Witness on `CorePostGenesisTrace` -/

private theorem liqChainA_mem {k : Pubkey} {a : ChainAcct} (ha : liqChainA.accts k = some a) :
    a ∈ liqAcctsA := by
  have ha' : liqAcctsA.find? (fun x => x.key == k) = some a := ha
  exact List.mem_of_find?_eq_some ha'

private theorem liqChainA_ledgerFunds : LedgerFunds liqChainA := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat.2.2
    · exact absurd hNat.2.1 (by decide +kernel)
    · exact absurd (by decide +kernel : liqVaultA.splIsNative = 0) hNat.2.2
    · exact absurd hNat.1 (by decide +kernel)

private theorem liqPflA_exact : pflTotalsExact liqPflA.data := by
  have hHdr : (PortfolioHeader.readBytes liqPflA.data).totalLockedMm = 250_000 ∧
      (PortfolioHeader.readBytes liqPflA.data).totalMm = 1_250_000 ∧
      (PortfolioHeader.readBytes liqPflA.data).totalIm = 2_500_000 := by
    decide +kernel
  have h0 : (legAt liqPflA.data 0).active = 1 ∧ (legAt liqPflA.data 0).side = 1 ∧
      (legAt liqPflA.data 0).lockedMm = 0 ∧ (legAt liqPflA.data 0).cachedMm = 1_000_000 ∧
      (legAt liqPflA.data 0).cachedIm = 2_000_000 := by decide +kernel
  have h1 : (legAt liqPflA.data 1).active = 1 ∧ (legAt liqPflA.data 1).side = 1 ∧
      (legAt liqPflA.data 1).lockedMm = 250_000 ∧ (legAt liqPflA.data 1).cachedMm = 250_000 ∧
      (legAt liqPflA.data 1).cachedIm = 500_000 := by decide +kernel
  have h2 : (legAt liqPflA.data 2).active = 0 ∧ (legAt liqPflA.data 2).lockedMm = 0 ∧
      (legAt liqPflA.data 2).cachedMm = 0 ∧ (legAt liqPflA.data 2).cachedIm = 0 := by decide +kernel
  have h3 : (legAt liqPflA.data 3).active = 0 ∧ (legAt liqPflA.data 3).lockedMm = 0 ∧
      (legAt liqPflA.data 3).cachedMm = 0 ∧ (legAt liqPflA.data 3).cachedIm = 0 := by decide +kernel
  have h4 : (legAt liqPflA.data 4).active = 0 ∧ (legAt liqPflA.data 4).lockedMm = 0 ∧
      (legAt liqPflA.data 4).cachedMm = 0 ∧ (legAt liqPflA.data 4).cachedIm = 0 := by decide +kernel
  have h5 : (legAt liqPflA.data 5).active = 0 ∧ (legAt liqPflA.data 5).lockedMm = 0 ∧
      (legAt liqPflA.data 5).cachedMm = 0 ∧ (legAt liqPflA.data 5).cachedIm = 0 := by decide +kernel
  have h6 : (legAt liqPflA.data 6).active = 0 ∧ (legAt liqPflA.data 6).lockedMm = 0 ∧
      (legAt liqPflA.data 6).cachedMm = 0 ∧ (legAt liqPflA.data 6).cachedIm = 0 := by decide +kernel
  have h7 : (legAt liqPflA.data 7).active = 0 ∧ (legAt liqPflA.data 7).lockedMm = 0 ∧
      (legAt liqPflA.data 7).cachedMm = 0 ∧ (legAt liqPflA.data 7).cachedIm = 0 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sumActiveLegField
    change (PortfolioHeader.readBytes liqPflA.data).totalLockedMm.toNat =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun acc j => if (legAt liqPflA.data j).active = 0 then acc else acc + (legAt liqPflA.data j).lockedMm.toNat) 0
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hHdr.1, h0.1, h0.2.2.1, h1.1, h1.2.2.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
    decide
  · unfold sumActiveLegField
    change (PortfolioHeader.readBytes liqPflA.data).totalMm.toNat =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun acc j => if (legAt liqPflA.data j).active = 0 then acc else acc + (legAt liqPflA.data j).cachedMm.toNat) 0
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hHdr.2.1, h0.1, h0.2.2.2.1, h1.1, h1.2.2.2.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
    decide
  · unfold sumActiveLegField
    change (PortfolioHeader.readBytes liqPflA.data).totalIm.toNat =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun acc j => if (legAt liqPflA.data j).active = 0 then acc else acc + (legAt liqPflA.data j).cachedIm.toNat) 0
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hHdr.2.2, h0.1, h0.2.2.2.2, h1.1, h1.2.2.2.2, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
    decide
  · intro j hj
    dsimp only
    intro hf
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hf with ha | hs
      · rw [h0.1] at ha
        exact absurd ha (by decide)
      · rw [h0.2.1] at hs
        exact absurd hs (by decide)
    · rcases hf with ha | hs
      · rw [h1.1] at ha
        exact absurd ha (by decide)
      · rw [h1.2.1] at hs
        exact absurd hs (by decide)
    · exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩
    · exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2⟩
    · exact ⟨h4.2.1, h4.2.2.1, h4.2.2.2⟩
    · exact ⟨h5.2.1, h5.2.2.1, h5.2.2.2⟩
    · exact ⟨h6.2.1, h6.2.2.1, h6.2.2.2⟩
    · exact ⟨h7.2.1, h7.2.2.1, h7.2.2.2⟩

private theorem liqChainA_inv : concreteTypedWorld.Inv liqChainA := by
  unfold TypedWorld.Inv TypedChainGlobalInvAt
  rw [← coreChainLedgerInv_iff_custodyInv]
  have hAll :
      (liqDexA.owner = abiVaultPid ∧ liqDexA.data.size = Dex.size.toNat ∧
        (Dex.readBytes liqDexA.data).magic = MAGIC_DEX ∧
        (Dex.readBytes liqDexA.data).vaultPda = abiVaultKey ∧
        dexBucketSum (Dex.readBytes liqDexA.data) = (Dex.readBytes liqDexA.data).vaultBalance.toNat ∧
        liqVaultA.owner = splTokenProgId ∧ liqVaultA.data.size = 165 ∧
        liqVaultA.splState = 1 ∧ liqVaultA.splMint = (Dex.readBytes liqDexA.data).quoteMint ∧
        liqVaultA.splOwner = abiVaultKey ∧ liqVaultA.splDelegateOpt = 0 ∧
        liqVaultA.splCloseAuthOpt = 0 ∧
        (Dex.readBytes liqDexA.data).vaultBalance.toNat ≤ liqVaultA.splAmount.toNat ∧
        dexBucketSum (Dex.readBytes liqDexA.data) ≤ liqVaultA.splAmount.toNat) ∧
      ((Market.readBytes liqMktA.data).adlLong ≤ ADL_ONE ∧
        (Market.readBytes liqMktA.data).adlShort ≤ ADL_ONE ∧
        (Market.readBytes liqMktA.data).maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
        (Market.readBytes liqMktA.data).realizedPool = 0 ∧
        (Market.readBytes liqMktA.data).insFronted = 0 ∧
        (Market.readBytes liqMktA.data).status ≠ STATUS_RESOLVED) ∧
      ((Market.readBytes liqMkt2Acct.data).adlLong ≤ ADL_ONE ∧
        (Market.readBytes liqMkt2Acct.data).adlShort ≤ ADL_ONE ∧
        (Market.readBytes liqMkt2Acct.data).maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
        (Market.readBytes liqMkt2Acct.data).realizedPool = 0 ∧
        (Market.readBytes liqMkt2Acct.data).insFronted = 0 ∧
        (Market.readBytes liqMkt2Acct.data).status ≠ STATUS_RESOLVED) ∧
      (liqDexA.data.size ≠ Market.size.toNat ∧ liqPflA.data.size ≠ Market.size.toNat ∧
        liq0DestAcct.data.size ≠ Market.size.toNat ∧ Core.Abi.abiMintAcct.data.size ≠ Market.size.toNat ∧
        liqVaultA.data.size ≠ Market.size.toNat ∧
        liqDexA.data.size ≠ PflOff.size.toNat ∧ liqMktA.data.size ≠ PflOff.size.toNat ∧
        liq0DestAcct.data.size ≠ PflOff.size.toNat ∧ Core.Abi.abiMintAcct.data.size ≠ PflOff.size.toNat ∧
        liqVaultA.data.size ≠ PflOff.size.toNat ∧ liqMkt2Acct.data.size ≠ PflOff.size.toNat) := by
    decide +kernel
  refine ⟨⟨liqDexA, liqVaultA, rfl, hAll.1.1, hAll.1.2.1, hAll.1.2.2.1, hAll.1.2.2.2.1,
      hAll.1.2.2.2.2.1, rfl, hAll.1.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro k a ha _ hSz _ _
    have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.2.1
    · exact ⟨hAll.2.1.1, hAll.2.1.2.1, hAll.2.1.2.2.1, Or.inl hAll.2.1.2.2.2.1,
        fun _ => hAll.2.1.2.2.2.2.1, fun h => absurd h hAll.2.1.2.2.2.2.2⟩
    · exact absurd hSz hAll.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.1
    · exact ⟨hAll.2.2.1.1, hAll.2.2.1.2.1, hAll.2.2.1.2.2.1, Or.inl hAll.2.2.1.2.2.2.1,
        fun _ => hAll.2.2.1.2.2.2.2.1, fun h => absurd h hAll.2.2.1.2.2.2.2.2⟩
  · intro k a ha _ hSz _ _
    have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.1
    · exact liqPflA_exact
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **Op 12 (`Liquidate`) Trace Witness (`percolator-lean#229`):**
    Executes live Op 12 (`Liquidate` Mode 0) on `liqChainA` (`concreteTypedWorld`), lifting it onto
    `CorePostGenesisTrace.core .liquidate` and instantiating `CorePostGenesisTrace.safety`. -/
theorem corePostGenesisTrace_op12_liquidate_witness :
    ∃ c1 : Chain,
      let log : List StepRec := [⟨.live .liquidate, liqChainA, c1⟩]
      coreOk liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) = true ∧
      c1 = runCore liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) ∧
      CorePostGenesisTrace concreteTypedWorld liqChainA log c1 ∧
      LedgerFunds c1 ∧
      coreChainLedgerInv c1 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c1 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  obtain ⟨sPost, hDisp0, _, _, _, _⟩ := liqA_exec liqA_setup
  have hPidEq : concreteTypedWorld.progId = liqPid := rfl
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqChainA liqMetasA [] (liquidateIx 0 0) concreteTypedWorld.progId) =
      .ok () sPost := hPidEq ▸ hDisp0
  have hOk : coreOk liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) = true := by
    unfold coreOk Contract.succeeded
    rw [hDisp]
  have hRc : runCore liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) =
      commitTx liqChainA liqMetasA [] sPost := by
    unfold runCore executeChainTxn
    change (match Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx liqChainA liqMetasA [] (liquidateIx 0 0) concreteTypedWorld.progId) with
      | .ok () t => commitTx liqChainA liqMetasA [] t
      | .err _ _ => liqChainA) = _
    rw [hDisp]
  have hHand : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi liqChainA liqMetasA [] (liquidateIx 0 0)
        concreteTypedWorld.progId defaultCpiHandler) = .ok () sPost := by
    obtain ⟨o, hCode, hH⟩ := routeOK liqA_setup.bounds hDisp
    have hEq : o = .liquidate := by
      have hC : o.code = IxOp.liquidate := hCode.symm.trans (by decide)
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst hEq
    exact hH
  have hSeed : concreteTypedWorld.VaultSeedScope .liquidate liqMetasA :=
    fun _ _ bump => ⟨bump, rfl⟩
  have hTr : CorePostGenesisTrace concreteTypedWorld liqChainA
      ([] ++ [⟨.live .liquidate, liqChainA, commitTx liqChainA liqMetasA [] sPost⟩])
      (commitTx liqChainA liqMetasA [] sPost) :=
    CorePostGenesisTrace.core .liquidate .start liqA_setup.bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId)
      (defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId)
      (fun _ hk => nomatch hk) hHand hSeed (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hSafe := postGenesis_safety_proj hTr liqChainA_ledgerFunds liqChainA_inv
  exact ⟨commitTx liqChainA liqMetasA [] sPost, hOk, hRc.symm, hTr, hSafe.1, hSafe.2.1, hSafe.2.2⟩

/-! ## 3. Non-Vacuous Op 23 (`TradeWithMatcher`) Witness on `CorePostGenesisTrace` -/

private theorem u64_or_eq_zero {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hBit := congrArg (fun x => x.toBitVec[i]'hi) h
    simp only [UInt64.toBitVec_or, BitVec.getElem_or, UInt64.toBitVec_zero, BitVec.getElem_zero,
      Bool.or_eq_false_iff] at hBit ⊢
    exact hBit.1
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hBit := congrArg (fun x => x.toBitVec[i]'hi) h
    simp only [UInt64.toBitVec_or, BitVec.getElem_or, UInt64.toBitVec_zero, BitVec.getElem_zero,
      Bool.or_eq_false_iff] at hBit ⊢
    exact hBit.2

private theorem pk_eq_of_fields {p q : Pubkey} (h0 : p.w0 = q.w0) (h1 : p.w1 = q.w1)
    (h2 : p.w2 = q.w2) (h3 : p.w3 = q.w3) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

theorem twmStub_policy_and_zeroExit :
    CpiPolicyAgave (wk 1) twmStub ∧
    Token2022NoOwnerEscalation (wk 1) twmStub ∧
    MatcherCtxZeroAtExit (wk 1) twmStub := by
  have hNotSplSys : ∀ mem inv, ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv →
      (memReadPubkey mem inv.progKeyPtr == splTokenProgId ||
        memReadPubkey mem inv.progKeyPtr == Pubkey.zero) = false := by
    intro mem inv hNS hNZ
    cases h1 : (memReadPubkey mem inv.progKeyPtr == splTokenProgId)
    · cases h2 : (memReadPubkey mem inv.progKeyPtr == Pubkey.zero)
      · rfl
      · exfalso
        have hEq : memReadPubkey mem inv.progKeyPtr = Pubkey.zero := beq_iff_eq.mp h2
        apply hNZ
        unfold isSystemProgInv memIsZero32
        have hW : memReadU64 mem inv.progKeyPtr = 0 ∧ memReadU64 mem (inv.progKeyPtr + 8) = 0 ∧
            memReadU64 mem (inv.progKeyPtr + 16) = 0 ∧ memReadU64 mem (inv.progKeyPtr + 24) = 0 := by
          unfold memReadPubkey Pubkey.zero at hEq
          injection hEq
          exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
        simp [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]
    · exfalso
      have hEq : memReadPubkey mem inv.progKeyPtr = splTokenProgId := beq_iff_eq.mp h1
      apply hNS
      change memReadU64 mem inv.progKeyPtr = splTokenProgId.w0 ∧
        memReadU64 mem (inv.progKeyPtr + 8) = splTokenProgId.w1 ∧
        memReadU64 mem (inv.progKeyPtr + 16) = splTokenProgId.w2 ∧
        memReadU64 mem (inv.progKeyPtr + 24) = splTokenProgId.w3
      unfold memReadPubkey at hEq
      injection hEq
      exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  have hUnpack : ∀ mem mem' inv,
      ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv →
      twmStub mem inv = (0, mem') →
      ∃ info,
        inv.infos = [info] ∧
        memReadPubkey mem inv.progKeyPtr = wk 20 ∧
        cpiMetaAllowsWrite mem inv info = true ∧
        memEq32 mem info.ownerPtr inv.progKeyPtr = true ∧
        32 ≤ info.dataLen.toNat ∧
        (info.ownerPtr.toNat + 32 ≤ info.dataPtr.toNat ∨
          info.dataPtr.toNat + 32 ≤ info.ownerPtr.toNat) ∧
        mem' = fun a =>
          if info.dataPtr.toNat ≤ a.toNat ∧ a.toNat < info.dataPtr.toNat + 32 then
            byteArrayRead twmRetBytes (a.toNat - info.dataPtr.toNat)
          else mem a := by
    intro mem mem' inv hNS hNZ hOk
    unfold twmStub at hOk
    rw [hNotSplSys mem inv hNS hNZ] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    split at hOk
    · rename_i h20
      cases hInf : inv.infos with
      | nil =>
        rw [hInf] at hOk
        cases hOk
      | cons info rest =>
        cases rest with
        | cons _ _ =>
          rw [hInf] at hOk
          cases hOk
        | nil =>
          rw [hInf] at hOk
          dsimp only at hOk
          split at hOk
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            injection hOk with _ hMemEq
            exact ⟨info, rfl, beq_iff_eq.mp h20, hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2, hMemEq.symm⟩
          · injection hOk with hC
            cases hC
    · injection hOk with hC
      cases hC
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro mem inv hOr
    have hT : (memReadPubkey mem inv.progKeyPtr == splTokenProgId ||
        memReadPubkey mem inv.progKeyPtr == Pubkey.zero) = true := by
      rcases hOr with hSpl | hSys
      · have hEq : memReadPubkey mem inv.progKeyPtr = splTokenProgId :=
          pk_eq_of_fields hSpl.1 hSpl.2.1 hSpl.2.2.1 hSpl.2.2.2
        simp [hEq]
      · have hEq : memReadPubkey mem inv.progKeyPtr = Pubkey.zero := by
          unfold isSystemProgInv memIsZero32 at hSys
          have h0 := beq_iff_eq.mp hSys
          obtain ⟨h012, h3⟩ := u64_or_eq_zero h0
          obtain ⟨h01, h2⟩ := u64_or_eq_zero h012
          obtain ⟨h0', h1⟩ := u64_or_eq_zero h01
          exact pk_eq_of_fields h0' h1 h2 h3
        simp [hEq]
    unfold twmStub
    simp [hT]
  · intro mem mem' inv hNS hNZ _ hOk
    obtain ⟨info, hInf, _, hAllow, hOwn, hLen32, _, rfl⟩ := hUnpack mem mem' inv hNS hNZ hOk
    refine ⟨?_, ?_, ?_⟩
    · intro x hND _ _ _
      have hOut := hND info (hInf ▸ List.mem_cons_self ..) hAllow hOwn
      have hNotIn : ¬ (info.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + 32) := by
        intro hIn
        apply hOut
        unfold inSpanNat
        omega
      dsimp only
      rw [ite_eq_right (fun h => absurd h hNotIn)]
    · intro info0 hMem0 hAllow0 hNotOwn0 hDisjLam _ _
      have hEqBytes : ∀ k : Nat, k < 8 →
          (if info.dataPtr.toNat ≤ (info0.lamportsPtr + UInt64.ofNat k).toNat ∧
              (info0.lamportsPtr + UInt64.ofNat k).toNat < info.dataPtr.toNat + 32 then
            byteArrayRead twmRetBytes ((info0.lamportsPtr + UInt64.ofNat k).toNat - info.dataPtr.toNat)
          else mem (info0.lamportsPtr + UInt64.ofNat k)) = mem (info0.lamportsPtr + UInt64.ofNat k) := by
        intro k hk
        have hOut := (hDisjLam info (hInf ▸ List.mem_cons_self ..) hAllow hOwn k hk).1
        have hNotIn : ¬ (info.dataPtr.toNat ≤ (info0.lamportsPtr + UInt64.ofNat k).toNat ∧
            (info0.lamportsPtr + UInt64.ofNat k).toNat < info.dataPtr.toNat + 32) := by
          intro hIn
          apply hOut
          unfold inSpanNat
          omega
        rw [ite_eq_right (fun h => absurd h hNotIn)]
      have hRdEq : memReadU64
          (fun a => if info.dataPtr.toNat ≤ a.toNat ∧ a.toNat < info.dataPtr.toNat + 32 then
            byteArrayRead twmRetBytes (a.toNat - info.dataPtr.toNat) else mem a)
          info0.lamportsPtr = memReadU64 mem info0.lamportsPtr := by
        unfold memReadU64 memReadU32
        have h0 := hEqBytes 0 (by decide)
        have h1 := hEqBytes 1 (by decide)
        have h2 := hEqBytes 2 (by decide)
        have h3 := hEqBytes 3 (by decide)
        have h4 := hEqBytes 4 (by decide)
        have h5 := hEqBytes 5 (by decide)
        have h6 := hEqBytes 6 (by decide)
        have h7 := hEqBytes 7 (by decide)
        simp only [show (UInt64.ofNat 0) = 0 from rfl, UInt64.add_zero] at h0
        simp only [show (UInt64.ofNat 1) = 1 from rfl, show (UInt64.ofNat 2) = 2 from rfl,
          show (UInt64.ofNat 3) = 3 from rfl, show (UInt64.ofNat 4) = 4 from rfl] at h1 h2 h3 h4
        have h41 : info0.lamportsPtr + 4 + 1 = info0.lamportsPtr + UInt64.ofNat 5 := by
          rw [UInt64.add_assoc]
          rfl
        have h42 : info0.lamportsPtr + 4 + 2 = info0.lamportsPtr + UInt64.ofNat 6 := by
          rw [UInt64.add_assoc]
          rfl
        have h43 : info0.lamportsPtr + 4 + 3 = info0.lamportsPtr + UInt64.ofNat 7 := by
          rw [UInt64.add_assoc]
          rfl
        dsimp only
        rw [h41, h42, h43, h0, h1, h2, h3, h4, h5, h6, h7]
      rw [hRdEq]
      exact Nat.le_refl _
    · intro hAllLo x hxLo _
      have hLo := (hAllLo info (hInf ▸ List.mem_cons_self ..)).2.1
      have hNotIn : ¬ (info.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + 32) := by omega
      dsimp only
      rw [ite_eq_right (fun h => absurd h hNotIn)]
  · intro mem mem' inv h22 hOk
    have hEq22 : memReadPubkey mem inv.progKeyPtr = splToken2022ProgId :=
      pk_eq_of_fields h22.1 h22.2.1 h22.2.2.1 h22.2.2.2
    unfold twmStub at hOk
    rw [hEq22] at hOk
    simp only [show (splToken2022ProgId == splTokenProgId) = false from by decide,
      show (splToken2022ProgId == Pubkey.zero) = false from by decide,
      show (splToken2022ProgId == wk 20) = false from by decide,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
  · intro mem mem' inv hNS hNZ _ hOk info0 hMem0 _ _ ⟨x, hxOwn, hxNe⟩
    obtain ⟨info, hInf, _, _, _, _, hDisj, rfl⟩ := hUnpack mem mem' inv hNS hNZ hOk
    have hEqInfo : info0 = info := List.mem_singleton.mp (hInf ▸ hMem0)
    subst hEqInfo
    have hIn : info0.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info0.dataPtr.toNat + 32 :=
      Classical.byContradiction fun hNot => hxNe (ite_eq_right (fun h => absurd h hNot))
    have hOwn1 := hxOwn.1
    have hOwn2 := hxOwn.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega

private def twmTrackedDexAcct : ChainAcct :=
  ⟨twmTrackedDexKey, wk 1, 1,
    ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 254, 6, 0] ++
      pubkeyToBytes abiWMintKey ++ pubkeyToBytes twmTrackedVaultKey ++
      List.replicate 64 0⟩⟩, false⟩

private def twmTrackedVaultAcct : ChainAcct :=
  Core.Abi.mkTokAcct twmTrackedVaultKey twmTrackedVaultKey 0

private def twmTraceAccts : List ChainAcct :=
  [Percolator.Verify.PromiseCoreKernelFwd.wDex,
   Percolator.Verify.PromiseCoreKernelFwd.wMkt,
   Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2,
   twmLpPfl, twmProgAcct, twmCtxAcct, twmTrackedDexAcct, twmTrackedVaultAcct]

private def twmTraceChain : Chain := WitnessAuto.mkChain 1 twmTraceAccts

private theorem readAccsMem_congr {c1 c2 : Chain} :
    ∀ (pairs : List (TxAccMeta × SerializedAccSpec)) (off : Nat),
      (∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) →
      readAccsMem c1 off pairs = readAccsMem c2 off pairs
  | [], _, _ => rfl
  | (m, spec) :: rest, off, h => by
    unfold readAccsMem
    have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [h (m, spec) (List.mem_cons_self ..)]
    split
    · rw [hK]
    · exact readAccsMem_congr rest _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem txAccSpecs_congr {c1 c2 : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    (hAcc : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecs c1 ms sg = txAccSpecs c2 ms sg := by
  unfold txAccSpecs
  have go : ∀ (seen : List Pubkey) (cur : List TxAccMeta),
      (∀ m ∈ cur, c1.accts m.key = c2.accts m.key) →
      txAccSpecsAux c1 ms sg seen cur = txAccSpecsAux c2 ms sg seen cur := by
    intro seen cur
    induction cur generalizing seen with
    | nil =>
      intro _
      rfl
    | cons m rest ih =>
      intro h
      unfold txAccSpecsAux
      have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
        unfold Chain.acctOrEmpty
        rw [h m (List.mem_cons_self ..)]
      rw [hK, ih _ (fun x hx => h x (List.mem_cons_of_mem m hx))]
  exact go [] ms hAcc

private theorem agaveTxBounds_congr {c1 c2 : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c2 ms sg ix)
    (hAcc : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    AgaveTxBounds c1 ms sg ix :=
  ⟨hB.1, fun m hm => by
    have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hAcc m hm]
    rw [hK]
    exact hB.2.1 m hm,
   (txAccSpecs_congr hAcc).symm ▸ hB.2.2⟩

private theorem serializeTxWithCpi_congr {c1 c2 : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hSlot : c1.slot = c2.slot) (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hEp : c1.epoch = c2.epoch) (hLse : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hUt : c1.unixTimestamp = c2.unixTimestamp) (hRent : c1.rent = c2.rent)
    (hAcc : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    serializeTxWithCpi c1 ms sg ix pid hCpi = serializeTxWithCpi c2 ms sg ix pid hCpi := by
  have hSpecs : txAccSpecs c1 ms sg = txAccSpecs c2 ms sg := txAccSpecs_congr hAcc
  have hMem : serializeMem c1 ms sg ix pid = serializeMem c2 ms sg ix pid := by
    funext addr
    unfold serializeMem
    rw [hSpecs]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · exact readAccsMem_congr (ms.zip (txAccSpecs c2 ms sg)) _ fun p hp =>
            hAcc p.1 (List.of_mem_zip hp).1
        · rfl
  unfold serializeTxWithCpi serializeTx
  rw [hMem, hSpecs, hSlot, hEs, hEp, hLse, hUt, hRent]

private theorem twmTrace_ser_eq :
    serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub =
      serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub := by
  refine serializeTxWithCpi_congr rfl rfl rfl rfl rfl rfl fun m hm => ?_
  simp only [twmMetas, tradeWithMatcherMetas, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem twmTrace_ledgerFunds : LedgerFunds twmTraceChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd (by decide +kernel : twmTrackedVaultAcct.splIsNative = 0) hNat.2.2

private theorem twmTrace_inv : twmTrackedWorld.Inv twmTraceChain := by
  unfold TypedWorld.Inv TypedChainGlobalInvAt
  rw [← coreChainLedgerInv_iff_custodyInv]
  have hAll :
      (twmTrackedDexAcct.owner = wk 1 ∧ twmTrackedDexAcct.data.size = Dex.size.toNat ∧
        (Dex.readBytes twmTrackedDexAcct.data).magic = MAGIC_DEX ∧
        (Dex.readBytes twmTrackedDexAcct.data).vaultPda = twmTrackedVaultKey ∧
        dexBucketSum (Dex.readBytes twmTrackedDexAcct.data) =
          (Dex.readBytes twmTrackedDexAcct.data).vaultBalance.toNat ∧
        twmTrackedVaultAcct.owner = splTokenProgId ∧ twmTrackedVaultAcct.data.size = 165 ∧
        twmTrackedVaultAcct.splState = 1 ∧
        twmTrackedVaultAcct.splMint = (Dex.readBytes twmTrackedDexAcct.data).quoteMint ∧
        twmTrackedVaultAcct.splOwner = twmTrackedVaultKey ∧ twmTrackedVaultAcct.splDelegateOpt = 0 ∧
        twmTrackedVaultAcct.splCloseAuthOpt = 0 ∧
        (Dex.readBytes twmTrackedDexAcct.data).vaultBalance.toNat ≤ twmTrackedVaultAcct.splAmount.toNat ∧
        dexBucketSum (Dex.readBytes twmTrackedDexAcct.data) ≤ twmTrackedVaultAcct.splAmount.toNat) ∧
      (Percolator.Verify.PromiseCoreKernelFwd.wDex.data.size ≠ Market.size.toNat ∧
        (Market.readBytes Percolator.Verify.PromiseCoreKernelFwd.wMkt.data).dex ≠ twmTrackedDexKey ∧
        (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data.size ≠ Market.size.toNat ∧
        twmLpPfl.data.size ≠ Market.size.toNat ∧ twmProgAcct.data.size ≠ Market.size.toNat ∧
        twmCtxAcct.data.size ≠ Market.size.toNat ∧ twmTrackedDexAcct.data.size ≠ Market.size.toNat ∧
        twmTrackedVaultAcct.data.size ≠ Market.size.toNat) ∧
      (Percolator.Verify.PromiseCoreKernelFwd.wDex.data.size ≠ PflOff.size.toNat ∧
        Percolator.Verify.PromiseCoreKernelFwd.wMkt.data.size ≠ PflOff.size.toNat ∧
        (PortfolioHeader.readBytes (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data).dex ≠
          twmTrackedDexKey ∧
        (PortfolioHeader.readBytes twmLpPfl.data).dex ≠ twmTrackedDexKey ∧
        twmProgAcct.data.size ≠ PflOff.size.toNat ∧ twmCtxAcct.data.size ≠ PflOff.size.toNat ∧
        twmTrackedDexAcct.data.size ≠ PflOff.size.toNat ∧
        twmTrackedVaultAcct.data.size ≠ PflOff.size.toNat) := by
    decide +kernel
  refine ⟨⟨twmTrackedDexAcct, twmTrackedVaultAcct, rfl, hAll.1.1, hAll.1.2.1, hAll.1.2.2.1,
      hAll.1.2.2.2.1, hAll.1.2.2.2.2.1, rfl, hAll.1.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro k a ha _ hSz _ hDx
    have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.1.1
    · exact absurd hDx hAll.2.1.2.1
    · exact absurd hSz hAll.2.1.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.2.2
  · intro k a ha _ hSz _ hDx
    have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.1
    · exact absurd hSz hAll.2.2.2.1
    · exact absurd hDx hAll.2.2.2.2.1
    · exact absurd hDx hAll.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2

/-- **Non-Vacuous Op 23 (`TradeWithMatcher`) Trace Witness (`percolator-lean#229`):**
    Executes live Op 23 (`TradeWithMatcher`) on REAL `Percolator.Core.dispatch` under the
    non-vacuous `CpiPolicyAgave`-compliant matcher handler `twmStub`, entering the **pure-Agave
    first disjunct** (pre-state nonzero byte `31 = 1` on `twmCtxAcct`, ZERO `MatcherCtxZeroAtExit`
    assumption needed in the trace step) and instantiating `CorePostGenesisTrace.safety`. -/
theorem corePostGenesisTrace_op23_matcher_witness :
    ∃ c1 : Chain,
      let log : List StepRec := [⟨.live .tradeWithMatcher, twmTraceChain, c1⟩]
      CpiPolicyAgave (wk 1) twmStub ∧
      Token2022NoOwnerEscalation (wk 1) twmStub ∧
      MatcherCtxZeroAtExit (wk 1) twmStub ∧
      byteArrayRead (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data 31 = 1 ∧
      coreOkWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub = true ∧
      c1 = runCoreWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub ∧
      CorePostGenesisTrace twmTrackedWorld twmTraceChain log c1 ∧
      LedgerFunds c1 ∧
      coreChainLedgerInv c1 twmTrackedWorld.progId twmTrackedWorld.dexKey
        twmTrackedWorld.vaultKey := by
  obtain ⟨t, hRun0, _, _⟩ := twm_witness
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub) = .ok () t := by
    rw [twmTrace_ser_eq]
    exact hRun0
  have hB : AgaveTxBounds twmTraceChain twmMetas [wk 13] twmIx :=
    agaveTxBounds_congr twmSetup.bounds fun m hm => by
      simp only [twmMetas, tradeWithMatcherMetas, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
  have hHand : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub) = .ok () t := by
    obtain ⟨o, hCode, hH⟩ := routeOK hB hDisp
    have hCode23 : byteArrayRead twmIx 0 = IxOp.tradeWithMatcher := by decide +kernel
    have hEq : o = .tradeWithMatcher := by
      have hC : o.code = IxOp.tradeWithMatcher := hCode.symm.trans hCode23
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst hEq
    exact hH
  have hByte31 : byteArrayRead (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data 31 = 1 := by
    decide +kernel
  have hPreNz : ∃ j, j < (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data.size ∧
      byteArrayRead (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data j ≠ 0 :=
    ⟨31, by decide +kernel, hByte31 ▸ by decide⟩
  have hSg : ExtendedSignerOk twmTrackedWorld.isOffCurve twmTrackedWorld.allowedSigners
      twmTrackedWorld.allowedInboundPdas [wk 13] := by
    intro k hk
    rw [List.mem_singleton.mp hk]
    have hNe : wk 13 ≠ twmTrackedVaultKey := by decide
    by_cases hOff : ConcreteIsOffCurvePda (wk 13)
    · exact Or.inr ⟨hNe, hOff⟩
    · exact Or.inl ⟨hNe, hOff⟩
  have hPol := twmStub_policy_and_zeroExit.1
  have h22 := twmStub_policy_and_zeroExit.2.1
  have hZe := twmStub_policy_and_zeroExit.2.2
  have hTr : CorePostGenesisTrace twmTrackedWorld twmTraceChain
      ([] ++ [⟨.live .tradeWithMatcher, twmTraceChain, commitTx twmTraceChain twmMetas [wk 13] t⟩])
      (commitTx twmTraceChain twmMetas [wk 13] t) :=
    CorePostGenesisTrace.core .tradeWithMatcher .start hB hPol h22 hSg hHand
      (fun h => by cases h)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hPreNz⟩))))
  have hSafe := postGenesis_safety_proj hTr twmTrace_ledgerFunds twmTrace_inv
  have hOk : coreOkWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub = true := by
    unfold coreOkWithCpi Contract.succeeded
    rw [hDisp]
  have hRc : runCoreWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub =
      commitTx twmTraceChain twmMetas [wk 13] t := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    change (match Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub) with
      | .ok () sPost => commitTx twmTraceChain twmMetas [wk 13] sPost
      | .err _ _ => twmTraceChain) = _
    rw [hDisp]
  exact ⟨commitTx twmTraceChain twmMetas [wk 13] t, hPol, h22, hZe, hByte31, hOk, hRc.symm, hTr,
    hSafe.1, hSafe.2.1⟩

/-! ## 4. Token-2022 170B `ImmutableOwner` ATA Step Witness on `CorePostGenesisTrace` -/

private def t22TrackedDexAcct : ChainAcct :=
  ⟨t22TrackedDexKey, abiVaultPid, 1,
    ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 254, 6, 0] ++
      pubkeyToBytes abiWMintKey ++ pubkeyToBytes t22TrackedVaultKey ++
      List.replicate 64 0⟩⟩, false⟩

private def t22TrackedVaultAcct : ChainAcct :=
  Core.Abi.mkTokAcct t22TrackedVaultKey t22TrackedVaultKey 0

private def t22TraceAccts : List ChainAcct :=
  bufIns2022Accts ++ [t22TrackedDexAcct, t22TrackedVaultAcct]

private def t22TraceChain : Chain := WitnessAuto.mkChain 1 t22TraceAccts

private theorem t22Trace_ser_eq :
    serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] (withdrawInsuranceIx 40_000)
      abiVaultPid token2022CpiHandler =
    serializeTxWithCpi bufIns2022Chain wIns2022Metas [abiWOwnerKey] (withdrawInsuranceIx 40_000)
      abiVaultPid token2022CpiHandler := by
  refine serializeTxWithCpi_congr rfl rfl rfl rfl rfl rfl fun m hm => ?_
  simp only [wIns2022Metas, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem t22Trace_ledgerFunds : LedgerFunds t22TraceChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd (by decide +kernel : t22TrackedVaultAcct.splIsNative = 0) hNat.2.2

private theorem t22Trace_inv : t22TrackedWorld.Inv t22TraceChain := by
  unfold TypedWorld.Inv TypedChainGlobalInvAt
  rw [← coreChainLedgerInv_iff_custodyInv]
  have hAll :
      (t22TrackedDexAcct.owner = abiVaultPid ∧ t22TrackedDexAcct.data.size = Dex.size.toNat ∧
        (Dex.readBytes t22TrackedDexAcct.data).magic = MAGIC_DEX ∧
        (Dex.readBytes t22TrackedDexAcct.data).vaultPda = t22TrackedVaultKey ∧
        dexBucketSum (Dex.readBytes t22TrackedDexAcct.data) =
          (Dex.readBytes t22TrackedDexAcct.data).vaultBalance.toNat ∧
        t22TrackedVaultAcct.owner = splTokenProgId ∧ t22TrackedVaultAcct.data.size = 165 ∧
        t22TrackedVaultAcct.splState = 1 ∧
        t22TrackedVaultAcct.splMint = (Dex.readBytes t22TrackedDexAcct.data).quoteMint ∧
        t22TrackedVaultAcct.splOwner = t22TrackedVaultKey ∧ t22TrackedVaultAcct.splDelegateOpt = 0 ∧
        t22TrackedVaultAcct.splCloseAuthOpt = 0 ∧
        (Dex.readBytes t22TrackedDexAcct.data).vaultBalance.toNat ≤ t22TrackedVaultAcct.splAmount.toNat ∧
        dexBucketSum (Dex.readBytes t22TrackedDexAcct.data) ≤ t22TrackedVaultAcct.splAmount.toNat) ∧
      (bufInsDexAcct.data.size ≠ Market.size.toNat ∧
        (Market.readBytes bufInsMktAcct.data).dex ≠ t22TrackedDexKey ∧
        openVault2022Acct.data.size ≠ Market.size.toNat ∧
        openUserAta170Acct.data.size ≠ Market.size.toNat ∧
        abiMint2022Acct.data.size ≠ Market.size.toNat ∧
        t22TrackedDexAcct.data.size ≠ Market.size.toNat ∧
        t22TrackedVaultAcct.data.size ≠ Market.size.toNat) ∧
      (bufInsDexAcct.data.size ≠ PflOff.size.toNat ∧ bufInsMktAcct.data.size ≠ PflOff.size.toNat ∧
        openVault2022Acct.data.size ≠ PflOff.size.toNat ∧
        openUserAta170Acct.data.size ≠ PflOff.size.toNat ∧
        abiMint2022Acct.data.size ≠ PflOff.size.toNat ∧
        t22TrackedDexAcct.data.size ≠ PflOff.size.toNat ∧
        t22TrackedVaultAcct.data.size ≠ PflOff.size.toNat) := by
    decide +kernel
  refine ⟨⟨t22TrackedDexAcct, t22TrackedVaultAcct, rfl, hAll.1.1, hAll.1.2.1, hAll.1.2.2.1,
      hAll.1.2.2.2.1, hAll.1.2.2.2.2.1, rfl, hAll.1.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro k a ha _ hSz _ hDx
    have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.1.1
    · exact absurd hDx hAll.2.1.2.1
    · exact absurd hSz hAll.2.1.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.2
  · intro k a ha _ hSz _ _
    have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.1
    · exact absurd hSz hAll.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2

/-- **Token-2022 Step Trace Witness (`percolator-lean#229`):**
    Executes live Op 9 (`WithdrawInsurance 40_000`) with `slotKey ms 6 = splToken2022ProgId` under
    REAL `token2022CpiHandler` on a 170-byte `ImmutableOwner` Token-2022 ATA (`openUserAta170Acct`)
    alongside a disjoint classic-SPL tracked DEX (`t22TrackedWorld`), entering the Token-2022 arm
    of `CorePostGenesisTrace` and instantiating `CorePostGenesisTrace.safety`. -/
theorem corePostGenesisTrace_token2022_witness :
    ∃ c1 : Chain,
      let ix := withdrawInsuranceIx 40_000
      let log : List StepRec := [⟨.live .withdrawInsurance, t22TraceChain, c1⟩]
      slotKey wIns2022Metas 6 = splToken2022ProgId ∧
      coreOkWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix token2022CpiHandler = true ∧
      c1 = runCoreWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix token2022CpiHandler ∧
      CorePostGenesisTrace t22TrackedWorld t22TraceChain log c1 ∧
      LedgerFunds c1 ∧
      coreChainLedgerInv c1 t22TrackedWorld.progId t22TrackedWorld.dexKey
        t22TrackedWorld.vaultKey := by
  let ix := withdrawInsuranceIx 40_000
  have hOkBuf := op9_2022_dispatch_ok
  have hOk : coreOkWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix
      token2022CpiHandler = true := by
    unfold coreOkWithCpi
    rw [t22Trace_ser_eq]
    exact hOkBuf
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix abiVaultPid token2022CpiHandler) =
      .ok () post := by
    unfold coreOkWithCpi Contract.succeeded at hOk
    cases hD : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix abiVaultPid token2022CpiHandler) with
    | err _ _ =>
      rw [hD] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hDisp⟩ := hSuc
  have hB : AgaveTxBounds t22TraceChain wIns2022Metas [abiWOwnerKey] ix := by
    refine ⟨by decide, fun m hm => ?_, by decide +kernel⟩
    simp only [wIns2022Metas, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hHand : LiveOp.withdrawInsurance.handler ACC_MEM_LO
      (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix
        abiVaultPid token2022CpiHandler) = .ok () post := by
    obtain ⟨o, hCode, hH⟩ := routeOK hB hDisp
    have hCode9 : byteArrayRead ix 0 = IxOp.withdrawInsurance := by decide +kernel
    have hEq : o = .withdrawInsurance := by
      have hC : o.code = IxOp.withdrawInsurance := hCode.symm.trans hCode9
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst hEq
    exact hH
  have hPol : CpiPolicyAgave t22TrackedWorld.progId token2022CpiHandler :=
    token2022CpiHandler_satisfies_cpiPolicyAgave t22TrackedWorld.progId
  have h22 : Token2022NoOwnerEscalation t22TrackedWorld.progId token2022CpiHandler :=
    fun _ _ _ hT hO => noOwnerEscalation_of_token2022Policy
      (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 t22TrackedWorld.progId) hT hO
  have hSg : ExtendedSignerOk t22TrackedWorld.isOffCurve t22TrackedWorld.allowedSigners
      t22TrackedWorld.allowedInboundPdas [abiWOwnerKey] := by
    intro k hk
    rw [List.mem_singleton.mp hk]
    have hNe : abiWOwnerKey ≠ t22TrackedVaultKey := by decide
    by_cases hOff : ConcreteIsOffCurvePda abiWOwnerKey
    · exact Or.inr ⟨hNe, hOff⟩
    · exact Or.inl ⟨hNe, hOff⟩
  have hSeed : t22TrackedWorld.VaultSeedScope .withdrawInsurance wIns2022Metas :=
    fun _ _ bump => Or.inr ⟨bump, rfl⟩
  have hTokOp : TokenOp .withdrawInsurance := by
    unfold TokenOp
    decide
  have hTr : CorePostGenesisTrace t22TrackedWorld t22TraceChain
      ([] ++ [⟨.live .withdrawInsurance, t22TraceChain, commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post⟩])
      (commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post) :=
    CorePostGenesisTrace.core .withdrawInsurance .start hB hPol h22 hSg hHand hSeed
      (Or.inr (Or.inl ⟨hTokOp, Or.inr rfl⟩))
  have hSafe := postGenesis_safety_proj hTr t22Trace_ledgerFunds t22Trace_inv
  have hRc : runCoreWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix token2022CpiHandler =
      commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    change (match Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix abiVaultPid token2022CpiHandler) with
      | .ok () sPost => commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] sPost
      | .err _ _ => t22TraceChain) = _
    rw [hDisp]
  exact ⟨commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post, rfl, hOk, hRc.symm, hTr,
    hSafe.1, hSafe.2.1⟩

end Percolator.Verify.CoreGenesisTraceExtraWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceExtraWitness."
