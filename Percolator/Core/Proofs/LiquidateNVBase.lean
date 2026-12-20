import Percolator.Core.Proofs.Liquidate
import Percolator.Core.Abi.Liquidate
import Percolator.Verify.PromiseCoreKernelFwd
import LeanSVM.Verify.ConstructivePdaTransferAuto

/-!
# Percolator.Core.Proofs.LiquidateNVBase

Shared fixtures, healthy-victim rejection (`hl_rejects_proved`), Op 12 prefix forward lemma
(`liq_prefix_fwd`), single-leg freshness lemma (`liq_fresh_one_fwd`), and stack `FreshCtx`
builder for the Op 12 non-vacuity proof leaves (`LiquidateNVM0` and `LiquidateNV`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit)

/-! ### 1. Dispatch & Commit Helpers -/

theorem dispatch_op12_eq_nv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.liquidate) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleLiquidate ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO
      (serializeTx c ms sg ix pid) at hR
  rw [hR, hOp]
  rfl

theorem coreOk_eq_true_iff_nv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} :
    coreOk c pid ms sg ix = true ↔
      ∃ sPost, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
  unfold coreOk Contract.succeeded
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => rfl⟩
  | err _ _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

theorem runCore_eq_commitTx_nv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    runCore c pid ms sg ix = commitTx c ms sg sPost := by
  unfold runCore executeChainTxn
  dsimp only
  rw [h]

theorem runCore_fail_accts_nv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (h : coreOk c pid ms sg ix = false) :
    (runCore c pid ms sg ix).accts = c.accts := by
  unfold runCore executeChainTxn
  unfold coreOk Contract.succeeded at h
  dsimp only
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ _ =>
    rw [hD] at h
    exact Bool.noConfusion h
  | err _ _ => rfl

/-! ### 2. Concrete Fixtures (Reusing `Percolator.Core.Abi.Liquidate`) -/

abbrev lPid : Pubkey := Core.Abi.abiVaultPid
abbrev lDexK : Pubkey := Core.Abi.abiDexKey
abbrev lMktK : Pubkey := Core.Abi.abiWMktKey
abbrev lPflK : Pubkey := Core.Abi.abiWPflKey
abbrev lDestK : Pubkey := Core.Abi.abiWDestKey
abbrev lMintK : Pubkey := Core.Abi.abiWMintKey
abbrev lVaultK : Pubkey := Core.Abi.abiVaultKey
abbrev lLiqPflK : Pubkey := Core.Abi.abiLiqPflKey
abbrev lLiqOwnK : Pubkey := Core.Abi.abiLiqOwnerKey

def m0Chain : Chain := WitnessAuto.mkChain 1 Core.Abi.liqMode0Accts
def m1Chain : Chain := WitnessAuto.mkChain 1 Core.Abi.liqMode1Accts
def hlChain : Chain := WitnessAuto.mkChain 1 Core.Abi.liqHealthyAccts

abbrev m0Metas : List TxAccMeta :=
  liquidateMode0Metas lDexK lMktK lPflK lDestK lMintK lVaultK
abbrev m1Metas : List TxAccMeta :=
  liquidateMode1Metas lDexK lMktK lPflK lDestK lMintK lVaultK lLiqPflK lLiqOwnK

theorem m0_localSetup : LocalTxSetup m0Chain m0Metas [] (liquidateIx 0 0) lPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem m1_localSetup (sg : List Pubkey) :
    LocalTxSetup m1Chain m1Metas sg (liquidateIx 1 0) lPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem hl_localSetup :
    LocalTxSetup hlChain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem m0_vaultLive : VaultLive m0Chain m0Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [Core.Abi.liqMode0Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [Core.Abi.liqMode0Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : (Core.Abi.mkTokAcct lVaultK lVaultK 1_200_000).splIsNative = 0) hNat

theorem m1_vaultLive : VaultLive m1Chain m1Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [Core.Abi.liqMode1Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [Core.Abi.liqMode1Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000).splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)

theorem hl_vaultLive : VaultLive hlChain m1Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [Core.Abi.liqHealthyAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [Core.Abi.liqHealthyAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : (Core.Abi.mkTokAcct lVaultK lVaultK 1_180_000).splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)

theorem m0_data_props :
    let dA := Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000
    let mA := Core.Abi.mkLiqMktAcct 0 1_000_000
    let pA := Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000
    let d := Dex.readBytes dA.data
    let m := Market.readBytes mA.data
    let h := PortfolioHeader.readBytes pA.data
    let l0 := legAt pA.data 0
    dA.data.size = Dex.size.toNat ∧
    mA.data.size = Market.size.toNat ∧
    pA.data.size = PflOff.size.toNat ∧
    d.magic = MAGIC_DEX ∧ d.quoteMint = lMintK ∧ d.vaultPda = lVaultK ∧
    d.vaultBalance = 1_200_000 ∧ d.totalCapital = 200_000 ∧ d.totalInsurance = 0 ∧
    d.totalResidual = 0 ∧ d.totalRewards = 0 ∧ d.totalBuffer = 1_000_000 ∧
    m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧ m.dex = lDexK ∧ m.marketId = 0 ∧
    m.markPrice = 1_000_000 ∧ m.lastOracleSlot = 1 ∧ m.maxStaleness = 10 ∧
    m.imBps = 5000 ∧ m.mmBps = 2800 ∧ m.liqFeeBps = 500 ∧ m.minMm = 100 ∧
    m.oiLong = 2_000_000 ∧ m.oiShort = 2_000_000 ∧
    m.rawBasisLong = 2_000_000 ∧ m.rawBasisShort = 2_000_000 ∧
    m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧
    m.kLong = 0 ∧ m.kShort = 1_000_000 ∧ m.activeLegs = 2 ∧
    m.buffer = 1_000_000 ∧ m.cumBadDebtPaid = 0 ∧ m.insFronted = 0 ∧
    m.realizedPool = 0 ∧ m.totalPosPnl = 0 ∧
    h.magic = MAGIC_PORTFOLIO ∧ h.dex = lDexK ∧ h.capital = 0 ∧
    h.totalLockedMm = 200_000 ∧ h.totalMm = 280_000 ∧ h.totalIm = 500_000 ∧
    l0.active = 1 ∧ l0.side = SIDE_LONG ∧ l0.postOracle = 1 ∧ l0.bankruptMark = 0 ∧
    l0.market = lMktK ∧ l0.marketId = 0 ∧ l0.rawBasis = 1_000_000 ∧
    l0.entryK = 10_000_000_000 ∧ l0.posPnl = 0 ∧ l0.cachedMm = 280_000 ∧
    l0.cachedIm = 500_000 ∧ l0.lastRefreshSlot = 1 ∧ l0.lockedMm = 200_000 ∧
    (∀ j : Fin 7, (legAt pA.data (j.val + 1)).active = 0) := by
  decide +kernel

theorem hl_data_props :
    let dA := Core.Abi.mkLiqDexAcct 1_180_000 980_000 200_000
    let mA := Core.Abi.mkLiqMktAcct 1_000_000 200_000
    let pA := Core.Abi.mkLiqVictimPflAcct 100_000 280_000 1_000_000
    let m := Market.readBytes mA.data
    let h := PortfolioHeader.readBytes pA.data
    let l0 := legAt pA.data 0
    dA.data.size = Dex.size.toNat ∧
    mA.data.size = Market.size.toNat ∧
    pA.data.size = PflOff.size.toNat ∧
    m.markPrice = 1_000_000 ∧ m.lastOracleSlot = 1 ∧ m.imBps = 5000 ∧ m.mmBps = 2800 ∧
    m.minMm = 100 ∧ m.oiLong = 2_000_000 ∧ m.rawBasisLong = 2_000_000 ∧ m.kLong = 1_000_000 ∧
    h.capital = 100_000 ∧ h.totalLockedMm = 280_000 ∧ h.totalMm = 280_000 ∧ h.totalIm = 500_000 ∧
    l0.active = 1 ∧ l0.side = SIDE_LONG ∧ l0.rawBasis = 1_000_000 ∧
    l0.entryK = 1_000_000 ∧ l0.posPnl = 0 ∧ l0.cachedMm = 280_000 ∧
    l0.cachedIm = 500_000 ∧ l0.lockedMm = 280_000 ∧
    (∀ j : Fin 7, (legAt pA.data (j.val + 1)).active = 0) := by
  decide +kernel

/-! ### 3. Unpack, `PFrame`, Clock & Healthy-Victim Rejection (`hlChain`) -/

theorem liq_unpack_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length) :
    LiquidateBaseAccs.unpack ACC_MEM_LO S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
        S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre := by
  unfold LiquidateBaseAccs.unpack unpack7 Input.parseStrict7
  refine (bind_ok_iff ..).mpr
    ⟨(S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
      S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6,
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr), S.slots.sPre, ?_, rfl⟩
  refine (bind_ok_iff ..).mpr ⟨_, _, (fwd_parse7 S.slots hLen).run, ?_⟩
  iterate 6 refine (bind_ok_iff ..).mpr ⟨_, _,
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(S.facts _ (by omega)).marker, rfl⟩, ?_⟩
  exact (bind_ok_iff ..).mpr ⟨_, _,
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(S.facts 6 (by omega)).marker, rfl⟩, rfl⟩

theorem mk_pframe {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    (hD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hM : Market.size.toNat ≤ (S.slots.acct ⟨1, by omega⟩).data.size)
    (hP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by omega⟩).data.size) :
    PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2) := by
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have dj (i j : Fin ms.length) (hne : i ≠ j) {s1 s2 : UInt64}
      (hi : s1.toNat ≤ (S.slots.acct i).data.size) (hj : s2.toNat ≤ (S.slots.acct j).data.size) :=
    S.slots.lift_disj_data hne (S.nonDup i) (S.nonDup j) hi hj
  exact ⟨f0.spanValid hD, f1.spanValid hM, f2.spanValid hP,
    dj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) hD hM,
    dj ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) hD hP,
    dj ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) hM hP⟩

theorem getClockSlot_sPre_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    ∃ sClk, Kernels.getClockSlot S.slots.sPre = .ok c.slot sClk ∧
      sClk.stackSp = S.slots.sPre.stackSp - 40 ∧
      MemStackOr S.slots.sPre sClk (fun _ => False) ∧
      StackRoom sClk 512 := by
  have hSp : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  rcases getClockSlot_succeeds S.slots.sPre
    (by rw [hSp]; decide) (by rw [hSp]; decide) (by rw [hSp]; decide) (by rw [hSp]; decide) with
    ⟨sClk, hOk, hSp', hFr⟩
  refine ⟨sClk, clock_eq hOk, hSp', ?_, ?_⟩
  · intro x hx
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
    exact hFr x fun hIn => by
      unfold inSpan at hIn
      have hSub : (STACK_MEM_HI - 40 : UInt64).toNat = STACK_MEM_HI.toNat - 40 := by decide
      have hStk : 40 ≤ STACK_MEM_HI.toNat := by decide
      rw [hSp, hSub] at hIn
      have h40 : (40 : UInt64).toNat = 40 := rfl
      omega
  · refine ⟨by rw [hSp', hSp]; decide, by rw [hSp', hSp]; decide⟩

theorem hl_rejects_proved :
    coreOk hlChain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0) = false ∧
    (runCore hlChain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts = hlChain.accts := by
  have hFalse : coreOk hlChain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0) = false := by
    apply Classical.byContradiction
    intro hNotFalse
    have hOk : coreOk hlChain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0) = true := by
      cases hC : coreOk hlChain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0) with
      | true => rfl
      | false => exact absurd hC hNotFalse
    have S := hl_localSetup
    obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, i, hMs, _, _, _, _, _, _, _, _, _, _, _,
      hiLt, hOpenI, _, _, _, _, _, hSettle⟩ :=
      liquidateRequiresUnderMarginAndFresh_proved hlChain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)
        S (by decide) (by decide) hOk
    simp only [m1Metas, liquidateMode1Metas, liquidateMode0Metas, List.cons_append, List.nil_append,
      List.cons.injEq] at hMs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
    have hPflEq : hlChain.acctOrEmpty lPflK = Core.Abi.mkLiqVictimPflAcct 100_000 280_000 1_000_000 := rfl
    have hMktEq : hlChain.acctOrEmpty lMktK = Core.Abi.mkLiqMktAcct 1_000_000 200_000 := rfl
    have hDexEq : hlChain.acctOrEmpty lDexK = Core.Abi.mkLiqDexAcct 1_180_000 980_000 200_000 := rfl
    have hP := hl_data_props
    have hMax : MAX_LEGS.toNat = 8 := rfl
    have hi0 : i = 0 := by
      apply Classical.byContradiction
      intro hNe
      have hj : i - 1 < 7 := by omega
      have hAct0 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨i - 1, hj⟩
      have hIdx : i - 1 + 1 = i := by omega
      rw [hIdx] at hAct0
      rw [hPflEq] at hOpenI
      unfold isOpenLeg at hOpenI
      simp only [hAct0, bne_self_eq_false, Bool.false_and] at hOpenI
      exact Bool.noConfusion hOpenI
    subst hi0
    obtain ⟨dexA, mktA, pflA, liqTokA, mintA, vaultA, tokA, sliceA, pidA, parsed, clockPost, settled, sf,
      hUnp, hClk, hSet, hUnder, _, _⟩ := hSettle
    have hUnpEq := liq_unpack_ok S (by decide)
    change LiquidateBaseAccs.unpack ACC_MEM_LO S.slots.sPre = _ at hUnp
    rw [hUnpEq] at hUnp
    injection hUnp with hTup hParsed
    injection hTup with hDexA hTup
    injection hTup with hMktA hTup
    injection hTup with hPflA _
    subst hDexA hMktA hPflA hParsed
    obtain ⟨sClk, hClkOk, _, hClkMem, hClkRoom⟩ := getClockSlot_sPre_ok S
    rw [hClkOk] at hClk
    injection hClk with _ hClkEq
    subst hClkEq
    have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
      change Dex.size.toNat ≤ (hlChain.acctOrEmpty lDexK).data.size
      rw [hDexEq]
      exact Nat.le_of_eq hP.1.symm
    have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
      change Market.size.toNat ≤ (hlChain.acctOrEmpty lMktK).data.size
      rw [hMktEq]
      exact Nat.le_of_eq hP.2.1.symm
    have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by decide⟩).data.size := by
      change PflOff.size.toNat ≤ (hlChain.acctOrEmpty lPflK).data.size
      rw [hPflEq]
      exact Nat.le_of_eq hP.2.2.1.symm
    have pf := mk_pframe S (by decide) hFitD hFitM hFitP
    have hDR : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes (hlChain.acctOrEmpty lDexK).data :=
      (Dex.readBytes_eq_read_pre S.slots (S.nonDup ⟨0, by decide⟩) hFitD).symm
    have hMR : Market.read S.slots.sPre (S.slots.dataPtr 1) = Market.readBytes (hlChain.acctOrEmpty lMktK).data :=
      (Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨1, by decide⟩) hFitM).symm
    have hHR : PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2) =
        PortfolioHeader.readBytes (hlChain.acctOrEmpty lPflK).data :=
      (PortfolioHeader.readBytes_eq_read_pre S.slots (S.nonDup ⟨2, by decide⟩)
        (Nat.le_trans (by decide) hFitP)).symm
    have hLR : Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) = legAt (hlChain.acctOrEmpty lPflK).data 0 :=
      ((portfolioLayout.readBytes_pre S.slots (i := ⟨2, by decide⟩) (S.nonDup ⟨2, by decide⟩) hFitP).2.1 0
        (by decide)).symm
    have hPF0 := pf.leg (i := 0) (by decide)
    have cClk : Ctx S.slots.sPre sClk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0)
        (Dex.readBytes (hlChain.acctOrEmpty lDexK).data)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data)
        (PortfolioHeader.readBytes (hlChain.acctOrEmpty lPflK).data)
        (legAt (hlChain.acctOrEmpty lPflK).data 0) :=
      ⟨(Dex.read_eq_of_mem_agree pf.vd fun x hx =>
          (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans pf.vd.1 hx.1), id⟩)).symm).trans hDR,
        (Market.read_eq_of_mem_agree pf.vm fun x hx =>
          (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans pf.vm.1 hx.1), id⟩)).symm).trans hMR,
        (PortfolioHeader.read_eq_of_mem_agree hPF0.vp fun x hx =>
          (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hPF0.vp.1 hx.1), id⟩)).symm).trans hHR,
        (Leg.read_eq_of_mem_agree hPF0.vl fun x hx =>
          (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hPF0.vl.1 hx.1), id⟩)).symm).trans hLR,
        hClkMem.weaken fun _ h => False.elim h⟩
    have hM := hl_data_props
    obtain ⟨_, _, _, hMark, hLastO, hImBps, hMmBps, hMinMm, hOiL, hRawL, hKL,
      hCap, hTotLk, hTotMm, hTotIm, hLAct, hLSide, hLRaw, hLEntK, hLPnl, hLCmm, hLCim, hLLk, _⟩ := hM
    have hEffEq : effNat (legAt (hlChain.acctOrEmpty lPflK).data 0)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data) = 1_000_000 := by
      rw [hPflEq, hMktEq]
      unfold effNat
      simp only [hLSide, hLRaw, hOiL, hRawL]
      decide
    have hMmEq : newMarginNat (legAt (hlChain.acctOrEmpty lPflK).data 0)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data).mmBps = 280_000 := by
      rw [hPflEq, hMktEq]
      unfold newMarginNat marginAdlFloorNat
      rw [← hPflEq, ← hMktEq, hEffEq, hPflEq, hMktEq]
      simp only [hLSide, hLRaw, hOiL, hRawL, hMark, hMmBps, hMinMm]
      decide
    have hImEq : newMarginNat (legAt (hlChain.acctOrEmpty lPflK).data 0)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data).imBps = 500_000 := by
      rw [hPflEq, hMktEq]
      unfold newMarginNat marginAdlFloorNat
      rw [← hPflEq, ← hMktEq, hEffEq, hPflEq, hMktEq]
      simp only [hLSide, hLRaw, hOiL, hRawL, hMark, hImBps, hMinMm]
      decide
    have hSyncFit : SyncFits (legAt (hlChain.acctOrEmpty lPflK).data 0)
        (Market.readBytes (hlChain.acctOrEmpty lMktK).data)
        (PortfolioHeader.readBytes (hlChain.acctOrEmpty lPflK).data) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hEffEq, hMktEq, hMark]
        decide
      · intro b hb
        rcases hb with hEqB | hEqB
        · rw [hEqB, hEffEq, hMktEq, hMark, hMmBps, hPflEq]
          unfold marginReqNat adlDustNat oiOf rawOf
          simp only [hLSide, hOiL, hRawL]
          decide
        · rw [hEqB, hEffEq, hMktEq, hMark, hImBps, hPflEq]
          unfold marginReqNat adlDustNat oiOf rawOf
          simp only [hLSide, hOiL, hRawL]
          decide
      · rw [hMmEq, hPflEq, hTotMm, hLCmm]
        decide
      · rw [hImEq, hPflEq, hTotIm, hLCim]
        decide
      · rw [hPflEq, hLLk, hTotLk]
        decide
      · rw [hPflEq, hCap, hTotLk]
        decide
    have hK : (legAt (hlChain.acctOrEmpty lPflK).data 0).side ≠ SIDE_FLAT →
        0 < (legAt (hlChain.acctOrEmpty lPflK).data 0).rawBasis.toNat →
        (legAt (hlChain.acctOrEmpty lPflK).data 0).entryK =
          kSideOf (Market.readBytes (hlChain.acctOrEmpty lMktK).data)
            (legAt (hlChain.acctOrEmpty lPflK).data 0).side := by
      intro _ _
      rw [hPflEq, hMktEq]
      unfold kSideOf
      simp only [hLSide, hLEntK, hKL]
      rfl
    have hPos0 : (legAt (hlChain.acctOrEmpty lPflK).data 0).posPnl = 0 := hPflEq ▸ hLPnl
    obtain ⟨t, hSetOk, nM, nI, _, hnM, _, cT, _⟩ :=
      settleAndRefreshLeg_fwd pf (by decide) 1 false cClk
        ⟨Nat.le_trans (by decide) hClkRoom.1, hClkRoom.2⟩ hSyncFit hK hPos0
    change settleAndRefreshLeg (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2) 0 1 false sClk =
      .ok sf settled at hSet
    rw [hSetOk] at hSet
    injection hSet with hSf0 hSettledEq
    subst hSf0 hSettledEq
    have hnMVal : nM = 280_000 := UInt64.toNat_inj.mp (hnM.trans hMmEq)
    change 0 < (0 : UInt64) ∨
      (PortfolioHeader.read t (S.slots.dataPtr 2)).capital.toNat +
      (Leg.read t (legPtrAt (S.slots.dataPtr 2) 0)).lockedMm.toNat +
      (Leg.read t (legPtrAt (S.slots.dataPtr 2) 0)).posPnl.toNat <
      (Leg.read t (legPtrAt (S.slots.dataPtr 2) 0)).cachedMm.toNat at hUnder
    rw [cT.rh, cT.rl] at hUnder
    unfold syncHdr syncLeg lockRebal at hUnder
    dsimp only at hUnder
    rw [hnMVal, hPflEq, hCap, hLLk, hTotLk, hLPnl] at hUnder
    exact absurd hUnder (by decide)
  exact ⟨hFalse, runCore_fail_accts_nv hFalse⟩

/-! ### 4. Shared Prefix & Single-Leg Freshness Forward Lemmas -/

theorem bind_ok_nv {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s s1 : SvmState}
    (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change (match m s with | .ok x s' => f x s' | .err e s' => .err e s') = f a s1
  rw [h]

theorem u64_ofNat_small_nv (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  change (n % 2 ^ 64) = n
  exact Nat.mod_eq_of_lt h

theorem checkOwnedMagic_ok_nv {v : AccountView} {pidPtr sz : UInt64} {mg : UInt32}
    {err : UInt64} {s : SvmState}
    (hOwn : readPubkey s (AccountView.ownerPtr v) = readPubkey s pidPtr)
    (hLen : s.readU64 (v + ABI.accDataLenOffset) = sz)
    (hMag : s.readU32 (AccountView.dataPtr v) = mg) :
    checkOwnedMagic v pidPtr sz mg err s = .ok () s := by
  unfold checkOwnedMagic checkOwned checkMagic
  have h1 : requireKeyEq (AccountView.ownerPtr v) pidPtr Err.illegalOwner s = .ok () s :=
    (requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩
  have h2 : AccountView.dataLen v s = .ok sz s := by
    change SvmStep.ok (s.readU64 (v + ABI.accDataLenOffset)) s = _
    rw [hLen]
  have h3 : AccountView.readDataU32 v 0 s = .ok mg s := by
    unfold AccountView.readDataU32
    rw [u64_add_0]
    exact congrArg (fun x => SvmStep.ok x s) hMag
  rw [bind_ok_nv (by rw [bind_ok_nv h1, bind_ok_nv h2]; exact require_succeeds _ _ _ (beq_iff_eq.mpr rfl)),
    bind_ok_nv h3]
  exact require_succeeds _ _ _ (beq_iff_eq.mpr rfl)

theorem liq_fresh_one_fwd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    {pSlot : Fin ms.length} (hpFit : PflOff.size.toNat ≤ (S.slots.acct pSlot).data.size)
    {st : SvmState} {fc mktArr : Ptr} {M : Market} {L0 : Leg}
    (hMktRd : Market.read st (S.slots.dataPtr 1) = M)
    (hLeg0 : Leg.read st (legPtrAt (S.slots.dataPtr pSlot.val) 0) = L0)
    (hIdle : ∀ j : Nat, 1 ≤ j → j < 8 →
      (Leg.read st (legPtrAt (S.slots.dataPtr pSlot.val) (UInt64.ofNat j))).active = 0)
    (hFcPid : st.readU64 (fc + FreshCtx.progIdOff) = S.slots.progIdPtr)
    (hFcArr : st.readU64 (fc + FreshCtx.mktArrOff) = mktArr)
    (hFcNArr : st.readU64 (fc + FreshCtx.nArrOff) = 1)
    (hFcNe0 : fc ≠ 0)
    (hArr0 : st.readU64 (mktArr + 0) = S.slots.slotPtr 1)
    (hMktKey : readPubkey st (AccountView.keyPtr (S.slots.slotPtr 1)) = L0.market)
    (hMktOwn : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 1)) = readPubkey st S.slots.progIdPtr)
    (hMktLen : st.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = Market.size)
    (hRoom : StackRoom st 64)
    (hV : L0.active = 1 ∧ L0.side = SIDE_LONG ∧ L0.lastRefreshSlot = 1 ∧ L0.bankruptMark = 0 ∧
      L0.postOracle = 1 ∧ L0.rawBasis = 1_000_000 ∧ L0.entryK = M.kLong ∧
      L0.cachedMm = 280_000 ∧ L0.cachedIm = 500_000 ∧
      M.magic = MAGIC_MARKET ∧ M.lastOracleSlot = 1 ∧ M.oiLong = 2_000_000 ∧
      M.rawBasisLong = 2_000_000 ∧ M.markPrice = 1_000_000 ∧
      M.mmBps = 2800 ∧ M.imBps = 5000 ∧ M.minMm = 100)
    {rl : Bool} (hRl : rl = true → 280_000 ≤ L0.lockedMm) :
    ∃ t, checkAllLegsFreshLoop (S.slots.dataPtr pSlot.val) fc 1 0 rl st = .ok () t ∧
      StackStep st t 40 ∧ MemStackOr st t (fun _ => False) := by
  obtain ⟨hAct, hSide, hSlot, hBk, hPost, hRaw, hEntK, hCmm, hCim,
    hMag, hLastO, hOiL, hRawL, hMark, hMmBps, hImBps, hMinMm⟩ := hV
  have hTail : ∀ (u : SvmState), MemStackOr st u (fun _ => False) →
      checkAllLegsFreshLoop (S.slots.dataPtr pSlot.val) fc 1 1 rl u = .ok () u := by
    intro u hMu
    have hPFrame := portfolioLayout.frame_of_spanValid ((S.facts pSlot.val pSlot.isLt).spanValid hpFit)
    have hGen : ∀ k : Nat, k ≤ 7 →
        checkAllLegsFreshLoop (S.slots.dataPtr pSlot.val) fc 1 (UInt64.ofNat (8 - k)) rl u = .ok () u := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [checkAllLegsFreshLoop, dite_eq_left (by decide)]
        rfl
      | succ k' ih =>
        intro hk
        have hGe1 : 1 ≤ 8 - (k' + 1) := by omega
        have hLt8 : 8 - (k' + 1) < 8 := by omega
        have hNotGe : ¬ (UInt64.ofNat (8 - (k' + 1)) ≥ MAX_LEGS) := by
          intro h
          have hLe := UInt64.le_iff_toNat_le.mp h
          have hM8 : MAX_LEGS.toNat = 8 := rfl
          rw [u64_ofNat_small_nv _ (by omega)] at hLe
          omega
        rw [checkAllLegsFreshLoop, dite_eq_right hNotGe]
        have hSpJ := portfolioLayout.slot_spanValid hPFrame (idx := UInt64.ofNat (8 - (k' + 1))) (by
          rw [u64_ofNat_small_nv _ (by omega)]
          exact hLt8)
        have hLegEq : Leg.read u (legPtrAt (S.slots.dataPtr pSlot.val) (UInt64.ofNat (8 - (k' + 1)))) =
            Leg.read st (legPtrAt (S.slots.dataPtr pSlot.val) (UInt64.ofNat (8 - (k' + 1)))) :=
          Leg.read_eq_of_mem_agree hSpJ fun x hx =>
            (hMu x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpJ.1 hx.1), id⟩)).symm
        have hAct0 : (Leg.read u (legPtrAt (S.slots.dataPtr pSlot.val) (UInt64.ofNat (8 - (k' + 1))))).active = 0 :=
          (congrArg Leg.active hLegEq).trans (hIdle _ hGe1 hLt8)
        have hGetAct : Leg.get_active (legPtrAt (S.slots.dataPtr pSlot.val) (UInt64.ofNat (8 - (k' + 1)))) u =
            .ok 0 u := by
          change SvmStep.ok (Leg.read u _).active u = _
          rw [hAct0]
        rw [bind_ok_nv hGetAct]
        dsimp only
        rw [ite_eq_right (by decide)]
        have hNxt : UInt64.ofNat (8 - (k' + 1)) + 1 = UInt64.ofNat (8 - k') := by
          apply UInt64.toNat_inj.mp
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [u64_add_toNat_noWrap (by rw [u64_ofNat_small_nv _ (by omega)]; omega)]
          rw [u64_ofNat_small_nv _ (by omega), u64_ofNat_small_nv _ (by omega)]
          omega
        rw [hNxt]
        exact ih (by omega)
    exact hGen 7 (Nat.le_refl 7)
  rw [checkAllLegsFreshLoop, dite_eq_right (by decide)]
  have hGetAct0 : Leg.get_active (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 1 st := by
    change SvmStep.ok (Leg.read st _).active st = _
    rw [hLeg0, hAct]
  have hGetSide0 : Leg.get_side (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok SIDE_LONG st := by
    change SvmStep.ok (Leg.read st _).side st = _
    rw [hLeg0, hSide]
  have hGetSlot0 : Leg.get_lastRefreshSlot (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 1 st := by
    change SvmStep.ok (Leg.read st _).lastRefreshSlot st = _
    rw [hLeg0, hSlot]
  rw [bind_ok_nv hGetAct0]
  dsimp only
  rw [ite_eq_left (by decide), bind_ok_nv hGetSide0, ite_eq_left (by decide),
    bind_ok_nv hGetSlot0, bind_ok_nv (require_succeeds _ _ _ (by decide))]
  have hVerify : ∃ t, verifyLegMktFresh (S.slots.dataPtr pSlot.val) (legPtrAt (S.slots.dataPtr pSlot.val) 0)
      fc 1 rl st = .ok () t ∧ StackStep st t 40 ∧ MemStackOr st t (fun _ => False) := by
    unfold verifyLegMktFresh
    have hG1 : FreshCtx.get_progId fc st = .ok S.slots.progIdPtr st := by
      change SvmStep.ok (st.readU64 (fc + FreshCtx.progIdOff)) st = _
      rw [hFcPid]
    have hG2 : FreshCtx.get_mktArr fc st = .ok mktArr st := by
      change SvmStep.ok (st.readU64 (fc + FreshCtx.mktArrOff)) st = _
      rw [hFcArr]
    have hG3 : FreshCtx.get_nArr fc st = .ok 1 st := by
      change SvmStep.ok (st.readU64 (fc + FreshCtx.nArrOff)) st = _
      rw [hFcNArr]
    have hG4 : FreshCtx.get_trailStart fc st = .ok (st.readU64 (fc + FreshCtx.trailStartOff)) st := rfl
    have hG5 : FreshCtx.get_trailCnt fc st = .ok (st.readU64 (fc + FreshCtx.trailCntOff)) st := rfl
    rw [bind_ok_nv hG1, bind_ok_nv hG2, bind_ok_nv hG3, bind_ok_nv hG4, bind_ok_nv hG5,
      ite_eq_left (by decide)]
    have hFind1 : findMktInArrLoop mktArr (legPtrAt (S.slots.dataPtr pSlot.val) 0 + Leg.marketOff) 0 1 st =
        .ok (S.slots.slotPtr 1) st := by
      rw [findMktInArrLoop, dite_eq_left (by decide)]
      have hLd0 : loadU64 mktArr (0 * 8) st = .ok (S.slots.slotPtr 1) st := by
        change SvmStep.ok (st.readU64 (mktArr + 0)) st = _
        rw [hArr0]
      have hPkEq : pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 1))
          (legPtrAt (S.slots.dataPtr pSlot.val) 0 + Leg.marketOff) st = .ok true st := by
        apply (pubkeyEq_ok_iff ..).mpr
        have hLKey : readPubkey st (legPtrAt (S.slots.dataPtr pSlot.val) 0 + Leg.marketOff) = L0.market := by
          change (Leg.read st (legPtrAt (S.slots.dataPtr pSlot.val) 0)).market = _
          rw [hLeg0]
        exact ⟨by rw [hMktKey, hLKey]; exact (decide_eq_true rfl).symm, rfl⟩
      rw [bind_ok_nv hLd0, bind_ok_nv hPkEq]
      rfl
    have hSlot1Ne0 : S.slots.slotPtr 1 ≠ 0 := by
      have hLo : ACC_MEM_LO.toNat + 8 ≤ (S.slots.slotPtr 1).toNat := by
        have hAt := S.slots.validInput.accPtr_toNat (k := 1) (by
          rw [TxSlotBundle.specs, txAccSpecs_length]
          omega)
        have hEq : S.slots.slotPtr 1 = accPtr ACC_MEM_LO S.slots.specs 1 := rfl
        rw [hEq, hAt]
        omega
      intro hZ
      rw [hZ] at hLo
      exact (by decide : ¬ ACC_MEM_LO.toNat + 8 ≤ (0 : UInt64).toNat) hLo
    rw [bind_ok_nv hFind1]
    dsimp only
    rw [ite_eq_left (bne_iff_ne.mpr hSlot1Ne0),
      bind_ok_nv (rfl : (pure (S.slots.slotPtr 1) : SolanaM Ptr) st = SvmStep.ok (S.slots.slotPtr 1) st)]
    rw [bind_ok_nv (require_succeeds _ _ _ (bne_iff_ne.mpr hSlot1Ne0))]
    unfold verifyLegFreshAgainstMkt
    rw [bind_ok_nv ((requireKeyEq_ok_iff ..).mpr ⟨hMktOwn, rfl⟩)]
    have hDl1 : AccountView.dataLen (S.slots.slotPtr 1) st = .ok Market.size st := by
      change SvmStep.ok (st.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)) st = _
      rw [hMktLen]
    have hMag1 : Market.get_magic (AccountView.dataPtr (S.slots.slotPtr 1)) st = .ok MAGIC_MARKET st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).magic st = _
      rw [hMktRd, hMag]
    have hKSide1 : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.kLongOff st = .ok M.kLong st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).kLong st = _
      rw [hMktRd]
    have hEntK1 : Leg.get_entryK (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok M.kLong st := by
      change SvmStep.ok (Leg.read st _).entryK st = _
      rw [hLeg0, hEntK]
    have hBk1 : Leg.get_bankruptMark (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 0 st := by
      change SvmStep.ok (Leg.read st _).bankruptMark st = _
      rw [hLeg0, hBk]
    have hLO1 : Market.get_lastOracleSlot (AccountView.dataPtr (S.slots.slotPtr 1)) st = .ok 1 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).lastOracleSlot st = _
      rw [hMktRd, hLastO]
    have hPO1 : Leg.get_postOracle (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 1 st := by
      change SvmStep.ok (Leg.read st _).postOracle st = _
      rw [hLeg0, hPost]
    have hRB1 : Leg.get_rawBasis (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 1_000_000 st := by
      change SvmStep.ok (Leg.read st _).rawBasis st = _
      rw [hLeg0, hRaw]
    have hOi1 : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.oiLongOff st = .ok 2_000_000 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).oiLong st = _
      rw [hMktRd, hOiL]
    have hRw1 : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.rawBasisLongOff st = .ok 2_000_000 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).rawBasisLong st = _
      rw [hMktRd, hRawL]
    have hMk1 : Market.get_markPrice (AccountView.dataPtr (S.slots.slotPtr 1)) st = .ok 1_000_000 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).markPrice st = _
      rw [hMktRd, hMark]
    have hMmB1 : Market.get_mmBps (AccountView.dataPtr (S.slots.slotPtr 1)) st = .ok 2800 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).mmBps st = _
      rw [hMktRd, hMmBps]
    have hMinM1 : Market.get_minMm (AccountView.dataPtr (S.slots.slotPtr 1)) st = .ok 100 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).minMm st = _
      rw [hMktRd, hMinMm]
    have hImB1 : Market.get_imBps (AccountView.dataPtr (S.slots.slotPtr 1)) st = .ok 5000 st := by
      change SvmStep.ok (Market.read st (S.slots.dataPtr 1)).imBps st = _
      rw [hMktRd, hImBps]
    rw [bind_ok_nv hDl1, bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv hMag1, bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv hGetSide0, ite_eq_left (by decide), bind_ok_nv hKSide1,
      bind_ok_nv hEntK1, bind_ok_nv hBk1, ite_eq_left (by simp),
      bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv (require_succeeds _ _ _ (beq_iff_eq.mpr rfl)),
      bind_ok_nv hLO1, bind_ok_nv hPO1, bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv hRB1, ite_eq_left (by decide), bind_ok_nv hOi1, ite_eq_left (by decide), bind_ok_nv hRw1,
      bind_ok_nv hMk1, bind_ok_nv hMmB1, bind_ok_nv hMinM1, bind_ok_nv hImB1]
    have hEffOk : effQtyCeil 1_000_000 2_000_000 2_000_000 st = .ok 1_000_000 st := by
      unfold effQtyCeil
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      rfl
    rw [bind_ok_nv hEffOk]
    obtain ⟨n0, sM, hMmRun⟩ := marginAdlFloor_ok 1_000_000 2_000_000 2_000_000 1_000_000 2800 100
      ⟨Nat.le_trans (by decide) hRoom.1, hRoom.2⟩ (by decide) (by unfold marginReqNat adlDustNat; decide)
    obtain ⟨hn0Nat, hStM, hMemM, _⟩ := computeMarginWithAdlFloor_spec
      ⟨Nat.le_trans (by decide) hRoom.1, hRoom.2⟩ hMmRun
    have hn0Eq : n0 = 280_000 := UInt64.toNat_inj.mp (hn0Nat.trans (by unfold marginAdlFloorNat; decide))
    subst hn0Eq
    rw [bind_ok_nv hMmRun]
    have hMStM : MemStackOr st sM (fun _ => False) := hMemM
    have hSpL0 := portfolioLayout.slot_spanValid
      (portfolioLayout.frame_of_spanValid ((S.facts pSlot.val pSlot.isLt).spanValid hpFit))
      (idx := 0) (by decide)
    have hLeg0M : Leg.read sM (legPtrAt (S.slots.dataPtr pSlot.val) 0) = L0 :=
      (Leg.read_eq_of_mem_agree hSpL0 fun x hx =>
        (hMStM x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpL0.1 hx.1), id⟩)).symm).trans hLeg0
    have hGetCmmM : Leg.get_cachedMm (legPtrAt (S.slots.dataPtr pSlot.val) 0) sM = .ok 280_000 sM := by
      change SvmStep.ok (Leg.read sM _).cachedMm sM = _
      rw [hLeg0M, hCmm]
    rw [bind_ok_nv hGetCmmM, bind_ok_nv (require_succeeds _ _ _ (by decide))]
    cases rl with
    | false =>
      have hStM1 := hStM.1
      exact ⟨sM, rfl, ⟨by omega, hStM.2⟩, hMStM⟩
    | true =>
      have hR1 := hRoom.1
      have hStM1 := hStM.1
      have hRoomM : StackRoom sM 16 := ⟨by omega, Nat.le_trans hStM.2 hRoom.2⟩
      obtain ⟨n1, sI, hImRun⟩ := marginAdlFloor_ok 1_000_000 2_000_000 2_000_000 1_000_000 5000 100
        hRoomM (by decide) (by unfold marginReqNat adlDustNat; decide)
      obtain ⟨hn1Nat, hStI, hMemI, _⟩ := computeMarginWithAdlFloor_spec hRoomM hImRun
      have hn1Eq : n1 = 500_000 := UInt64.toNat_inj.mp (hn1Nat.trans (by unfold marginAdlFloorNat; decide))
      subst hn1Eq
      have hMStI : MemStackOr st sI (fun _ => False) := hMStM.trans_same hMemI
      have hLeg0I : Leg.read sI (legPtrAt (S.slots.dataPtr pSlot.val) 0) = L0 :=
        (Leg.read_eq_of_mem_agree hSpL0 fun x hx =>
          (hMStI x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSpL0.1 hx.1), id⟩)).symm).trans hLeg0
      have hGetCimI : Leg.get_cachedIm (legPtrAt (S.slots.dataPtr pSlot.val) 0) sI = .ok 500_000 sI := by
        change SvmStep.ok (Leg.read sI _).cachedIm sI = _
        rw [hLeg0I, hCim]
      have hStI1 := hStI.1
      rw [ite_eq_left rfl, bind_ok_nv hImRun, bind_ok_nv hGetCimI, require_succeeds _ _ _ (by decide)]
      exact ⟨sI, rfl, ⟨by omega, Nat.le_trans hStI.2 hStM.2⟩, hMStI⟩
  obtain ⟨t, hVerOk, hStVer, hMemVer⟩ := hVerify
  cases rl with
  | false =>
    rw [ite_eq_right (by decide), ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok_nv hVerOk]
    exact ⟨t, hTail t hMemVer, hStVer, hMemVer⟩
  | true =>
    have hGetBk : Leg.get_bankruptMark (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 0 st := by
      change SvmStep.ok (Leg.read st _).bankruptMark st = _
      rw [hLeg0, hBk]
    have hGetLk : Leg.get_lockedMm (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok L0.lockedMm st := by
      change SvmStep.ok (Leg.read st _).lockedMm st = _
      rw [hLeg0]
    have hGetCm : Leg.get_cachedMm (legPtrAt (S.slots.dataPtr pSlot.val) 0) st = .ok 280_000 st := by
      change SvmStep.ok (Leg.read st _).cachedMm st = _
      rw [hLeg0, hCmm]
    rw [ite_eq_left rfl, bind_ok_nv hGetBk, bind_ok_nv hGetLk, bind_ok_nv hGetCm,
      bind_ok_nv (require_succeeds _ _ _ (by
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
        exact hRl rfl)),
      ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok_nv hVerOk]
    exact ⟨t, hTail t hMemVer, hStVer, hMemVer⟩

/-! ### 5. Shared Op 12 Prefix & Mode-0 Bankrupt Solvency / ADL Forward Proof -/

open Lean in
local elab "liq_nv_priv% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))

theorem liq_prefix_fwd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    {mode : UInt8} (hMode : mode ≤ 1)
    (hIxSz : ix.size = 10) (hIx1 : byteArrayRead ix 1 = mode) (hIx2 : byteArrayReadU64 ix 2 = 0)
    (hSlot1 : c.slot = 1)
    (hWr0 : ms[0].isWritable = true) (hWr1 : ms[1].isWritable = true) (hWr2 : ms[2].isWritable = true)
    (hOwn0 : (S.slots.acct ⟨0, by omega⟩).owner = pid)
    (hOwn1 : (S.slots.acct ⟨1, by omega⟩).owner = pid)
    (hOwn2 : (S.slots.acct ⟨2, by omega⟩).owner = pid)
    (hOwn4 : (S.slots.acct ⟨4, by omega⟩).owner = splTokenProgId)
    (hOwn5 : (S.slots.acct ⟨5, by omega⟩).owner = splTokenProgId)
    (hTokKey : ms[6].key = splTokenProgId)
    (hLiqNeV : ms[3].key ≠ ms[5].key)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    {D0 : Dex} {M0 : Market} {H0 : PortfolioHeader} {L0 : Leg}
    (hD0 : Dex.readBytes (S.slots.acct ⟨0, by omega⟩).data = D0)
    (hM0 : Market.readBytes (S.slots.acct ⟨1, by omega⟩).data = M0)
    (hH0 : PortfolioHeader.readBytes (S.slots.acct ⟨2, by omega⟩).data = H0)
    (hL0 : legAt (S.slots.acct ⟨2, by omega⟩).data 0 = L0)
    (hChecks : D0.magic = MAGIC_DEX ∧ D0.quoteMint = ms[4].key ∧ D0.vaultPda = ms[5].key ∧
      M0.magic = MAGIC_MARKET ∧ M0.dex = ms[0].key ∧ M0.status = STATUS_ACTIVE ∧
      M0.lastOracleSlot = 1 ∧ M0.maxStaleness = 10 ∧ M0.marketId = 0 ∧ M0.oiLong = 2_000_000 ∧
      H0.magic = MAGIC_PORTFOLIO ∧ H0.dex = ms[0].key ∧
      L0.active = 1 ∧ L0.marketId = 0 ∧ L0.market = ms[1].key ∧
      L0.side = SIDE_LONG ∧ L0.rawBasis = 1_000_000) :
    ∃ sClk,
      sClk.stackSp = S.slots.sPre.stackSp - 40 ∧
      MemStackOr S.slots.sPre sClk (fun _ => False) ∧
      StackRoom sClk 512 ∧
      Ctx S.slots.sPre sClk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0) D0 M0 H0 L0 ∧
      (∀ (K : AccountView → AccountView → AccountView → AccountView → AccountView → AccountView →
          AccountView → Ptr → UInt64 → UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt8 → UInt64 → SolanaM Unit),
        (do
          let (dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ixS, progId) ←
            LiquidateBaseAccs.unpack ACC_MEM_LO
          let n ← Input.numAccounts ACC_MEM_LO
          let m ← loadOptU8 ixS.ptr ixS.len 1
          SolanaM.require (m <= 1) PErr.invalidParams
          let reqQty ← loadOptU64 ixS.ptr ixS.len 2
          (liq_nv_priv% checkDexMarketPortfolio) dex mkt pfl progId
          let dData := AccountView.dataPtr dex
          let mData := AccountView.dataPtr mkt
          let fData := AccountView.dataPtr pfl
          Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
          PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch
          checkDexVaultAndMint dData mint vaultPda tokProg
          requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
          SolanaM.require ((← Market.get_status mData) == STATUS_ACTIVE) PErr.invalidStatus
          let curSlot ← Kernels.getClockSlot
          checkOracleFresh mData curSlot
          let mid ← Market.get_marketId mData
          let slotIdx ← findLegLoop fData mid 0
          SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
          let lp := legPtrAt fData slotIdx
          Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
          let side ← Leg.get_side lp
          let rawB ← Leg.get_rawBasis lp
          SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
          let oiSide0 ← loadU64 mData (if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
          SolanaM.require (oiSide0 > 0) PErr.adlHaircutActive
          K dex mkt pfl liqTok mint vaultPda tokProg progId n m reqQty curSlot mid slotIdx side rawB)
          S.slots.sPre =
        K (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2) (S.slots.slotPtr 3)
          (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) S.slots.progIdPtr
          (UInt64.ofNat ms.length) mode 0 1 0 0 SIDE_LONG 1_000_000 sClk) := by
  obtain ⟨hDMag, hDMint, hDVault, hMMag, hMDex, hMStat, hMLastO, hMMaxS, hMMid, hMOiL,
    hHMag, hHDex, hLAct, hLMid, hLMkt, hLSide, hLRaw⟩ := hChecks
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := Nat.le_of_eq hSz0.symm
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by omega⟩).data.size := Nat.le_of_eq hSz1.symm
  have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by omega⟩).data.size := Nat.le_of_eq hSz2.symm
  have pf := mk_pframe S hLen hFitD hFitM hFitP
  have hPF0 := pf.leg (i := 0) (by decide)
  have hDR : Dex.read S.slots.sPre (S.slots.dataPtr 0) = D0 :=
    (Dex.readBytes_eq_read_pre S.slots (S.nonDup ⟨0, by omega⟩) hFitD).symm.trans hD0
  have hMR : Market.read S.slots.sPre (S.slots.dataPtr 1) = M0 :=
    (Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨1, by omega⟩) hFitM).symm.trans hM0
  have hHR : PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2) = H0 :=
    (PortfolioHeader.readBytes_eq_read_pre S.slots (S.nonDup ⟨2, by omega⟩)
      (Nat.le_trans (by decide) hFitP)).symm.trans hH0
  have hLR : Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) = L0 :=
    ((portfolioLayout.readBytes_pre S.slots (i := ⟨2, by omega⟩) (S.nonDup ⟨2, by omega⟩) hFitP).2.1 0
      (by decide)).symm.trans hL0
  obtain ⟨sClk, hClkOk, hClkSp, hClkMem, hClkRoom⟩ := getClockSlot_sPre_ok S
  have cClk : Ctx S.slots.sPre sClk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D0 M0 H0 L0 :=
    ⟨(Dex.read_eq_of_mem_agree pf.vd fun x hx =>
        (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans pf.vd.1 hx.1), id⟩)).symm).trans hDR,
      (Market.read_eq_of_mem_agree pf.vm fun x hx =>
        (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans pf.vm.1 hx.1), id⟩)).symm).trans hMR,
      (PortfolioHeader.read_eq_of_mem_agree hPF0.vp fun x hx =>
        (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hPF0.vp.1 hx.1), id⟩)).symm).trans hHR,
      (Leg.read_eq_of_mem_agree hPF0.vl fun x hx =>
        (hClkMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hPF0.vl.1 hx.1), id⟩)).symm).trans hLR,
      hClkMem.weaken fun _ h => False.elim h⟩
  refine ⟨sClk, hClkSp, hClkMem, hClkRoom, cClk, fun K => ?_⟩
  have hNum : Input.numAccounts ACC_MEM_LO S.slots.sPre = .ok (UInt64.ofNat ms.length) S.slots.sPre := by
    unfold Input.numAccounts
    change SvmStep.ok (S.slots.sPre.readU64 ACC_MEM_LO) S.slots.sPre = _
    rw [S.slots.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length]
  have hIxLen : (TxBuilderAuto.ixSlice S.slots).len = 10 := by
    change UInt64.ofNat ix.size = 10
    rw [hIxSz]
    rfl
  have hModeRd : loadOptU8 (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len 1
      S.slots.sPre = .ok mode S.slots.sPre := by
    unfold loadOptU8
    rw [hIxLen, ite_eq_left (by decide)]
    change SvmStep.ok (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)) S.slots.sPre = _
    rw [(S.ixByte 1 (by rw [hIxSz]; decide)).trans hIx1]
  have hReqRd : loadOptU64 (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len 2
      S.slots.sPre = .ok 0 S.slots.sPre := by
    unfold loadOptU64
    rw [hIxLen, ite_eq_left (by decide)]
    change SvmStep.ok (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 2)) S.slots.sPre = _
    rw [(S.ixWord 2 (by rw [hIxSz]; decide)).trans hIx2]
  have hChk3 : (liq_nv_priv% checkDexMarketPortfolio) (S.slots.slotPtr 0) (S.slots.slotPtr 1)
      (S.slots.slotPtr 2) S.slots.progIdPtr S.slots.sPre = .ok () S.slots.sPre := by
    change (do
      requireWritable (S.slots.slotPtr 0)
      requireWritable (S.slots.slotPtr 1)
      requireWritable (S.slots.slotPtr 2)
      checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
      checkOwnedMagic (S.slots.slotPtr 1) S.slots.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
      checkOwnedMagic (S.slots.slotPtr 2) S.slots.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic)
      S.slots.sPre = .ok () S.slots.sPre
    have hW0 : (requireWritable (S.slots.slotPtr 0)) S.slots.sPre = .ok () S.slots.sPre :=
      (requireWritable_ok_iff ..).mpr ⟨f0.writable_ne (S.metaWritable ⟨0, by omega⟩ hWr0), rfl⟩
    have hW1 : (requireWritable (S.slots.slotPtr 1)) S.slots.sPre = .ok () S.slots.sPre :=
      (requireWritable_ok_iff ..).mpr ⟨f1.writable_ne (S.metaWritable ⟨1, by omega⟩ hWr1), rfl⟩
    have hW2 : (requireWritable (S.slots.slotPtr 2)) S.slots.sPre = .ok () S.slots.sPre :=
      (requireWritable_ok_iff ..).mpr ⟨f2.writable_ne (S.metaWritable ⟨2, by omega⟩ hWr2), rfl⟩
    have hM0Ok := checkOwnedMagic_ok_nv (mg := MAGIC_DEX) (err := PErr.invalidMagic)
      (f0.owned hOwn0)
      ((f0.dataLen.trans (congrArg UInt64.ofNat hSz0)).trans UInt64.ofNat_toNat)
      (by
        have h := congrArg Dex.magic hDR
        change S.slots.sPre.readU32 (S.slots.dataPtr 0 + Dex.magicOff) = D0.magic at h
        rw [show Dex.magicOff = 0 from rfl, u64_add_0] at h
        exact h.trans hDMag)
    have hM1Ok := checkOwnedMagic_ok_nv (mg := MAGIC_MARKET) (err := PErr.invalidMagic)
      (f1.owned hOwn1)
      ((f1.dataLen.trans (congrArg UInt64.ofNat hSz1)).trans UInt64.ofNat_toNat)
      (by
        have h := congrArg Market.magic hMR
        change S.slots.sPre.readU32 (S.slots.dataPtr 1 + Market.magicOff) = M0.magic at h
        rw [show Market.magicOff = 0 from rfl, u64_add_0] at h
        exact h.trans hMMag)
    have hM2Ok := checkOwnedMagic_ok_nv (mg := MAGIC_PORTFOLIO) (err := PErr.invalidMagic)
      (f2.owned hOwn2)
      ((f2.dataLen.trans (congrArg UInt64.ofNat hSz2)).trans UInt64.ofNat_toNat)
      (by
        have h := congrArg PortfolioHeader.magic hHR
        change S.slots.sPre.readU32 (S.slots.dataPtr 2 + PortfolioHeader.magicOff) = H0.magic at h
        rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at h
        exact h.trans hHMag)
    rw [bind_ok_nv hW0, bind_ok_nv hW1, bind_ok_nv hW2, bind_ok_nv hM0Ok, bind_ok_nv hM1Ok]
    exact hM2Ok
  have hMDexOk : Market.require_dex (AccountView.dataPtr (S.slots.slotPtr 1))
      (AccountView.keyPtr (S.slots.slotPtr 0)) PErr.dexMismatch S.slots.sPre = .ok () S.slots.sPre := by
    unfold Market.require_dex
    apply (requireKeyEq_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have h := congrArg Market.dex hMR
    exact (h.trans hMDex).trans f0.key.symm
  have hPDexOk : PortfolioHeader.require_dex (AccountView.dataPtr (S.slots.slotPtr 2))
      (AccountView.keyPtr (S.slots.slotPtr 0)) PErr.dexMismatch S.slots.sPre = .ok () S.slots.sPre := by
    unfold PortfolioHeader.require_dex
    apply (requireKeyEq_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have h := congrArg PortfolioHeader.dex hHR
    exact (h.trans hHDex).trans f0.key.symm
  have hVaultMintOk : checkDexVaultAndMint (AccountView.dataPtr (S.slots.slotPtr 0))
      (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkDexVaultAndMint checkTokenProg
    have hN6 : AccountView.requireNonDup (S.slots.slotPtr 6) PErr.aliasedAccounts S.slots.sPre =
        .ok () S.slots.sPre := (AccountView.requireNonDup_ok_iff ..).mpr ⟨f6.marker, rfl⟩
    have hN4 : AccountView.requireNonDup (S.slots.slotPtr 4) PErr.aliasedAccounts S.slots.sPre =
        .ok () S.slots.sPre := (AccountView.requireNonDup_ok_iff ..).mpr ⟨f4.marker, rfl⟩
    have hN5 : AccountView.requireNonDup (S.slots.slotPtr 5) PErr.aliasedAccounts S.slots.sPre =
        .ok () S.slots.sPre := (AccountView.requireNonDup_ok_iff ..).mpr ⟨f5.marker, rfl⟩
    have hTokOk : Token2022.checkTokenOr2022ProgWithErr (S.slots.slotPtr 6) PErr.invalidTokenProg
        S.slots.sPre = .ok () S.slots.sPre :=
      (LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr
        ⟨rfl, Or.inl (f6.key.trans hTokKey)⟩
    have hMintEq : requireKeyEq (AccountView.keyPtr (S.slots.slotPtr 4))
        (Dex.ptr_quoteMint (AccountView.dataPtr (S.slots.slotPtr 0)))
        PErr.mintMismatch S.slots.sPre = .ok () S.slots.sPre := by
      apply (requireKeyEq_ok_iff ..).mpr
      exact ⟨f4.key.trans ((congrArg Dex.quoteMint hDR).trans hDMint).symm, rfl⟩
    have hVaultEq : requireKeyEq (AccountView.keyPtr (S.slots.slotPtr 5))
        (Dex.ptr_vaultPda (AccountView.dataPtr (S.slots.slotPtr 0)))
        PErr.vaultMismatch S.slots.sPre = .ok () S.slots.sPre := by
      apply (requireKeyEq_ok_iff ..).mpr
      exact ⟨f5.key.trans ((congrArg Dex.vaultPda hDR).trans hDVault).symm, rfl⟩
    have hMintOwn : requireKeyEq (AccountView.ownerPtr (S.slots.slotPtr 4)) (AccountView.keyPtr (S.slots.slotPtr 6))
        PErr.invalidTokenProg S.slots.sPre = .ok () S.slots.sPre := by
      apply (requireKeyEq_ok_iff ..).mpr
      exact ⟨(f4.owner.trans hOwn4).trans (f6.key.trans hTokKey).symm, rfl⟩
    have hVaultOwn : requireKeyEq (AccountView.ownerPtr (S.slots.slotPtr 5)) (AccountView.keyPtr (S.slots.slotPtr 6))
        PErr.invalidTokenProg S.slots.sPre = .ok () S.slots.sPre := by
      apply (requireKeyEq_ok_iff ..).mpr
      exact ⟨(f5.owner.trans hOwn5).trans (f6.key.trans hTokKey).symm, rfl⟩
    rw [bind_ok_nv hN6, bind_ok_nv hN4, bind_ok_nv hN5, bind_ok_nv hTokOk,
      bind_ok_nv hMintEq, bind_ok_nv hVaultEq, bind_ok_nv hMintOwn]
    exact hVaultOwn
  have hNeV : requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 3)) (AccountView.keyPtr (S.slots.slotPtr 5))
      PErr.aliasedAccounts S.slots.sPre = .ok () S.slots.sPre :=
    (requireKeyNe_ok_iff ..).mpr ⟨by
      change accKey S.slots.sPre (S.slots.slotPtr 3) ≠ accKey S.slots.sPre (S.slots.slotPtr 5)
      rw [f3.key, f5.key]
      exact hLiqNeV, rfl⟩
  have hStatOk : Market.get_status (AccountView.dataPtr (S.slots.slotPtr 1)) S.slots.sPre =
      .ok STATUS_ACTIVE S.slots.sPre := by
    change SvmStep.ok (Market.read S.slots.sPre (S.slots.dataPtr 1)).status S.slots.sPre = _
    rw [hMR, hMStat]
  have hClk1 : Kernels.getClockSlot S.slots.sPre = .ok 1 sClk := hSlot1 ▸ hClkOk
  have hFreshOk : checkOracleFresh (AccountView.dataPtr (S.slots.slotPtr 1)) 1 sClk = .ok () sClk := by
    unfold checkOracleFresh
    have h1 : Market.get_lastOracleSlot (AccountView.dataPtr (S.slots.slotPtr 1)) sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk (S.slots.dataPtr 1)).lastOracleSlot sClk = _
      rw [cClk.rm, hMLastO]
    have h2 : Market.get_maxStaleness (AccountView.dataPtr (S.slots.slotPtr 1)) sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk (S.slots.dataPtr 1)).maxStaleness sClk = _
      rw [cClk.rm, hMMaxS]
    rw [bind_ok_nv h1, bind_ok_nv h2]
    exact require_succeeds _ _ _ (by decide)
  have hMidOk : Market.get_marketId (AccountView.dataPtr (S.slots.slotPtr 1)) sClk = .ok 0 sClk := by
    change SvmStep.ok (Market.read sClk (S.slots.dataPtr 1)).marketId sClk = _
    rw [cClk.rm, hMMid]
  have hFind0 : findLegLoop (AccountView.dataPtr (S.slots.slotPtr 2)) 0 0 sClk = .ok 0 sClk := by
    rw [findLegLoop, dite_eq_right (by decide)]
    have hA : Leg.get_active (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sClk = .ok 1 sClk := by
      change SvmStep.ok (Leg.read sClk (legPtrAt (S.slots.dataPtr 2) 0)).active sClk = _
      rw [cClk.rl, hLAct]
    have hM : Leg.get_marketId (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sClk = .ok 0 sClk := by
      change SvmStep.ok (Leg.read sClk (legPtrAt (S.slots.dataPtr 2) 0)).marketId sClk = _
      rw [cClk.rl, hLMid]
    rw [bind_ok_nv hA, ite_eq_left (by decide), bind_ok_nv hM, ite_eq_left (by decide)]
    rfl
  have hReqMkt : Leg.require_market (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0)
      (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.marketMismatch sClk = .ok () sClk := by
    unfold Leg.require_market
    apply (requireKeyEq_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have hLKey : readPubkey sClk (legPtrAt (S.slots.dataPtr 2) 0 + Leg.marketOff) = ms[1].key := by
      change (Leg.read sClk (legPtrAt (S.slots.dataPtr 2) 0)).market = _
      rw [cClk.rl, hLMkt]
    have hMKey : readPubkey sClk (AccountView.keyPtr (S.slots.slotPtr 1)) = ms[1].key :=
      ((S.slots.hdr_unchanged_of_inDirtyDataSlots (dirty := [])
        (hClkMem.weaken fun _ h => False.elim h) (S.nonDup ⟨1, by omega⟩)).readPubkey
        (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by omega⟩))
        (off := ABI.accKeyOffset) (by decide)).symm.trans f1.key
    exact hLKey.trans hMKey.symm
  have hSideOk : Leg.get_side (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sClk =
      .ok SIDE_LONG sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt (S.slots.dataPtr 2) 0)).side sClk = _
    rw [cClk.rl, hLSide]
  have hRawOk : Leg.get_rawBasis (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sClk =
      .ok 1_000_000 sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt (S.slots.dataPtr 2) 0)).rawBasis sClk = _
    rw [cClk.rl, hLRaw]
  have hOiOk : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.oiLongOff sClk =
      .ok 2_000_000 sClk := by
    change SvmStep.ok (Market.read sClk (S.slots.dataPtr 1)).oiLong sClk = _
    rw [cClk.rm, hMOiL]
  rw [bind_ok_nv (liq_unpack_ok S hLen)]
  dsimp only
  rw [bind_ok_nv hNum, bind_ok_nv hModeRd,
    bind_ok_nv (require_succeeds _ _ _ (decide_eq_true hMode)),
    bind_ok_nv hReqRd, bind_ok_nv hChk3, bind_ok_nv hMDexOk, bind_ok_nv hPDexOk,
    bind_ok_nv hVaultMintOk, bind_ok_nv hNeV, bind_ok_nv hStatOk,
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv hClk1, bind_ok_nv hFreshOk, bind_ok_nv hMidOk, bind_ok_nv hFind0,
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv hReqMkt, bind_ok_nv hSideOk, bind_ok_nv hRawOk,
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    ite_eq_left (by decide), bind_ok_nv hOiOk,
    bind_ok_nv (require_succeeds _ _ _ (by decide))]

theorem subU64At_exact {p off cur d err : UInt64} {s : SvmState}
    (hCur : s.readU64 (p + off) = cur) (hLe : d ≤ cur) :
    subU64At p off d err s = .ok (cur - d) (s.writeU64 (p + off) (cur - d)) := by
  unfold subU64At
  have hLd : loadU64 p off s = .ok cur s := by
    change SvmStep.ok (s.readU64 (p + off)) s = _
    rw [hCur]
  have hSub : checkedSub64 cur d err s = .ok (cur - d) s := by
    unfold checkedSub64
    rw [bind_ok_nv (require_succeeds _ _ _ (decide_eq_true hLe))]
    rfl
  rw [bind_ok_nv hLd, bind_ok_nv hSub]
  rfl

theorem addU64AtErr_exact {p off cur d res err : UInt64} {s : SvmState}
    (hCur : s.readU64 (p + off) = cur) (hFit : cur.toNat + d.toNat < 2 ^ 64) (hRes : cur + d = res) :
    addU64AtErr p off d err s = .ok res (s.writeU64 (p + off) res) := by
  have h1 : (s.readU64 (p + off)).toNat + d.toNat < 2 ^ 64 := hCur ▸ hFit
  have h2 := (addU64AtErr_ok_iff p off d err (s.readU64 (p + off) + d) s
    (s.writeU64 (p + off) (s.readU64 (p + off) + d))).mpr ⟨h1, rfl, u64_add_toNat_noWrap h1, rfl⟩
  rw [hCur, hRes] at h2
  exact h2

theorem liq_progId_eq_of_dirty {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {dirty : List Nat}
    {s : SvmState} (hDirty : MemStackOr S.slots.sPre s (S.slots.inDirtyDataSlots dirty)) :
    readPubkey s S.slots.progIdPtr = readPubkey S.slots.sPre S.slots.progIdPtr := by
  refine LinkedCpiAuto.readPubkey_progId_of_outside_slots S.slots.validInput fun x hx => ?_
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine hDirty x (not_or.mpr ⟨by omega, ?_⟩)
  rintro ⟨j, -, hIn⟩
  have hj : j.val < S.slots.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact j.isLt
  have hnd := S.nonDup j
  have hSlot := S.slots.validInput.slotsValid j.val hj
  have info := S.slots.slot_info hnd
  have hNd : (S.slots.specs[j.val]'hj).isDup = false := S.slots.hNonDup j hnd
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hlen : (S.slots.specs[j.val]'hj).dataLen.toNat = (S.slots.acct j).data.size := by
    rw [hSlot.2.2.2.2.2.2.2.1.symm.trans info.2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  have bound := accStride_bounds _ hSlot.2.2.2.2.2.2.2.2
  have hStr : 88 + (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (S.slots.specs[j.val]'hj).stride.toNat := by
    unfold SerializedAccSpec.stride
    simp only [hNd, Bool.false_eq_true, ↓reduceIte]
    dsimp only at bound
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    omega
  have hAt := S.slots.validInput.accPtr_toNat (Nat.le_of_lt hj)
  have hTot := accOffsetNat_add_stride_le_total hj
  have hNW := S.slots.validInput.noWrap
  have hDO : ABI.accDataOffset.toNat = 88 := rfl
  have hDataOff : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
    u64_add_toNat_noWrap (by
      change (S.slots.slotPtr j.val).toNat + ABI.accDataOffset.toNat < 2 ^ 64
      have hSP : (S.slots.slotPtr j.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat S.slots.specs j.val := hAt
      omega)
  have hIn2 : (S.slots.dataPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (S.slots.dataPtr j.val).toNat + ((S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) :=
    hIn.2
  have hSP : (S.slots.slotPtr j.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat S.slots.specs j.val := hAt
  omega

theorem liq_build_freshCtx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (_hLen : 7 ≤ ms.length)
    {sSet : SvmState} (hRoom : StackRoom sSet 64) :
    let mktArr := sSet.stackSp - 8
    let fc := mktArr - 40
    let sA1 := ({ sSet with stackSp := mktArr }).writeU64 (mktArr + 0) (S.slots.slotPtr 1)
    ∃ sFc,
      stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr } ∧
      (do
        let f ← stackAlloc 40
        storeU64 f 0 S.slots.progIdPtr
        storeU64 f 8 mktArr
        storeU64 f 16 1
        storeU64 f 24 0
        storeU64 f 32 0
        pure f) sA1 = .ok fc sFc ∧
      sFc.stackSp = fc ∧
      fc.toNat = sSet.stackSp.toNat - 48 ∧
      fc ≠ 0 ∧
      MemStackOr sSet sFc (fun _ => False) ∧
      sFc.readU64 (fc + FreshCtx.progIdOff) = S.slots.progIdPtr ∧
      sFc.readU64 (fc + FreshCtx.mktArrOff) = mktArr ∧
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFc.readU64 (mktArr + 0) = S.slots.slotPtr 1 := by
  have hSpGe : 64 ≤ sSet.stackSp.toNat := hRoom.1
  have hSpLe : sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRoom.2
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  let mktArr := sSet.stackSp - 8
  have hMktNat : mktArr.toNat = sSet.stackSp.toNat - 8 := by
    have h := UInt64.toNat_sub_of_le sSet.stackSp 8 (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [h8] at h
    exact h
  let fc := mktArr - 40
  have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
    have h := UInt64.toNat_sub_of_le mktArr 40 (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [h40, hMktNat] at h
    omega
  let sA1 := ({ sSet with stackSp := mktArr }).writeU64 (mktArr + 0) (S.slots.slotPtr 1)
  let sFc : SvmState :=
    (((((({ sA1 with stackSp := fc }).writeU64 (fc + 0) S.slots.progIdPtr).writeU64
      (fc + 8) mktArr).writeU64 (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0)
  have hAlloc1 : stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr } := rfl
  have hAlloc2 : stackAlloc 40 sA1 = .ok fc { sA1 with stackSp := fc } := rfl
  have hAdd (k : UInt64) (hk : k.toNat ≤ 32) : (fc + k).toNat = fc.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hMkt0 : (mktArr + 0).toNat = mktArr.toNat := by
    rw [UInt64.add_zero]
  have hStkMem : MemStackOr sSet sFc (fun _ => False) := by
    intro x hx
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
    have hNotW (a v : UInt64) (st : SvmState) (ha : a.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (st.writeU64 a v).mem x = st.mem x :=
      mem_writeU64_outside_span st a x v (by omega) fun hIn => by
        have hIn2 : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 := hIn
        omega
    change ((((((sA1.writeU64 (fc + 0) S.slots.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
      (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0)).mem x = sSet.mem x
    have hOff (k : UInt64) (hk : k.toNat ≤ 32) : (fc + k).toNat + 8 ≤ STACK_MEM_HI.toNat := by
      rw [hAdd k hk]
      omega
    rw [hNotW _ _ _ (hOff 32 (by decide)), hNotW _ _ _ (hOff 24 (by decide)),
      hNotW _ _ _ (hOff 16 (by decide)), hNotW _ _ _ (hOff 8 (by decide)),
      hNotW _ _ _ (hOff 0 (by decide))]
    exact hNotW _ _ _ (by rw [hMkt0]; omega)
  have hRdDisj (p a v : UInt64) (st : SvmState)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
      (hD : p.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ p.toNat) :
      (st.writeU64 a v).readU64 p = st.readU64 p :=
    readU64_writeU64_disjoint_span st a p v ha hp hD.symm
  have hK0 : (0 : UInt64).toNat = 0 := rfl
  have hK16 : (16 : UInt64).toNat = 16 := rfl
  have hK24 : (24 : UInt64).toNat = 24 := rfl
  have hK32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨sFc, hAlloc1, ?_, rfl, hFcNat, fun hZ => by
      have h0 : fc.toNat = 0 := congrArg UInt64.toNat hZ
      omega,
    hStkMem, ?_, ?_, ?_, ?_⟩
  · rw [bind_ok_nv hAlloc2,
      bind_ok_nv (rfl : storeU64 fc 0 S.slots.progIdPtr _ = .ok () _),
      bind_ok_nv (rfl : storeU64 fc 8 mktArr _ = .ok () _),
      bind_ok_nv (rfl : storeU64 fc 16 1 _ = .ok () _),
      bind_ok_nv (rfl : storeU64 fc 24 0 _ = .ok () _),
      bind_ok_nv (rfl : storeU64 fc 32 0 _ = .ok () sFc)]
    rfl
  · change sFc.readU64 (fc + 0) = S.slots.progIdPtr
    rw [hRdDisj _ _ _ _ (by rw [hAdd 0 (by decide)]; omega) (by rw [hAdd 32 (by decide)]; omega)
      (Or.inl (by rw [hAdd 0 (by decide), hAdd 32 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hAdd 0 (by decide)]; omega) (by rw [hAdd 24 (by decide)]; omega)
      (Or.inl (by rw [hAdd 0 (by decide), hAdd 24 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hAdd 0 (by decide)]; omega) (by rw [hAdd 16 (by decide)]; omega)
      (Or.inl (by rw [hAdd 0 (by decide), hAdd 16 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hAdd 0 (by decide)]; omega) (by rw [hAdd 8 (by decide)]; omega)
      (Or.inl (by rw [hAdd 0 (by decide), hAdd 8 (by decide)]; omega))]
    exact readU64_writeU64_same' _ _ _
  · change sFc.readU64 (fc + 8) = mktArr
    rw [hRdDisj _ _ _ _ (by rw [hAdd 8 (by decide)]; omega) (by rw [hAdd 32 (by decide)]; omega)
      (Or.inl (by rw [hAdd 8 (by decide), hAdd 32 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hAdd 8 (by decide)]; omega) (by rw [hAdd 24 (by decide)]; omega)
      (Or.inl (by rw [hAdd 8 (by decide), hAdd 24 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hAdd 8 (by decide)]; omega) (by rw [hAdd 16 (by decide)]; omega)
      (Or.inl (by rw [hAdd 8 (by decide), hAdd 16 (by decide)]; omega))]
    exact readU64_writeU64_same' _ _ _
  · change sFc.readU64 (fc + 16) = 1
    rw [hRdDisj _ _ _ _ (by rw [hAdd 16 (by decide)]; omega) (by rw [hAdd 32 (by decide)]; omega)
      (Or.inl (by rw [hAdd 16 (by decide), hAdd 32 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hAdd 16 (by decide)]; omega) (by rw [hAdd 24 (by decide)]; omega)
      (Or.inl (by rw [hAdd 16 (by decide), hAdd 24 (by decide)]; omega))]
    exact readU64_writeU64_same' _ _ _
  · rw [hRdDisj _ _ _ _ (by rw [hMkt0]; omega) (by rw [hAdd 32 (by decide)]; omega)
      (Or.inr (by rw [hMkt0, hAdd 32 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hMkt0]; omega) (by rw [hAdd 24 (by decide)]; omega)
      (Or.inr (by rw [hMkt0, hAdd 24 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hMkt0]; omega) (by rw [hAdd 16 (by decide)]; omega)
      (Or.inr (by rw [hMkt0, hAdd 16 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hMkt0]; omega) (by rw [hAdd 8 (by decide)]; omega)
      (Or.inr (by rw [hMkt0, hAdd 8 (by decide)]; omega))]
    rw [hRdDisj _ _ _ _ (by rw [hMkt0]; omega) (by rw [hAdd 0 (by decide)]; omega)
      (Or.inr (by rw [hMkt0, hAdd 0 (by decide)]; omega))]
    exact readU64_writeU64_same' _ _ _

end Percolator.Core.Proofs
