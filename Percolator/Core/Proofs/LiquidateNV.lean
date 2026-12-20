import Percolator.Core.Proofs.LiquidateNVM1Phase2

/-!
# Percolator.Core.Proofs.LiquidateNV

Mode-1 takeover commit facts (`m1_commit_facts`), remaining `*NV_proved` concrete non-vacuity
witnesses, and the master Op 12 bundle `Percolator.Core.Proofs.liquidate_complete`.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreKernelFwd

private theorem key_mk (k : Pubkey) (w : Bool) : (TxAccMeta.mk k w).key = k := rfl

private theorem m1_commit_facts :
    ∃ d' m' p' lp' v' lt',
      coreOk m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0) = true ∧
      (runCore m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts lDexK = some d' ∧
      (runCore m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts lMktK = some m' ∧
      (runCore m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts lPflK = some p' ∧
      (runCore m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts lLiqPflK = some lp' ∧
      (runCore m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts lVaultK = some v' ∧
      (runCore m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)).accts lDestK = some lt' ∧
      (legAt p'.data 0).active = 0 ∧
      (legAt lp'.data 0).rawBasis =
        (legAt (Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000).data 0).rawBasis ∧
      (Dex.readBytes d'.data).vaultBalance =
        (Dex.readBytes (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).data).vaultBalance -
          50_000 ∧
      v'.splAmount = (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000).splAmount - 50_000 ∧
      lt'.splAmount = (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).splAmount + 50_000 ∧
      (Market.readBytes m'.data).buffer =
        (Market.readBytes (Core.Abi.mkLiqMktAcct 1_000_000 200_000).data).buffer ∧
      (Market.readBytes m'.data).cumBadDebtPaid =
        (Market.readBytes (Core.Abi.mkLiqMktAcct 1_000_000 200_000).data).cumBadDebtPaid ∧
      dexBucketsConserved (Dex.readBytes d'.data) := by
  have S := m1_localSetup [lLiqOwnK]
  obtain ⟨sPost, hDispOk, hDirty, hVBal, hL2Act, hL7Raw⟩ := m1_dispatch_ok
  have hOk : coreOk m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0) = true :=
    coreOk_eq_true_iff.mpr ⟨sPost, hDispOk⟩
  have hRun := runCore_eq_commitTx hDispOk
  have hM1Auth := liquidateMode1AuthAndBoundary_proved m1Chain lPid m1Metas [lLiqOwnK]
    (liquidateIx 1 0) S.bounds m1_vaultLive (by decide +kernel) (by decide) (by decide) (by decide) hOk
  obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, rest, lp0, d', m', p', lp',
    hMs1, _, _, _, _, _, _, _, _, _, hd'1, hm'1, hp'1, hlp'1,
    _, _, _, hBufEq, hBadEq, _⟩ := hM1Auth
  simp only [m1Metas, liquidateMode1Metas, liquidateMode0Metas, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.cons.injEq] at hMs1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs1
  have hCust := liquidateBooksAndCustody_proved m1Chain lPid m1Metas [lLiqOwnK] (liquidateIx 1 0)
    S.bounds m1_vaultLive (by decide +kernel) (by decide) (by decide) hOk
  obtain ⟨dex2, mkt2, pfl2, liqTok2, mint2, vault2, tok2, rest2, d'2, m'2, p'2, fee,
    hMs2, _, _, _, hd'2, hm'2, hp'2, _, _, _, _, hVBalSub, _, hConsImpl,
    _, _, _, _, _, _, _, _, _, _, _, hSpl⟩ := hCust
  simp only [m1Metas, liquidateMode1Metas, liquidateMode0Metas, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.cons.injEq] at hMs2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs2
  rw [key_mk] at hd'1 hm'1 hp'1 hlp'1 hBufEq hBadEq hd'2 hVBalSub hConsImpl hSpl
  have hdEq : d'2 = d' := Option.some.inj (hd'2.symm.trans hd'1)
  subst d'2
  have hD0Eq : m1Chain.acctOrEmpty lDexK = Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000 := rfl
  have hM0Eq : m1Chain.acctOrEmpty lMktK = Core.Abi.mkLiqMktAcct 1_000_000 200_000 := rfl
  have hV0Eq : m1Chain.acctOrEmpty lVaultK = Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000 :=
    AgaveAuto.acctOrEmpty_eq_of_lookup m1_accts_vault
  have hLt0Eq : m1Chain.acctOrEmpty lDestK = Core.Abi.mkTokAcct lDestK lLiqOwnK 0 := rfl
  have hCons0 : dexBucketsConserved (Dex.readBytes (m1Chain.acctOrEmpty lDexK).data) := by
    rw [hD0Eq]
    exact m1_data_props.1.2.2.2.2.2.2.2.2.2
  have hDexPostEq : Dex.readBytes d'.data = Dex.read sPost (S.slots.dataPtr 0) := by
    have hk0 : S.slots.key ⟨0, by decide⟩ = lDexK := rfl
    have hOld0 : m1Chain.accts (S.slots.key ⟨0, by decide⟩) =
        some (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000) := by
      rw [hk0]
      rfl
    obtain ⟨d2', hd2', _, _, _, hEq⟩ := Dex.readBytes_commitTx S.slots rfl hDirty
      (S.nonDup ⟨0, by decide⟩) hOld0 (Nat.le_of_eq m1_data_props.1.1.symm)
      (S.metaWritable ⟨0, by decide⟩ rfl)
      (m1_vaultLive.1 _ (S.metaWritable ⟨0, by decide⟩ rfl) _ hOld0)
    rw [← hRun, hk0] at hd2'
    have hd2Eq : d2' = d' := Option.some.inj (hd2'.symm.trans hd'1)
    subst d2'
    rw [Fin.val_mk] at hEq
    exact hEq
  have hFeeEq : fee = 50_000 := by
    have hVB1 : (Dex.readBytes d'.data).vaultBalance = 950_000 := by
      rw [hDexPostEq]
      exact hVBal
    have hVB0 : (Dex.readBytes (m1Chain.acctOrEmpty lDexK).data).vaultBalance = 1_000_000 := by
      rw [hD0Eq]
      exact m1_data_props.1.2.2.2.2.2.2.1
    rw [hVB1, hVB0] at hVBalSub
    exact u64_sub_eq_50k hVBalSub
  have hFeePos : 0 < fee := by
    rw [hFeeEq]
    decide
  obtain ⟨⟨v', hv', _, hVSub⟩, ⟨lt', hlt', _, hLtAdd⟩⟩ := (hSpl rfl).1 hFeePos
  rw [key_mk] at hv' hlt' hVSub hLtAdd
  have hLeg2PostEq : legAt p'.data 0 = Leg.read sPost (legPtrAt (S.slots.dataPtr 2) 0) := by
    have hk2 : S.slots.key ⟨2, by decide⟩ = lPflK := rfl
    have hOld2 : m1Chain.accts (S.slots.key ⟨2, by decide⟩) =
        some (Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000) := by
      rw [hk2]
      rfl
    obtain ⟨p2', hp2', _, _, _, _, hLegs⟩ := portfolioLayout.readBytes_commitTx S.slots rfl hDirty
      (i := ⟨2, by decide⟩) (S.nonDup ⟨2, by decide⟩)
      (oldAcct := Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000)
      hOld2 (Nat.le_of_eq m1_data_props.2.2.1.1.symm)
      (S.metaWritable ⟨2, by decide⟩ rfl)
      (m1_vaultLive.1 _ (S.metaWritable ⟨2, by decide⟩ rfl) _ hOld2)
    rw [← hRun, hk2] at hp2'
    have hpEq : p2' = p' := Option.some.inj (hp2'.symm.trans hp'1)
    subst p2'
    have hL := hLegs.1 0 (by decide)
    rw [Fin.val_mk] at hL
    exact hL
  have hLeg7PostEq : legAt lp'.data 0 = Leg.read sPost (legPtrAt (S.slots.dataPtr 7) 0) := by
    have hk7 : S.slots.key ⟨7, by decide⟩ = lLiqPflK := rfl
    have hOld7 : m1Chain.accts (S.slots.key ⟨7, by decide⟩) =
        some (Core.Abi.mkLiqTakerPflAcct 600_000) := by
      rw [hk7]
      exact m1_accts_liqPfl
    obtain ⟨lp2', hlp2', _, _, _, _, hLegs⟩ := portfolioLayout.readBytes_commitTx S.slots rfl hDirty
      (i := ⟨7, by decide⟩) (S.nonDup ⟨7, by decide⟩)
      (oldAcct := Core.Abi.mkLiqTakerPflAcct 600_000)
      hOld7 (Nat.le_of_eq m1_data_props.2.2.2.1.1.symm)
      (S.metaWritable ⟨7, by decide⟩ rfl)
      (m1_vaultLive.1 _ (S.metaWritable ⟨7, by decide⟩ rfl) _ hOld7)
    rw [← hRun, hk7] at hlp2'
    have hlpEq : lp2' = lp' := Option.some.inj (hlp2'.symm.trans hlp'1)
    subst lp2'
    have hL := hLegs.1 0 (by decide)
    rw [Fin.val_mk] at hL
    exact hL
  rw [hFeeEq] at hVBalSub hVSub hLtAdd
  rw [hD0Eq] at hVBalSub
  rw [hV0Eq] at hVSub
  rw [hLt0Eq] at hLtAdd
  rw [hM0Eq] at hBufEq hBadEq
  exact ⟨d', m', p', lp', v', lt', hOk, hd'1, hm'1, hp'1, hlp'1, hv', hlt',
    by
      rw [hLeg2PostEq]
      exact hL2Act,
    by
      rw [hLeg7PostEq, hL7Raw]
      exact m1_data_props.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    hVBalSub, hVSub, hLtAdd, hBufEq, hBadEq, hConsImpl hCons0⟩

/-! ### 6. Remaining Concrete Non-Vacuity Witnesses & Master Bundle `liquidate_complete` -/

private theorem m1Metas_eq :
    m1Metas = liquidateMode1Metas lDexK lMktK lPflK lDestK lMintK lVaultK lLiqPflK lLiqOwnK := rfl

private theorem m0Metas_eq :
    m0Metas = liquidateMode0Metas lDexK lMktK lPflK lDestK lMintK lVaultK := rfl

theorem liquidateMode1AuthAndBoundaryNV_proved : LiquidateMode1AuthAndBoundaryNV := by
  obtain ⟨d', m', p', lp', v', lt', hOk, hd', hm', hp', hlp', hv', hlt',
    hAct0, hRawEq, hVB, hVS, hLtS, hBuf, hBad, hCons'⟩ := m1_commit_facts
  rw [m1Metas_eq] at hOk hd' hm' hp' hlp' hv' hlt'
  exact ⟨m1Chain, lPid, lDexK, lMktK, lPflK, lDestK, lMintK, lVaultK, lLiqPflK, lLiqOwnK,
    Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000,
    Core.Abi.mkLiqMktAcct 1_000_000 200_000,
    Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000,
    Core.Abi.mkLiqTakerPflAcct 600_000,
    Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000,
    Core.Abi.mkTokAcct lDestK lLiqOwnK 0,
    d', m', p', lp', v', lt', 50_000,
    m1_localSetup [lLiqOwnK], m1_vaultLive, by decide +kernel,
    by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, m1_accts_liqPfl, m1_accts_vault, rfl,
    m1_data_props.1.2.2.2.2.2.2.2.2.2,
    hOk, hd', hm', hp', hlp', hv', hlt',
    hAct0, hRawEq, hVB, hVS, hLtS, hBuf, hBad, hCons'⟩

theorem liquidateBooksAndCustodyNV_proved : LiquidateBooksAndCustodyNV := by
  obtain ⟨d0', m0', p0', hOk0, hd0', hm0', hp0', hAct0, _, _, _, _, _, _, _, hVB0, hCons0', _⟩ :=
    m0_commit_facts
  obtain ⟨d1', m1', p1', lp1', v1', lt1', hOk1, hd1', hm1', hp1', hlp1', hv1', hlt1',
    _, _, hVB1, hVS1, hLtS1, _, _, hCons1'⟩ := m1_commit_facts
  rw [m0Metas_eq] at hOk0 hd0' hm0' hp0'
  rw [m1Metas_eq] at hOk1 hd1' hm1' hp1' hlp1' hv1' hlt1'
  exact ⟨m0Chain, m1Chain, lPid, lDexK, lMktK, lPflK, lDestK, lMintK, lVaultK, lLiqPflK, lLiqOwnK,
    Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000,
    Core.Abi.mkLiqMktAcct 0 1_000_000,
    Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000,
    d0', m0', p0',
    Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000,
    Core.Abi.mkLiqMktAcct 1_000_000 200_000,
    Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000,
    Core.Abi.mkLiqTakerPflAcct 600_000,
    Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000,
    Core.Abi.mkTokAcct lDestK lLiqOwnK 0,
    d1', m1', p1', lp1', v1', lt1', 50_000,
    m0_localSetup, m0_vaultLive, by decide +kernel, by decide, by decide, by decide,
    rfl, rfl, rfl,
    by
      unfold dexBucketsConserved dexBucketSum
      decide +kernel,
    hOk0, hd0', hm0', hp0', hVB0, hCons0', hAct0,
    m1_localSetup [lLiqOwnK], m1_vaultLive, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, m1_accts_liqPfl, m1_accts_vault, rfl,
    m1_data_props.1.2.2.2.2.2.2.2.2.2,
    hOk1, hd1', hm1', hp1', hlp1', hv1', hlt1',
    hVB1, hVS1, hLtS1, hCons1'⟩

theorem liquidateRejectsInvalidNV_proved : LiquidateRejectsInvalidNV := by
  obtain ⟨_, _, _, _, _, _, hOkSigned, _⟩ := m1_commit_facts
  obtain ⟨hHlFalse, hHlAccts⟩ := hl_rejects_proved
  rw [m1Metas_eq] at hOkSigned hHlFalse hHlAccts
  have hMsEq :
      [⟨lDexK, true⟩, ⟨lMktK, true⟩, ⟨lPflK, true⟩, ⟨lDestK, true⟩, ⟨lMintK, false⟩,
        ⟨lVaultK, true⟩, ⟨splTokenProgId, false⟩, ⟨lLiqPflK, true⟩, ⟨lLiqOwnK, false⟩] =
      liquidateMode1Metas lDexK lMktK lPflK lDestK lMintK lVaultK lLiqPflK lLiqOwnK := rfl
  have hUnsig := liquidateRejectsInvalid_proved m1Chain lPid
    ⟨lDexK, true⟩ ⟨lMktK, true⟩ ⟨lPflK, true⟩ ⟨lDestK, true⟩ ⟨lMintK, false⟩
    ⟨lVaultK, true⟩ ⟨splTokenProgId, false⟩ [⟨lLiqPflK, true⟩, ⟨lLiqOwnK, false⟩]
    [] (liquidateIx 1 0)
    (hMsEq ▸ (m1_localSetup []).bounds) (hMsEq ▸ m1_vaultLive) (by decide +kernel) (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, fun _ _ _ _ hMem => by
      exact List.not_mem_nil hMem⟩)))))
  rw [hMsEq] at hUnsig
  exact ⟨m1Chain, hlChain, lPid, lDexK, lMktK, lPflK, lDestK, lMintK, lVaultK, lLiqPflK, lLiqOwnK,
    Core.Abi.mkLiqTakerPflAcct 600_000,
    m1_localSetup [], m1_vaultLive, by decide +kernel, by decide, by decide, by decide,
    m1_accts_liqPfl, m1_data_props.2.2.2.1.2.2.2.1,
    hUnsig.1, hUnsig.2, hOkSigned,
    hl_localSetup, hl_vaultLive, hHlFalse, hHlAccts⟩

/-- Complete Op 12 (`Liquidate`) audit bundle: all 5 universal promises over REAL compiled
    `Percolator.Core.dispatch` paired with all 5 concrete outer-existential non-vacuity witnesses. -/
theorem liquidate_complete : Percolator.Core.Audit.LiquidatePromises :=
  ⟨liquidateRequiresUnderMarginAndFresh_proved,
   liquidateMode1AuthAndBoundary_proved,
   liquidateBooksAndCustody_proved,
   liquidateRejectsInvalid_proved,
   liquidateBankruptSolvencyAndAdlBound_proved,
   liquidateRequiresUnderMarginAndFreshNV_proved,
   liquidateMode1AuthAndBoundaryNV_proved,
   liquidateBooksAndCustodyNV_proved,
   liquidateRejectsInvalidNV_proved,
   liquidateBankruptSolvencyAndAdlBoundNV_proved⟩

end Percolator.Core.Proofs
