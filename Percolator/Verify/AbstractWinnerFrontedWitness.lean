import Percolator.Verify.AbstractWinnerFrontedWitnessPre
import LeanSVM.Verify.Hygiene

/-!
Concrete non-vacuity compiled witness for Issue #162 (1-leg Long BTC, `maxFrontBps = 5000`,
`insFronted = 10_000 > 0`, full-profit withdrawal `254_500`, `capital → 0`) on `concreteTypedWorld`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup
open Percolator.Verify.AbstractWinnerFrontedDirectChain Percolator.Verify.AbstractWinnerFrontedChain
open Percolator.Verify.AbstractWinnerFrontedMultiLegChain
open Percolator.Verify.AbstractWinnerFrontedFixture Percolator.Verify.AbstractWinnerFrontedHarness
open Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractWinnerFrontedWitnessPre

private def fFrontStep := matcherFront ACC_MEM_LO fFastState0
private def fFront : MatcherFront :=
  match fFrontStep with | .ok f _ => f | .err _ _ => ⟨0,0,0,0,0,0,0,0,0,0,0,0,(0,0,0)⟩
private def fStateM : SvmState := match fFrontStep with | .ok _ s => s | .err _ s => s
private def fCpiStep := sysInvokeSignedC fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0 fStateM
private def fStateC : SvmState := match fCpiStep with | .ok _ s => s | .err _ s => s

private theorem fChain0_cdb : ChainDataBounded fChain0 :=
  cdb_of_forall_mem fun a ha => by
    simp only [fAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private def fBundle := op23Bundle (pid := fProgId) (ix := fOp23Ix) fChain0_cdb fDistinct8 (by decide)

private theorem fChain0_inv : concreteTypedWorld.Inv fChain0 := by
  refine ⟨fDexAcct, fVaultAcct, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    (by
      unfold DexBucketsConserved
      decide +kernel),
    rfl,
    (by
      unfold ChainAcct.isInitSplTokenV1
      decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro k a ha hMkt _
    have hMem := List.mem_of_find?_eq_some ha
    simp only [fAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        fun h => absurd h (by decide +kernel), fun h => absurd h (by decide +kernel)⟩
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
  · intro k a ha hPfl _
    have hMem := List.mem_of_find?_eq_some ha
    simp only [fAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hPfl.2.1 (by decide +kernel)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)

private theorem fFront_ok : matcherFront ACC_MEM_LO fFastState0 = .ok fFront fStateM := by
  obtain ⟨f, sM, h⟩ := of_stepOk_val (step := fFrontStep) (by decide +kernel)
  unfold fFront fStateM
  change fFrontStep = _
  rw [h]

private theorem fCpi_ok :
    sysInvokeSignedC fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0 fStateM = .ok 0 fStateC := by
  obtain ⟨rc, sC, h, h0⟩ := of_stepOkPred (step := fCpiStep) (pred := fun rc _ => rc == 0) (by decide +kernel)
  have hEq : rc = 0 := beq_iff_eq.mp h0
  subst hEq
  unfold fStateC
  change fCpiStep = _
  rw [h]

private theorem fPost_ok :
    op23PostCpiChecks fFront fStateC 999500 1000000 1 (ACC_MEM_LO + 10568) (ACC_MEM_LO + 32216) = true := by
  decide +kernel

private theorem fWr_ok :
    let inv := decodeCpiInvocation fStateM.mem fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0
      fStateM.callerProgramId fStateM.txDataAllocated fStateM.callerSlotPrivileges
      fStateM.slot fStateM.epochStartTimestamp fStateM.epoch fStateM.leaderScheduleEpoch
      fStateM.unixTimestamp fStateM.rent fStateM.callerSlotOrigDataLens
    inv.infos.all (fun info => !cpiMetaAllowsWrite fStateM.mem inv info ||
      (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true := by
  decide +kernel

private theorem fRd_ok :
    Dex.read fFastState0 (ACC_MEM_LO + 96) = fD0Val ∧ Market.read fFastState0 (ACC_MEM_LO + 66056) = fM0Val ∧
    PortfolioHeader.read fFastState0 (ACC_MEM_LO + 10568) = fHL0Val ∧
    PortfolioHeader.read fFastState0 (ACC_MEM_LO + 32216) = fHS0Val ∧
    Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 0) = fLL0Val ∧
    Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 32216) 0) = fLS0Val ∧
    readPubkey fFastState0 (ACC_MEM_LO + 65976) = fMktKey :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem fEmp_ok :
    ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) j)).active = 0 := by
  intro j hj h0
  have hNe : j.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  have h7 : j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨
      j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases h7 with h | h | h | h | h | h | h
  · have hJ : j = 1 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel
  · have hJ : j = 2 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel
  · have hJ : j = 3 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel
  · have hJ : j = 4 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel
  · have hJ : j = 5 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel
  · have hJ : j = 6 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel
  · have hJ : j = 7 := UInt64.toNat_inj.mp h
    subst hJ
    decide +kernel

private theorem fOp23Pre :
    ∃ P : Op23ClosePre fKeys fChain0 fDexAcct fMktAcct fPflWAcct fLpPflAcct fOp23Ix 999500 1000000,
      P.H.D = fD0Val ∧ P.H.M = fM0Val ∧ P.H.HL = fHL0Val ∧ P.H.HS = fHS0Val ∧
      P.H.LL = fLL0Val ∧ P.H.LS = fLS0Val ∧ P.H.slotL = 0 ∧ P.H.slotS = 0 ∧
      P.tail.sCore.slot = 100 ∧ P.tail.offer.takerIsLong = 1 := by
  have hD0Meta : fD0Val.magic = MAGIC_DEX ∧ fD0Val.quoteMint = fKeys.mintKey ∧
      fD0Val.vaultPda = fKeys.vaultKey ∧ fD0Val.decimals = (Dex.readBytes fDexAcct.data).decimals ∧
      fD0Val.vaultBump = (Dex.readBytes fDexAcct.data).vaultBump :=
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
  exact mkOp23Pre (c0 := fChain0) (d0 := fDexAcct) (m0 := fMktAcct) (fW0 := fPflWAcct)
    (fLp0 := fLpPflAcct) (ix := fOp23Ix) (sFast0 := fFastState0) (px := 999500) (fq := 1000000)
    (side := 1) (longPtr := ACC_MEM_LO + 10568) (shortPtr := ACC_MEM_LO + 32216)
    (D := fD0Val) (M := fM0Val) (HL := fHL0Val) (HS := fHS0Val) (LL := fLL0Val) (LS := fLS0Val)
    fBundle (mkNonDup8 fBundle (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    fChain0_cdb rfl (by decide) rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide) fSerialize_eq_fast fFront_ok fCpi_ok (Or.inl rfl)
    (Or.inl ⟨rfl, rfl, rfl⟩) fPost_ok fWr_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    fRd_ok (by decide +kernel) (fun _ _ => fEmp_ok) (by decide +kernel)
    ⟨⟨by decide +kernel,
        ⟨by decide +kernel, fun _ => ⟨by decide +kernel, fun h => absurd h (by decide +kernel), by decide +kernel⟩⟩,
        (by
          unfold TypedGeneralLiveness.SyncFits
          decide +kernel)⟩,
      ⟨by decide +kernel, ⟨by decide +kernel, fun h => absurd h (by decide +kernel)⟩,
        (by
          unfold TypedGeneralLiveness.SyncFits
          decide +kernel)⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      (by
        unfold TypedGeneralLiveness.SyncFits
        decide +kernel),
      (by
        unfold TypedGeneralLiveness.SyncFits
        decide +kernel),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    hD0Meta ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- **Issue #162 Concrete Compiled Non-Vacuity Witness**. -/
theorem winner_fronted_op23_op10_op7_concrete_witness :
    concreteTypedWorld.Inv fChain0 ∧
    ∃ cClose cRealized cFinal m1 fW1 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedTrace fKeys ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        fOp23Ix 254500 fChain0 cClose cRealized cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) cClose cRealized ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) cRealized cFinal ∧
      fTokWAcct.splOwner = fOwnerWKey ∧ ¬ ConcreteIsOffCurvePda fOwnerWKey ∧
      (Market.readBytes fMktAcct.data).maxFrontBps = 5000 ∧
      (Market.readBytes fMktAcct.data).insFronted = 10000 ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m1.data).maxFrontBps = 5000 ∧
      (Market.readBytes m1.data).insFronted = 5000 ∧
      (portfolioLayout.readSlotBytes fW1.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW1.data 0).posPnl = 5000 ∧
      cRealized.accts fKeys.mktKey = some m2 ∧ cRealized.accts fKeys.pflWKey = some fW2 ∧
      (Market.readBytes m2.data).insFronted = 10000 ∧
      (PortfolioHeader.readBytes fW2.data).capital = 254500 ∧
      portfolioLayout.readSlotBytes fW2.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = 754500 ∧ vltFinal.splAmount = 365500 := by
  obtain ⟨P, hD, hM, hHL, hHS, hLL, hLS, hSL, hSS, hSlot, hT⟩ := fOp23Pre
  have hChain := winner_fronted_op23_op10_op7_exact_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := fVaultAcct) fKeys P hT rfl rfl rfl
    (fun _ hj => absurd (hSL ▸ hj) (Nat.not_lt_zero _))
    (fun j hj hNe => by
      rw [hSL] at hNe
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h7 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact Or.inl (by decide +kernel))
    (by
      rw [hD, hM, hHL, hHS, hLL, hLS, hSlot]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide,
        ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
          by decide, by decide, by decide, by decide⟩⟩)
    fSplPre
    (by
      rw [hD, hM, hHL, hHS, hLL, hLS, hSlot]
      have hv : fVaultAcct.splAmount = 620000 := by decide +kernel
      have ht : fTokWAcct.splAmount = 500000 := by decide +kernel
      rw [hv, ht]
      decide)
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, fOwnerW_onCurve⟩
  simp only [hM, hHL, hHS, hLL, hLS, hSL, hSlot] at hChain
  obtain ⟨cClose, cRealized, cFinal, m1, fW1, m2, fW2, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt1, hAt2, hDestOwn, hm1, hfW1, hM1Eq, hAct1, _, hSide1, hPnl1, _, hm2, hfW2, _, hIns2, _,
    hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF, hTokF, hVltF⟩ := hChain
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  have hVlt0 : fVaultAcct.splAmount = 620000 := by decide +kernel
  exact ⟨fChain0_inv, cClose, cRealized, cFinal, m1, fW1, m2, fW2, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt1, hAt2, hDestOwn, fOwnerW_onCurve, by decide +kernel, by decide +kernel,
    hm1, hfW1, hAct1, (congrArg Market.maxFrontBps hM1Eq).trans (by decide),
    (congrArg Market.insFronted hM1Eq).trans (by decide), hSide1, hPnl1,
    hm2, hfW2, hIns2, hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF,
    hTokF.trans (by
      rw [hTok0]
      decide),
    hVltF.trans (by
      rw [hVlt0]
      decide)⟩

#print axioms winner_fronted_op23_op10_op7_concrete_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedWitness."

end Percolator.Verify.AbstractWinnerFrontedWitness
