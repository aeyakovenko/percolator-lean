import Percolator.Verify.AbstractWinnerFrontedWitnessPre
import LeanSVM.Verify.Hygiene

/-!
Concrete 2-leg Short-taker non-vacuity compiled witness for Percolator Issue #168 (`takerIsLong = 0`):
Alice holds Short BTC (slot 0) + Long ETH (slot 1) on fronting-enabled markets (`maxFrontBps = 5000`,
`insFronted = 10_000`, `minMm = 1000`, `maxStaleness = 1000`), closes Short BTC vs Long LP (Op 23),
directly realizes `+5_000` via fronting (`cumFronted: 10_000 → 15_000`, `insFronted = 10_000`,
`capital = 255_000`, slot 0 freed to `zeroLeg`), and withdraws partial `w = 150_000` via Op 7 while
Long ETH stays open and margined (`cachedIm = 100_000`, `lockedMm = 50_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedShortWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedOutageExit (AT)
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup
open Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractWinnerFrontedFixture Percolator.Verify.AbstractWinnerFrontedHarness
open Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractWinnerFrontedWitnessPre

private def sFrontStep := matcherFront ACC_MEM_LO sFastState0
private def sFront : MatcherFront :=
  match sFrontStep with | .ok f _ => f | .err _ _ => ⟨0,0,0,0,0,0,0,0,0,0,0,0,(0,0,0)⟩
private def sStateM : SvmState := match sFrontStep with | .ok _ s => s | .err _ s => s
private def sCpiStep := sysInvokeSignedC sFront.wire.1 sFront.wire.2.1 sFront.wire.2.2 0 0 sStateM
private def sStateC : SvmState := match sCpiStep with | .ok _ s => s | .err _ s => s

private theorem sChain0_cdb : ChainDataBounded sChain0 :=
  cdb_of_forall_mem fun a ha => by
    simp only [sAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private def sBundle := op23Bundle (pid := fProgId) (ix := sOp23Ix) sChain0_cdb fDistinct8 (by decide)

private theorem sChain0_inv : concreteTypedWorld.Inv sChain0 := by
  refine ⟨mDexAcct, mVaultAcct, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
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
    simp only [sAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        fun h => absurd h (by decide +kernel), fun h => absurd h (by decide +kernel)⟩
  · intro k a ha hPfl _
    have hMem := List.mem_of_find?_eq_some ha
    simp only [sAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact absurd hPfl.2.1 (by decide +kernel)

private theorem sFront_ok : matcherFront ACC_MEM_LO sFastState0 = .ok sFront sStateM := by
  obtain ⟨f, sM, h⟩ := of_stepOk_val (step := sFrontStep) (by decide +kernel)
  unfold sFront sStateM
  change sFrontStep = _
  rw [h]

private theorem sCpi_ok :
    sysInvokeSignedC sFront.wire.1 sFront.wire.2.1 sFront.wire.2.2 0 0 sStateM = .ok 0 sStateC := by
  obtain ⟨rc, sC, h, h0⟩ := of_stepOkPred (step := sCpiStep) (pred := fun rc _ => rc == 0) (by decide +kernel)
  have hEq : rc = 0 := beq_iff_eq.mp h0
  subst hEq
  unfold sStateC
  change sCpiStep = _
  rw [h]

private theorem sPost_ok :
    op23PostCpiChecks sFront sStateC 1000000 1000000 0 (ACC_MEM_LO + 32216) (ACC_MEM_LO + 10568) = true := by
  decide +kernel

private theorem sWr_ok :
    let inv := decodeCpiInvocation sStateM.mem sFront.wire.1 sFront.wire.2.1 sFront.wire.2.2 0 0
      sStateM.callerProgramId sStateM.txDataAllocated sStateM.callerSlotPrivileges
      sStateM.slot sStateM.epochStartTimestamp sStateM.epoch sStateM.leaderScheduleEpoch
      sStateM.unixTimestamp sStateM.rent sStateM.callerSlotOrigDataLens
    inv.infos.all (fun info => !cpiMetaAllowsWrite sStateM.mem inv info ||
      (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true := by
  decide +kernel

private theorem sRd_ok :
    Dex.read sFastState0 (ACC_MEM_LO + 96) = mD0Val ∧ Market.read sFastState0 (ACC_MEM_LO + 66056) = sM0Val ∧
    PortfolioHeader.read sFastState0 (ACC_MEM_LO + 32216) = fHS0Val ∧
    PortfolioHeader.read sFastState0 (ACC_MEM_LO + 10568) = mHL0Val ∧
    Leg.read sFastState0 (legPtrAt (ACC_MEM_LO + 32216) 0) = fLL0Val ∧
    Leg.read sFastState0 (legPtrAt (ACC_MEM_LO + 10568) 0) = fLS0Val ∧
    readPubkey sFastState0 (ACC_MEM_LO + 65976) = fMktKey :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem sOp23Pre :
    ∃ P : Op23ClosePre fKeys sChain0 mDexAcct sMktAcct sPflWAcct sLpPflAcct sOp23Ix 1000000 1000000,
      P.H.D = mD0Val ∧ P.H.M = sM0Val ∧ P.H.HL = fHS0Val ∧ P.H.HS = mHL0Val ∧
      P.H.LL = fLL0Val ∧ P.H.LS = fLS0Val ∧ P.H.slotL = 0 ∧ P.H.slotS = 0 ∧
      P.tail.sCore.slot = 100 ∧ P.tail.offer.takerIsLong = 0 := by
  have hD0Meta : mD0Val.magic = MAGIC_DEX ∧ mD0Val.quoteMint = fKeys.mintKey ∧
      mD0Val.vaultPda = fKeys.vaultKey ∧ mD0Val.decimals = (Dex.readBytes mDexAcct.data).decimals ∧
      mD0Val.vaultBump = (Dex.readBytes mDexAcct.data).vaultBump :=
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
  exact mkOp23Pre (c0 := sChain0) (d0 := mDexAcct) (m0 := sMktAcct) (fW0 := sPflWAcct)
    (fLp0 := sLpPflAcct) (ix := sOp23Ix) (sFast0 := sFastState0) (px := 1000000) (fq := 1000000)
    (side := 0) (longPtr := ACC_MEM_LO + 32216) (shortPtr := ACC_MEM_LO + 10568)
    (D := mD0Val) (M := sM0Val) (HL := fHS0Val) (HS := mHL0Val) (LL := fLL0Val) (LS := fLS0Val)
    sBundle (mkNonDup8 sBundle (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    sChain0_cdb rfl (by decide) rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide) sSerialize_eq_fast sFront_ok sCpi_ok (Or.inr rfl)
    (Or.inr ⟨rfl, rfl, rfl⟩) sPost_ok sWr_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    sRd_ok (by decide +kernel) (fun _ hLt => absurd hLt (by decide)) (by decide +kernel)
    ⟨⟨by decide +kernel, ⟨by decide +kernel, fun h => absurd h (by decide +kernel)⟩,
        (by
          unfold TypedGeneralLiveness.SyncFits
          decide +kernel)⟩,
      ⟨by decide +kernel,
        ⟨by decide +kernel, fun _ => ⟨by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩⟩,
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
      fun _ _ hNe => absurd rfl hNe, by decide +kernel,
      fun _ hGt => absurd hGt (by decide +kernel), fun _ hGt => absurd hGt (by decide +kernel),
      fun _ hLt => absurd hLt (by decide +kernel), fun _ hLt => absurd hLt (by decide +kernel),
      fun _ hLt => absurd hLt (by decide +kernel), fun _ hLt => absurd hLt (by decide +kernel)⟩
    hD0Meta ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- **Issue #168 Concrete Compiled 2-Leg Short-Taker Witness (`takerIsLong = 0`, Partial Withdrawal)**. -/
theorem winner_fronted_multiLeg_short_partial_withdraw_witness :
    concreteTypedWorld.Inv sChain0 ∧
    (PortfolioHeader.readBytes sPflWAcct.data).legCount = 2 ∧
    ∃ cClose cFinal m1 fW1 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedMultiLegDirectTrace fKeys [mEthMktKey] ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        sOp23Ix 150000 sChain0 cClose cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) cClose cFinal ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).insFronted = 10000 ∧
      (Market.readBytes m1.data).cumFronted = 15000 ∧
      (PortfolioHeader.readBytes fW1.data).capital = 255000 ∧
      portfolioLayout.readSlotBytes fW1.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 105000 ∧
      tokWFinal.splAmount = 650000 ∧ vltFinal.splAmount = 530000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).active = 1 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).side = SIDE_LONG ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).cachedIm = 100000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).lockedMm = 50000 := by
  obtain ⟨P, hD, hM, hHL, hHS, hLL, hLS, _, hSS, hSlot, hT⟩ := sOp23Pre
  have hOpenSibs : OpenSiblingLegsPre sChain0 fKeys sPflWAcct 0 [mEthMktKey] (fun _ => mEthMktAcct) :=
    mkOpenSibs rfl rfl
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel,
        (by
          unfold newMarginNat effNat
          decide +kernel),
        (by
          unfold newMarginNat effNat
          decide +kernel),
        by decide +kernel, Or.inl (by decide +kernel), by decide +kernel,
        (by
          unfold LiveMarginFits effNat marginReqNat adlDustNat
          decide +kernel),
        by decide +kernel, by decide +kernel⟩
      (fun j h2 h8 => by
        have hCases : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals decide +kernel)
  have hTrailDisj : ∀ k ∈ [mEthMktKey], k ∉ [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey,
      fKeys.ownerWKey, fKeys.lpPflKey, fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey,
      fKeys.tokWKey, fKeys.mintKey, fKeys.vaultKey, fKeys.tokProgKey] := by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    decide +kernel
  have hChain := winner_fronted_multiLeg_op23_op7_direct_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := mVaultAcct)
    (trailKeys := [mEthMktKey]) (mktAcct := fun _ => mEthMktAcct)
    fKeys P (by decide) hTrailDisj rfl rfl rfl
    (by
      simp only [hT, hSS]
      exact hOpenSibs)
    (by
      rw [hM, hHL, hHS, hLL, hLS, hSlot, hT]
      decide)
    mSplPre
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, fOwnerW_onCurve⟩
  simp only [hD, hM, hHL, hHS, hLL, hLS, hSS, hSlot, hT] at hChain
  obtain ⟨cClose, m1, fW1, _, hm1, hfW1, hM1Eq, hCap1, hZero1, hSib1, hAllW⟩ := hChain
  have hVlt0 : mVaultAcct.splAmount = 680000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt, hdF, hfWF, htokF, hvltF,
    hCapF, hTokF, hVltF, hLegsF⟩ :=
    hAllW 150000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        rw [hVlt0]
        decide)
      (by
        rw [hTok0]
        decide)
  have hEthLeg := (hLegsF 1 (by decide)).trans (hSib1 1 (by decide) (by simp))
  exact ⟨sChain0_inv, by decide +kernel,
    cClose, cFinal, m1, fW1, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt, hm1, hfW1,
    (congrArg Market.insFronted hM1Eq).trans (by decide),
    (congrArg Market.cumFronted hM1Eq).trans (by decide),
    hCap1, hZero1, hdF, hfWF, htokF, hvltF, hCapF,
    hTokF.trans (by
      rw [hTok0]
      decide),
    hVltF.trans (by
      rw [hVlt0]
      decide),
    (congrArg Leg.active hEthLeg).trans (by decide +kernel),
    (congrArg Leg.side hEthLeg).trans (by decide +kernel),
    (congrArg Leg.cachedIm hEthLeg).trans (by decide +kernel),
    (congrArg Leg.lockedMm hEthLeg).trans (by decide +kernel)⟩

#print axioms winner_fronted_multiLeg_short_partial_withdraw_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedShortWitness."

end Percolator.Verify.AbstractWinnerFrontedShortWitness
