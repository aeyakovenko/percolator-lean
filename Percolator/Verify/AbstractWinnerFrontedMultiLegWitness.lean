import Percolator.Verify.AbstractWinnerFrontedWitnessPre
import LeanSVM.Verify.Hygiene

/-!
Concrete 2-leg Long-taker non-vacuity compiled witness for Percolator Issue #168 (`takerIsLong = 1`):
Alice holds Long BTC (slot 0) + Short ETH (slot 1) on fronting-enabled markets (`maxFrontBps = 5000`,
`insFronted = 10_000`, `minMm = 1000`, `maxStaleness = 1000`), closes Long BTC vs AMM (Op 23),
realizes `+5_000` via Op 10 fronting (`fromIns = 5_000`), and withdraws partial `w = 150_000` via
Op 7 while Short ETH stays open and margined (`cachedIm = 100_000`, `lockedMm = 50_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedMultiLegWitness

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

private def mFrontStep := matcherFront ACC_MEM_LO mFastState0
private def mFront : MatcherFront :=
  match mFrontStep with | .ok f _ => f | .err _ _ => ⟨0,0,0,0,0,0,0,0,0,0,0,0,(0,0,0)⟩
private def mStateM : SvmState := match mFrontStep with | .ok _ s => s | .err _ s => s
private def mCpiStep := sysInvokeSignedC mFront.wire.1 mFront.wire.2.1 mFront.wire.2.2 0 0 mStateM
private def mStateC : SvmState := match mCpiStep with | .ok _ s => s | .err _ s => s

private theorem mChain0_cdb : ChainDataBounded mChain0 :=
  cdb_of_forall_mem fun a ha => by
    simp only [mAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private def mBundle := op23Bundle (pid := fProgId) (ix := fOp23Ix) mChain0_cdb fDistinct8 (by decide)

private theorem mChain0_inv : concreteTypedWorld.Inv mChain0 := by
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
    simp only [mAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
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
    simp only [mAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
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

private theorem mFront_ok : matcherFront ACC_MEM_LO mFastState0 = .ok mFront mStateM := by
  obtain ⟨f, sM, h⟩ := of_stepOk_val (step := mFrontStep) (by decide +kernel)
  unfold mFront mStateM
  change mFrontStep = _
  rw [h]

private theorem mCpi_ok :
    sysInvokeSignedC mFront.wire.1 mFront.wire.2.1 mFront.wire.2.2 0 0 mStateM = .ok 0 mStateC := by
  obtain ⟨rc, sC, h, h0⟩ := of_stepOkPred (step := mCpiStep) (pred := fun rc _ => rc == 0) (by decide +kernel)
  have hEq : rc = 0 := beq_iff_eq.mp h0
  subst hEq
  unfold mStateC
  change mCpiStep = _
  rw [h]

private theorem mPost_ok :
    op23PostCpiChecks mFront mStateC 1000000 1000000 1 (ACC_MEM_LO + 10568) (ACC_MEM_LO + 32216) = true := by
  decide +kernel

private theorem mWr_ok :
    let inv := decodeCpiInvocation mStateM.mem mFront.wire.1 mFront.wire.2.1 mFront.wire.2.2 0 0
      mStateM.callerProgramId mStateM.txDataAllocated mStateM.callerSlotPrivileges
      mStateM.slot mStateM.epochStartTimestamp mStateM.epoch mStateM.leaderScheduleEpoch
      mStateM.unixTimestamp mStateM.rent mStateM.callerSlotOrigDataLens
    inv.infos.all (fun info => !cpiMetaAllowsWrite mStateM.mem inv info ||
      (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true := by
  decide +kernel

private theorem mRd_ok :
    Dex.read mFastState0 (ACC_MEM_LO + 96) = mD0Val ∧ Market.read mFastState0 (ACC_MEM_LO + 66056) = fM0Val ∧
    PortfolioHeader.read mFastState0 (ACC_MEM_LO + 10568) = mHL0Val ∧
    PortfolioHeader.read mFastState0 (ACC_MEM_LO + 32216) = fHS0Val ∧
    Leg.read mFastState0 (legPtrAt (ACC_MEM_LO + 10568) 0) = fLL0Val ∧
    Leg.read mFastState0 (legPtrAt (ACC_MEM_LO + 32216) 0) = fLS0Val ∧
    readPubkey mFastState0 (ACC_MEM_LO + 65976) = fMktKey :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem mOp23Pre :
    ∃ P : Op23ClosePre fKeys mChain0 mDexAcct fMktAcct mPflWAcct fLpPflAcct fOp23Ix 1000000 1000000,
      P.H.D = mD0Val ∧ P.H.M = fM0Val ∧ P.H.HL = mHL0Val ∧ P.H.HS = fHS0Val ∧
      P.H.LL = fLL0Val ∧ P.H.LS = fLS0Val ∧ P.H.slotL = 0 ∧ P.H.slotS = 0 ∧
      P.tail.sCore.slot = 100 ∧ P.tail.offer.takerIsLong = 1 := by
  have hD0Meta : mD0Val.magic = MAGIC_DEX ∧ mD0Val.quoteMint = fKeys.mintKey ∧
      mD0Val.vaultPda = fKeys.vaultKey ∧ mD0Val.decimals = (Dex.readBytes mDexAcct.data).decimals ∧
      mD0Val.vaultBump = (Dex.readBytes mDexAcct.data).vaultBump :=
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
  exact mkOp23Pre (c0 := mChain0) (d0 := mDexAcct) (m0 := fMktAcct) (fW0 := mPflWAcct)
    (fLp0 := fLpPflAcct) (ix := fOp23Ix) (sFast0 := mFastState0) (px := 1000000) (fq := 1000000)
    (side := 1) (longPtr := ACC_MEM_LO + 10568) (shortPtr := ACC_MEM_LO + 32216)
    (D := mD0Val) (M := fM0Val) (HL := mHL0Val) (HS := fHS0Val) (LL := fLL0Val) (LS := fLS0Val)
    mBundle (mkNonDup8 mBundle (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    mChain0_cdb rfl (by decide) rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide) mSerialize_eq_fast mFront_ok mCpi_ok (Or.inl rfl)
    (Or.inl ⟨rfl, rfl, rfl⟩) mPost_ok mWr_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    mRd_ok (by decide +kernel) (fun _ hLt => absurd hLt (by decide)) (by decide +kernel)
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
      fun _ _ hNe => absurd rfl hNe, by decide +kernel,
      fun _ hGt => absurd hGt (by decide +kernel), fun _ hGt => absurd hGt (by decide +kernel),
      fun _ hLt => absurd hLt (by decide +kernel), fun _ hLt => absurd hLt (by decide +kernel),
      fun _ hLt => absurd hLt (by decide +kernel), fun _ hLt => absurd hLt (by decide +kernel)⟩
    hD0Meta ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- **Issue #168 Concrete Compiled 2-Leg Long-Taker Witness (`takerIsLong = 1`, Partial Withdrawal)**. -/
theorem winner_fronted_multiLeg_long_partial_withdraw_witness :
    concreteTypedWorld.Inv mChain0 ∧
    (PortfolioHeader.readBytes mPflWAcct.data).legCount = 2 ∧
    (Market.readBytes fMktAcct.data).minMm = 1000 ∧
    (Market.readBytes mEthMktAcct.data).minMm = 1000 ∧
    (Market.readBytes mEthMktAcct.data).maxStaleness = 1000 ∧
    ∃ cClose cRealized cFinal m1 fW1 m2 fW2 dFinal fWFinal tokWFinal vltFinal,
      WinnerFrontedMultiLegTrace fKeys [mEthMktKey] ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
        fOp23Ix 150000 mChain0 cClose cRealized cFinal ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) cClose cRealized ∧
      AT fKeys.pid ConcreteIsOffCurvePda (fun _ => False)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) cRealized cFinal ∧
      cClose.accts fKeys.mktKey = some m1 ∧ cClose.accts fKeys.pflWKey = some fW1 ∧
      (Market.readBytes m1.data).insFronted = 5000 ∧
      (portfolioLayout.readSlotBytes fW1.data 0).posPnl = 5000 ∧
      cRealized.accts fKeys.mktKey = some m2 ∧ cRealized.accts fKeys.pflWKey = some fW2 ∧
      (Market.readBytes m2.data).insFronted = 10000 ∧
      (PortfolioHeader.readBytes fW2.data).capital = 255000 ∧
      portfolioLayout.readSlotBytes fW2.data 0 = zeroLeg ∧
      cFinal.accts fKeys.dexKey = some dFinal ∧ cFinal.accts fKeys.pflWKey = some fWFinal ∧
      cFinal.accts fKeys.tokWKey = some tokWFinal ∧ cFinal.accts fKeys.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 105000 ∧
      tokWFinal.splAmount = 650000 ∧ vltFinal.splAmount = 530000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).active = 1 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).side = SIDE_SHORT ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).cachedIm = 100000 ∧
      (portfolioLayout.readSlotBytes fWFinal.data 1).lockedMm = 50000 := by
  obtain ⟨P, hD, hM, hHL, hHS, hLL, hLS, hSL, _, hSlot, hT⟩ := mOp23Pre
  have hOpenSibs : OpenSiblingLegsPre mChain0 fKeys mPflWAcct 0 [mEthMktKey] (fun _ => mEthMktAcct) :=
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
  have hChain := winner_fronted_multiLeg_op23_op10_op7_chain
    (isOffCurve := ConcreteIsOffCurvePda) (isProgPda := fun _ => False)
    (allowedSigners := concreteTypedWorld.allowedSigners)
    (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
    (tokW0 := fTokWAcct) (mnt0 := fMintAcct) (vlt0 := mVaultAcct)
    (trailKeys := [mEthMktKey]) (mktAcct := fun _ => mEthMktAcct)
    fKeys P hT (by decide) hTrailDisj rfl rfl rfl
    (fun _ hj => absurd (hSL ▸ hj) (Nat.not_lt_zero _)) (hSL.symm ▸ hOpenSibs)
    (by
      rw [hD, hM, hHL, hHS, hLL, hLS, hSlot]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide,
        ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
          by decide, by decide, by decide, by decide⟩⟩)
    mSplPre
    ⟨by
      change fOwnerWKey ≠ concreteTypedWorld.vaultKey
      decide, fOwnerW_onCurve⟩
  simp only [hD, hM, hHL, hHS, hLL, hLS, hSL, hSlot] at hChain
  obtain ⟨cClose, cRealized, m1, fW1, m2, fW2, hAt1, _, hm1, hfW1, hM1Eq, _, _, _, hPnl1, _,
    hm2, hfW2, _, hIns2, _, hCap2, hZero2, hSib2, hAllW⟩ := hChain
  have hVlt0 : mVaultAcct.splAmount = 680000 := by decide +kernel
  have hTok0 : fTokWAcct.splAmount = 500000 := by decide +kernel
  obtain ⟨cFinal, dFinal, fWFinal, tokWFinal, vltFinal, hTr, hAt2, hdF, hfWF, htokF, hvltF,
    hCapF, hTokF, hVltF, hLegsF⟩ :=
    hAllW 150000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        rw [hVlt0]
        decide)
      (by
        rw [hTok0]
        decide)
  have hEthLeg := (hLegsF 1 (by decide)).trans (hSib2 1 (by decide) (by decide))
  exact ⟨mChain0_inv, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    cClose, cRealized, cFinal, m1, fW1, m2, fW2, dFinal, fWFinal, tokWFinal, vltFinal,
    hTr, hAt1, hAt2, hm1, hfW1, (congrArg Market.insFronted hM1Eq).trans (by decide), hPnl1,
    hm2, hfW2, hIns2, hCap2, hZero2, hdF, hfWF, htokF, hvltF, hCapF,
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

#print axioms winner_fronted_multiLeg_long_partial_withdraw_witness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedMultiLegWitness."

end Percolator.Verify.AbstractWinnerFrontedMultiLegWitness
