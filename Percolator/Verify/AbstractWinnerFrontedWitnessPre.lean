import Percolator.Verify.AbstractWinnerFrontedWitnessBase
import LeanSVM.Verify.Hygiene

/-!
Parametric `Op23ClosePre` builder (`mkOp23Pre`) turning a single-pass `op23PostCpiChecks`
verification and concrete readbacks into a full `Op23ClosePre` for any of the three concrete
fronting-enabled witnesses (Issues #162 and #168).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedWitnessPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto LeanSVM.Verify.HandlerAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedTradeCloseStep (findLegLoop_slot0)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractWinnerFrontedFixture Percolator.Verify.AbstractWinnerFrontedHarness
open Percolator.Verify.AbstractWinnerFrontedWitnessBase

private theorem hdr_span_ok {p : Ptr} (hp : p = ACC_MEM_LO + 10568 ∨ p = ACC_MEM_LO + 32216) :
    SpanValid p PortfolioHeader.size ∧ STACK_MEM_HI.toNat ≤ p.toNat ∧
    p.toNat + PortfolioHeader.size.toNat ≤ (ACC_MEM_LO + 53864).toNat := by
  rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩

/-- Parametric builder producing `Op23ClosePre` from single-pass `op23PostCpiChecks` + fast readbacks. -/
theorem mkOp23Pre {c0 : Chain} {d0 m0 fW0 fLp0 : ChainAcct} {ix : ByteArray}
    {sFast0 sM sC : SvmState} {f : MatcherFront} {px fq : UInt64} {side : UInt8}
    {longPtr shortPtr : Ptr} {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg}
    (b : TxSlotBundle c0 fMetas23 [fOwnerWKey] ix fProgId 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true) (hc0 : ChainDataBounded c0)
    (hSlot0 : c0.slot = 100) (hIxSz : ix.size ≤ PACKET_DATA_SIZE)
    (hd0 : c0.accts fKeys.dexKey = some d0) (hm0 : c0.accts fKeys.mktKey = some m0)
    (hfW0 : c0.accts fKeys.pflWKey = some fW0) (hfLp0 : c0.accts fKeys.lpPflKey = some fLp0)
    (hOwn : d0.owner = fProgId ∧ m0.owner = fProgId ∧ fW0.owner = fProgId)
    (hSz : d0.data.size = Dex.size.toNat ∧ fW0.data.size = portfolioLayout.totalSize.toNat ∧
      fLp0.data.size = portfolioLayout.totalSize.toNat ∧ m0.data.size = Market.size.toNat)
    (hMcSz : AmmOff.size.toNat ≤ (b.acct ⟨5, by decide⟩).data.size)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hSer : serializeTxWithCpi c0 fMetas23 [fOwnerWKey] ix fProgId fRealOracleAmmCpi = sFast0)
    (hFront : matcherFront ACC_MEM_LO sFast0 = .ok f sM)
    (hCpi : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hSide : side = 1 ∨ side = 0)
    (hPtrs : (side = 1 ∧ longPtr = ACC_MEM_LO + 10568 ∧ shortPtr = ACC_MEM_LO + 32216) ∨
      (side = 0 ∧ longPtr = ACC_MEM_LO + 32216 ∧ shortPtr = ACC_MEM_LO + 10568))
    (hPost : op23PostCpiChecks f sC px fq side longPtr shortPtr = true)
    (hWrBounds :
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
        sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
        sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
      inv.infos.all (fun info =>
        !cpiMetaAllowsWrite sM.mem inv info ||
        (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true)
    (hB5 : b.dataPtr 5 = ACC_MEM_LO + 53864) (hSz5 : (b.acct ⟨5, by decide⟩).data.size = 1856)
    (hB6 : b.dataPtr 6 = ACC_MEM_LO + 66056)
    (hPx : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat)
    (hRead0 : Dex.read sFast0 (ACC_MEM_LO + 96) = D ∧ Market.read sFast0 (ACC_MEM_LO + 66056) = M ∧
      PortfolioHeader.read sFast0 longPtr = HL ∧ PortfolioHeader.read sFast0 shortPtr = HS ∧
      Leg.read sFast0 (legPtrAt longPtr 0) = LL ∧ Leg.read sFast0 (legPtrAt shortPtr 0) = LS ∧
      readPubkey sFast0 (ACC_MEM_LO + 65976) = fMktKey)
    (hBasic : M.status = STATUS_ACTIVE ∧ LL.active ≠ 0 ∧ LS.active ≠ 0 ∧ LL.side = SIDE_LONG ∧
      LS.side = SIDE_SHORT ∧ LL.market = fMktKey ∧ LS.market = fMktKey ∧
      LL.marketId = M.marketId ∧ LS.marketId = M.marketId ∧
      0 < M.oiLong.toNat ∧ 0 < M.oiShort.toNat ∧ M.oiLong ≤ M.rawBasisLong ∧
      M.oiShort ≤ M.rawBasisShort ∧ LL.rawBasis ≤ M.rawBasisLong ∧ LS.rawBasis ≤ M.rawBasisShort ∧
      fq ≤ sideCapVal M.oiLong M.rawBasisLong LL.rawBasis ∧
      fq ≤ sideCapVal M.oiShort M.rawBasisShort LS.rawBasis ∧
      (LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq > 0 →
        0 < (legCloseCapVal (LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)
          (M.oiLong - fq) (M.rawBasisLong - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)).toNat) ∧
      (LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq > 0 →
        0 < (legCloseCapVal (LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)
          (M.oiShort - fq) (M.rawBasisShort - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)).toNat) ∧
      (LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq → 1 ≤ M.activeLegs.toNat) ∧
      (LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq →
        1 ≤ (TypedReduceOnlyOffMark.debitedMkt M LL
          (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)).activeLegs.toNat))
    (hEmptyL : px ≠ 0 → px < M.markPrice → ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      (Leg.read sFast0 (legPtrAt longPtr j)).active = 0)
    (hNoGt : ¬ (px > M.markPrice))
    (hMath : WitnessMath D M HL HS LL LS px fq)
    (hD0Meta : D.magic = MAGIC_DEX ∧ D.quoteMint = fKeys.mintKey ∧ D.vaultPda = fKeys.vaultKey ∧
      D.decimals = (Dex.readBytes d0.data).decimals ∧ D.vaultBump = (Dex.readBytes d0.data).vaultBump)
    (hM0Meta : M.magic = MAGIC_MARKET ∧ M.dex = fKeys.dexKey ∧ M.status = STATUS_ACTIVE)
    (hH0Meta : (if side = 1 then HL else HS).magic = MAGIC_PORTFOLIO ∧
      (if side = 1 then HL else HS).dex = fKeys.dexKey ∧
      (if side = 1 then HL else HS).owner = fKeys.ownerWKey) :
    ∃ P : Op23ClosePre fKeys c0 d0 m0 fW0 fLp0 ix px fq,
      P.H.D = D ∧ P.H.M = M ∧ P.H.HL = HL ∧ P.H.HS = HS ∧ P.H.LL = LL ∧ P.H.LS = LS ∧
      P.H.slotL = 0 ∧ P.H.slotS = 0 ∧ P.tail.sCore.slot = 100 ∧ P.tail.offer.takerIsLong = side := by
  obtain ⟨sL, o, sK, hMcRet, hSetup, hRead, hWrite, hP, hV⟩ := op23PostCpiChecks_elim hPost
  have hFrontB : matcherFront ACC_MEM_LO
      (b.sPreCpi (oracleAmmCpiHandler fKeys.matcherProgKey c0.slot)) = .ok f sM := by
    change matcherFront ACC_MEM_LO (serializeTxWithCpi c0 fMetas23 [fOwnerWKey] ix fProgId
      (oracleAmmCpiHandler fMatcherProgKey c0.slot)) = .ok f sM
    rw [hSlot0, hSer]
    exact hFront
  obtain ⟨_, _, cs', _, _, hCallEq⟩ := op23_callee_linked_amm_entry fKeys b hFrontB hCpi
  have hCpiFrame : MemStackOr sM sC (dirtyData b [⟨5, by decide⟩]) :=
    cpiFrame_of_allowed_gen b (hNd ⟨5, by decide⟩) hCpi hCallEq hWrBounds hB5 hSz5
  have hSetupFrame : MemStackOr sC sL (fun _ => False) :=
    frameSetup_aux_gen hV.1 hV.2.1 hV.2.2.1 hSetup
  have hLP : longPtr = ACC_MEM_LO + 10568 ∨ longPtr = ACC_MEM_LO + 32216 :=
    hPtrs.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1)
  have hSP : shortPtr = ACC_MEM_LO + 10568 ∨ shortPtr = ACC_MEM_LO + 32216 :=
    hPtrs.elim (fun h => Or.inr h.2.2) (fun h => Or.inl h.2.2)
  have hQf : QuadFrame f.dData (AccountView.dataPtr o.mkt)
      (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong)
      (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong) := by
    rw [hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rcases hPtrs with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact quadFrame_val_gen
    · exact quadFrame_val_swap
  let tail : SettledMatcherTailReady f sC px fq :=
    { sLoop := sL, offer := o, sCore := sK, setup := hSetup, read := hRead, write := hWrite,
      frame := hSetupFrame, slot := hV.2.2.2.1, context := hV.2.2.2.2.1, count := hV.2.2.2.2.2.1,
      modeOk := Or.inl hP.2.2.2.2.2.1, stackLe := hV.2.2.2.2.2.2.1,
      room := ⟨hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.1⟩, align := hV.2.2.2.2.2.2.2.2.2.1,
      ctxAbove := hV.2.2.2.2.2.2.2.2.2.2.1, ctxHi := hV.2.2.1,
      argsBound := hV.2.2.2.2.2.2.2.2.2.2.2.1,
      argsBase := hV.2.2.2.2.2.2.2.2.2.2.2.2.1, quad := hQf }
  have hWF := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans tail.argsBound hV.2.1) (Nat.le_refl _) hWrite
  have hSlotCore : tail.sCore.slot = 100 :=
    hWF.2.2.1.trans (tail.slot.trans hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hCoreEq {p : Ptr} {sz : UInt64} {x : Ptr}
      (hHi : STACK_MEM_HI.toNat ≤ p.toNat)
      (hOut : p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
        (ACC_MEM_LO + 53864).toNat + 1856 + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
      (hx : inSpan p sz x) : tail.sCore.mem x = sFast0.mem x :=
    coreMemEq_of_span b hSer hFront hCpiFrame hSetupFrame hWF.1 hB5 hSz5 hHi hOut hx
  have hLPtr : offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong = longPtr :=
    hP.2.2.2.2.2.1 ▸ hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSPtr : offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong = shortPtr :=
    hP.2.2.2.2.2.1 ▸ hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRdD : Dex.read tail.sCore f.dData = D := by
    rw [hP.1]
    exact (Dex.read_eq_of_mem_agree (by decide) fun _ hx =>
      (hCoreEq (by decide) (Or.inl (by decide)) hx).symm).trans hRead0.1
  have hRdM : Market.read tail.sCore (AccountView.dataPtr tail.offer.mkt) = M := by
    rw [hP.2.2.2.2.1]
    exact (Market.read_eq_of_mem_agree (by decide) fun _ hx =>
      (hCoreEq (by decide) (Or.inr (by decide)) hx).symm).trans hRead0.2.1
  have hRdHL : PortfolioHeader.read tail.sCore (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong) = HL := by
    obtain ⟨hs, hhi, hou⟩ := hdr_span_ok hLP
    rw [hLPtr]
    exact (PortfolioHeader.read_eq_of_mem_agree hs fun _ hx => (hCoreEq hhi (Or.inl hou) hx).symm).trans hRead0.2.2.1
  have hRdHS : PortfolioHeader.read tail.sCore (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong) = HS := by
    obtain ⟨hs, hhi, hou⟩ := hdr_span_ok hSP
    rw [hSPtr]
    exact (PortfolioHeader.read_eq_of_mem_agree hs fun _ hx => (hCoreEq hhi (Or.inl hou) hx).symm).trans hRead0.2.2.2.1
  have hRdLL : Leg.read tail.sCore (legPtrAt (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong) 0) = LL := by
    obtain ⟨_, hhi, hou, hlt⟩ := legPtrAt_bounds hLP (j := 0) (by decide)
    rw [hLPtr]
    exact (Leg.read_eq_of_mem_agree ⟨hhi, hlt⟩ fun _ hx => (hCoreEq hhi (Or.inl hou) hx).symm).trans hRead0.2.2.2.2.1
  have hRdLS : Leg.read tail.sCore (legPtrAt (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong) 0) = LS := by
    obtain ⟨_, hhi, hou, hlt⟩ := legPtrAt_bounds hSP (j := 0) (by decide)
    rw [hSPtr]
    exact (Leg.read_eq_of_mem_agree ⟨hhi, hlt⟩ fun _ hx => (hCoreEq hhi (Or.inl hou) hx).symm).trans hRead0.2.2.2.2.2.1
  have hRdKey : readPubkey tail.sCore (AccountView.keyPtr tail.offer.mkt) = fMktKey := by
    rw [hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact (readPubkey_eq_of_mem_agree (by decide) fun _ hx =>
      hCoreEq (p := ACC_MEM_LO + 65976) (sz := 32) (by decide) (Or.inr (by decide)) hx).trans hRead0.2.2.2.2.2.2
  have hFresh : tail.sCore.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = sC.stackSp - 40 := by
    rw [hWF.2.2.2.2.2.2.2.2, hV.2.2.2.2.2.2.2.2.2.2.2.2.1, TradeArgs.freshCtxOff]
    exact matcherBackSetup_fresh ⟨hV.1, hV.2.1⟩ tail.ctxAbove (Nat.le_trans tail.ctxHi (by decide)) hSetup
  let H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong) tail.offer.argsBuf tail.sCore :=
    { D := D, M := M, HL := HL, HS := HS, LL := LL, LS := LS, slotL := 0, slotS := 0,
      mktKey := AccountView.keyPtr tail.offer.mkt, qty := fq, execPrice := px,
      freshCtx := sC.stackSp - 40, allowWide := 0, hiL := by decide, hiS := by decide,
      room := ⟨hWF.2.1.symm ▸ tail.room.1, hWF.2.1.symm ▸ tail.room.2⟩,
      align := hWF.2.1.symm ▸ tail.align, modeRead := fun _ => hWF.2.2.2.2.1.trans hP.2.2.2.2.2.1,
      argsRead := ⟨hWF.2.2.2.1,
        hWF.2.2.2.2.2.1.trans (by
          rw [hP.2.2.2.2.2.2.2.2]
          rfl),
        hWF.2.2.2.2.2.2.1, hWF.2.2.2.2.2.2.2.1, hFresh⟩,
      cL := ⟨hRdD, hRdM, hRdHL, hRdLL, MemStackOr.refl _ _⟩,
      cS := ⟨hRdD, hRdM, hRdHS, hRdLS, MemStackOr.refl _ _⟩,
      statusOk := Or.inl hBasic.1,
      findL := findLegLoop_slot0 hRdLL hBasic.2.1 hBasic.2.2.2.2.2.2.2.1,
      findS := findLegLoop_slot0 hRdLS hBasic.2.2.1 hBasic.2.2.2.2.2.2.2.2.1,
      mktKeyL := hBasic.2.2.2.2.2.1.trans hRdKey.symm, mktKeyS := hBasic.2.2.2.2.2.2.1.trans hRdKey.symm,
      mktKeyValid := by
        rw [hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        decide,
      mktKeyNotStack := by
        rw [hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        intro x hx
        have hHi : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 65976).toNat := by decide
        unfold inSpan at hx
        omega,
      actL := hBasic.2.1, actS := hBasic.2.2.1, sideL := hBasic.2.2.2.1, sideS := hBasic.2.2.2.2.1,
      oiLPos := hBasic.2.2.2.2.2.2.2.2.2.1, oiSPos := hBasic.2.2.2.2.2.2.2.2.2.2.1,
      adlL := hBasic.2.2.2.2.2.2.2.2.2.2.2.1, adlS := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.1,
      mktL := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mktS := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qtyPos := hPx.2.2,
      leL := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, leS := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      remPosL := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      remPosS := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      cntL := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      cntS := hBasic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      settleL := hMath.settleL, settleS := hMath.settleS,
      fullMmL := hSlotCore.symm ▸ hMath.fullMmL, fullImL := hSlotCore.symm ▸ hMath.fullImL,
      fullMmS := hSlotCore.symm ▸ hMath.fullMmS, fullImS := hSlotCore.symm ▸ hMath.fullImS,
      fitsRedL := hSlotCore.symm ▸ hMath.fitsRedL, fitsRedS := hSlotCore.symm ▸ hMath.fitsRedS,
      clampOk := hMath.clampOk, sprBound := hMath.sprBound,
      payS := hSlotCore.symm ▸ hMath.payS, recvL := hSlotCore.symm ▸ hMath.recvL,
      payL := hSlotCore.symm ▸ hMath.payL, recvS := hSlotCore.symm ▸ hMath.recvS,
      freshNz := fun _ _ h0 => by
        have hSp := hV.1
        have h40n : (40 : UInt64).toNat = 40 := rfl
        have hSub : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have hZ : (sC.stackSp - 40).toNat = 0 := congrArg UInt64.toNat h0
        omega,
      multiGateL := fun hNz hLt t hBel _ hL0 _ hSib => by
        rw [hSlotCore] at hL0 ⊢
        have hTsp : t.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
          Nat.le_trans hBel.2 (hWF.2.1.symm ▸ tail.room.2)
        refine ⟨(hMath.postCapL hNz hLt).1, (hMath.postCapL hNz hLt).2, hTsp, ?_⟩
        intro u hU j hj
        dsimp only
        intro hAct hSideL
        obtain ⟨_, hhi, hou, hlt⟩ := legPtrAt_bounds hLP hj
        have hLegU : Leg.read u (legPtrAt (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong) j) =
            Leg.read t (legPtrAt (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong) j) := by
          rw [hLPtr]
          refine Leg.read_eq_of_mem_agree ⟨hhi, hlt⟩ fun x hx => ?_
          unfold inSpan at hx
          exact (hU.1 x (fun h => h.elim (fun hlt' => by omega) False.elim)).symm
        rw [hLegU] at hAct hSideL
        by_cases h0 : j = 0
        · subst h0
          rw [hL0] at hSideL
          exact absurd (hMath.postFlatL hNz hLt) hSideL
        · rw [hSib j hj h0, hLPtr] at hAct
          have hEq0 : Leg.read tail.sCore (legPtrAt longPtr j) = Leg.read sFast0 (legPtrAt longPtr j) :=
            Leg.read_eq_of_mem_agree ⟨hhi, hlt⟩ fun _ hx => (hCoreEq hhi (Or.inl hou) hx).symm
          rw [hEq0] at hAct
          exact absurd (hEmptyL hNz hLt j hj h0) hAct,
      multiGateS := fun _ hGt => absurd hGt hNoGt }
  let P : Op23ClosePre fKeys c0 d0 m0 fW0 fLp0 ix px fq :=
    { sM := sM, sC := sC, f := f, b := b, hNd := hNd, hDistinct := fDistinct12, hc0 := hc0,
      hIxSz := hIxSz, hd0 := hd0, hm0 := hm0, hfW0 := hfW0, hfLp0 := hfLp0, hOwn := hOwn, hSz := hSz,
      hMcSz := hMcSz, hLen := hLen, hOp := hOp, front := hFrontB, syscall := hCpi,
      hCpiFrame := hCpiFrame, mcRet := hMcRet, tail := tail, hMode := hP.2.2.2.2.2.1,
      hSide := hP.2.2.2.2.2.2.1.symm ▸ hSide, hMkt := hP.2.2.2.2.1.trans hB6.symm,
      hQuoteOk := ⟨hPx.1, hPx.2.1, hPx.2.2, hP.2.2.2.2.2.2.2.1.symm ▸ Nat.le_refl _,
        by
          rw [hP.2.2.2.2.2.2.2.2]
          unfold offerLimitOk
          simp⟩,
      H := H, hD0Meta := hD0Meta, hM0Meta := hM0Meta,
      hH0Meta := hP.2.2.2.2.2.2.1.symm ▸ hH0Meta }
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSlotCore, hP.2.2.2.2.2.2.1⟩

#print axioms mkOp23Pre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedWitnessPre."

end Percolator.Verify.AbstractWinnerFrontedWitnessPre
