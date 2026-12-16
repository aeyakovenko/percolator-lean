import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.StructFrameAuto
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedLiqMultiLegExists

/-!
Constructive multi-leg IM admission and off-mark reducing closes for issue #118.
The locked traversal covers every open slot. Settlement, bilateral reduction, and spread
transfer reuse the off-mark proof decomposition. The op 23 factorization exposes its actual
syscall, stack setup, response validation, argument stores, and reducing Core invocation.
-/

namespace Percolator.Verify.TypedReduceOnlyMultiLegDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedCompanionSuite Percolator.Verify.TypedReduceOnlyAdmission
open Percolator.Verify.TypedReduceOnlyForwardPrefix Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMultiMarketOutageExit

open LeanSVM.CPI
open LeanSVM.Verify.StructFrameAuto
open Percolator.Verify.TypedReduceOnlyOffMark

theorem checkAllLegsFreshLoop_locked_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : freshCtx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (locked : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot true t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx true s = .ok () t ∧ P (max idx.toNat 8) t := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    exact ⟨s, rfl, (Nat.max_eq_left (ge8_of_ge hi)).symm ▸ initial⟩
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have hn := succ_toNat h8
    have next (t) (ht : P (idx.toNat + 1) t) :=
      checkAllLegsFreshLoop_locked_compose p freshCtx curSlot (idx + 1) t P (hn.symm ▸ ht) nonzero
        (fun j u hj => skip j u (by omega)) (fun j u hj => fresh j u (by omega))
        (fun j u hj => locked j u (by omega)) (fun j u hj => live j u (by omega))
    have endIdx : max (idx + 1).toNat 8 = max idx.toNat 8 := by omega
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true :=
        fun h => absurd ha (bne_iff_ne.mp h)
      exact ⟨t, by svm_fwd using [run], endIdx ▸ post⟩
    · by_cases hs : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT
      · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
        have hab := bne_iff_ne.mpr ha
        have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true :=
          fun h => absurd hs (bne_iff_ne.mp h)
        exact ⟨t, by svm_fwd using [run], endIdx ▸ post⟩
      · have hl := locked idx s (Nat.le_refl _) h8 initial ha hs
        have hlock : (s.readU8 (legPtrAt p idx + Leg.bankruptMarkOff) == 0 &&
            decide (s.readU64 (legPtrAt p idx + Leg.lockedMmOff) ≥
              s.readU64 (legPtrAt p idx + Leg.cachedMmOff))) = true :=
          (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hl.1, decide_eq_true hl.2⟩
        have stamp := fresh idx s (Nat.le_refl _) h8 initial ha hs
        obtain ⟨u, check, hu⟩ := live idx s (Nat.le_refl _) h8 initial ha hs
        obtain ⟨t, run, post⟩ := next u hu
        have hab := bne_iff_ne.mpr ha
        have hsb := bne_iff_ne.mpr hs
        have htb := beq_iff_eq.mpr stamp
        have hcb := bne_iff_ne.mpr nonzero
        exact ⟨t, by svm_fwd using [check, run], endIdx ▸ post⟩
termination_by 8 - idx.toNat
decreasing_by
  have _ := succ_toNat (lt8_of_not_ge hi)
  omega

/-- The locked verifier writes only below its entry stack pointer. -/
theorem verifyLegMktFresh_locked_below {p lp ctx slot : Ptr} {s t : SvmState}
    (room : StackRoom s 40) (run : verifyLegMktFresh p lp ctx slot true s = .ok () t) :
    Below s t (fun _ => False) := by
  have frame : AccountFrameAuto.StepFrame (fun _ => False) 40 s t := by
    unfold verifyLegMktFresh verifyLegFreshAgainstMkt at run
    svm_symexec +split run using [TypedTradeAndLiqSpecs.findMktInArrLoop_pure,
      TypedTradeAndLiqSpecs.findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame,
      Specs.ceilSat_frame]
    all_goals
      subst_vars
      first
      | exact by svm_step_compose
      | exact AccountFrameAuto.StepFrame.refl _ _ _
  exact ⟨frame.mem, frame.spLe⟩

/-- Locked data for every open slot, stable under the verifier's arithmetic stack writes.
No restriction is placed on how many sibling legs are open. -/
def LockedPortfolio (p ctx cur : Ptr) (s : SvmState) : Prop :=
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
  ∀ t, Below s t (fun _ => False) → ∀ j : UInt64, j.toNat < 8 →
    let l := Leg.read t (legPtrAt p j)
    l.active ≠ 0 → l.side ≠ SIDE_FLAT →
    l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧
    ∃ sup : SuppliedLiveLeg p (legPtrAt p j) ctx cur t,
      l.cachedIm.toNat = newMarginNat l (Market.read t (AccountView.dataPtr sup.market))
        (Market.read t (AccountView.dataPtr sup.market)).imBps

/-- Construct the locked traversal for an arbitrary subset of the eight slots. -/
theorem checkAllLegsFreshLoop_multi_locked_exists (p ctx cur : Ptr) (s : SvmState)
    (nz : ctx ≠ 0) (room : StackRoom s 320) (h : LockedPortfolio p ctx cur s) :
    ∃ t, checkAllLegsFreshLoop p ctx cur 0 true s = .ok () t ∧ MemStackOr s t (fun _ => False) := by
  let P (n : Nat) (t : SvmState) :=
    Below s t (fun _ => False) ∧ StackRoom t ((8 - n) * 40)
  obtain ⟨t, run, post⟩ := checkAllLegsFreshLoop_locked_compose p ctx cur 0 s P
    ⟨⟨fun _ hx => rfl, Nat.le_refl _⟩, room⟩ nz
    (fun j t _ _ ht => ⟨ht.1, ht.2.mono (by omega)⟩)
    (fun j t _ hj ht ha hs => (h.2 t ht.1 j hj ha hs).1)
    (fun j t _ hj ht ha hs => ⟨(h.2 t ht.1 j hj ha hs).2.1, (h.2 t ht.1 j hj ha hs).2.2.1⟩)
    (fun j t _ hj ht ha hs => by
      obtain ⟨sup, im⟩ := (h.2 t ht.1 j hj ha hs).2.2.2
      obtain ⟨u, check, step⟩ := verifyLegMktFresh_locked_exists sup (ht.2.mono (by omega)) im
      refine ⟨u, check, ht.1.trans (verifyLegMktFresh_locked_below (ht.2.mono (by omega)) check), ?_⟩
      exact step.1.room_after (ht.2.mono (by omega)))
  exact ⟨t, run, post.1.1.to_memStackOr room.2⟩

/-- Portfolio IM admission with any `k ≤ 8` open legs, using the locked traversal. -/
theorem requirePortfolioIm_multi_exists (p ctx cur : Ptr) (s : SvmState)
    (vp : SpanValid p PflOff.size) (nz : ctx ≠ 0) (room : StackRoom s 320)
    (h : LockedPortfolio p ctx cur s)
    (fit : (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat < 2 ^ 64)
    (cover : (PortfolioHeader.read s p).totalIm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p ctx cur s = .ok () t ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨t, loop, mem⟩ := checkAllLegsFreshLoop_multi_locked_exists p ctx cur s nz room h
  have rh := PortfolioHeader.read_eq_of_memStackOr (SpanValid.mono (by decide) vp) mem (fun _ _ hf => hf)
  refine ⟨t, ?_, mem⟩
  unfold requirePortfolioIm
  refine bind_step loop (bind_step (fieldRun PortfolioHeader.capital rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm rh) (bind_step (checkedAdd64_succeeds _ _ t fit)
    (bind_step (fieldRun PortfolioHeader.totalIm rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fit] using cover

structure MultiOffMarkHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  allowWide : UInt8
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  room : MathSpecs.StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : reqMode = 1 → s.readU8 (args + TradeArgs.modeOff) = 1
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ LL.rawBasis
  leS : qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  multiGateL : execPrice ≠ 0 → execPrice < M.markPrice →
    let Hpost := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : execPrice ≠ 0 → execPrice > M.markPrice →
    let Hpost := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t

abbrev MultiMode1Hyps := MultiOffMarkHyps 576 1
abbrev MultiNettedHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  MultiOffMarkHyps 616 4 d m pSeller pBuyer args s

theorem tradeCore_mode1_multi_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : MultiMode1Hyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeCore_mode1_of_imGates (by decide) qf
    { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
      slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
      execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
      hiL := H.hiL, hiS := H.hiS, room := H.room, align := H.align
      modeRead := H.modeRead rfl, argsRead := H.argsRead, cL := H.cL, cS := H.cS
      statusOk := H.statusOk, findL := H.findL, findS := H.findS
      mktKeyL := H.mktKeyL, mktKeyS := H.mktKeyS, mktKeyValid := H.mktKeyValid
      mktKeyNotStack := H.mktKeyNotStack, actL := H.actL, actS := H.actS
      sideL := H.sideL, sideS := H.sideS, entryL := H.entryL, entryS := H.entryS
      pnlL := H.pnlL, pnlS := H.pnlS, noAdlL := H.noAdlL, noAdlS := H.noAdlS
      qtyPos := H.qtyPos, leL := H.leL, leS := H.leS, mktL := H.mktL, mktS := H.mktS
      cntL := H.cntL, cntS := H.cntS, fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
      fullMmL := H.fullMmL, fullImL := H.fullImL, fullMmS := H.fullMmS, fullImS := H.fullImS
      fitsRedL := H.fitsRedL, fitsRedS := H.fitsRedS, clampOk := H.clampOk, sprBound := H.sprBound
      payS := H.payS, recvL := H.recvL, payL := H.payL, recvS := H.recvS, freshNz := H.freshNz }
    (fun s5 h0 hGt' hNz room5 hBel05 c5S' hOtherS5 => by
      obtain ⟨hFit, hCov, hLocked⟩ := H.multiGateS h0 hGt' s5 hBel05 c5S'.rh c5S'.rl c5S'.rm hOtherS5
      exact requirePortfolioIm_multi_exists pS H.freshCtx s.slot s5 qf.pfS.vp hNz
        (room5.mono (by omega)) hLocked (c5S'.rh.symm ▸ hFit) (c5S'.rh.symm ▸ hCov))
    (fun s5 h0 hLt' hNz room5 hBel05 c5L' hOtherL5 => by
      obtain ⟨hFit, hCov, hLocked⟩ := H.multiGateL h0 hLt' s5 hBel05 c5L'.rh c5L'.rl c5L'.rm hOtherL5
      exact requirePortfolioIm_multi_exists pL H.freshCtx s.slot s5 qf.pfL.vp hNz
        (room5.mono (by omega)) hLocked (c5L'.rh.symm ▸ hFit) (c5L'.rh.symm ▸ hCov))

private theorem netted_multiGate_lift {d m pL pS freshCtx : Ptr} {s0 s7 t : SvmState} {p : Ptr}
    {pf : PFrame d m p} {slot : UInt64} {Hpost : PortfolioHeader}
    {Lpost : Leg} {Mpost : Market} {cmp : Prop}
    (hSp : s7.stackSp.toNat ≤ s0.stackSp.toNat)
    (hB07 : HandlerAuto.MemBelowSpOr s0 s7 (QuadWall d m pL pS))
    (hMem07 : MemStackOr s0 s7 (fun _ => False))
    (hMemT : Below s7 t (QuadWall d m pL pS))
    (hPt : PortfolioHeader.read t p = Hpost)
    (hLt : Leg.read t (legPtrAt p slot) = Lpost)
    (hMt : Market.read t m = Mpost)
    (hSib : ∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s7 (legPtrAt p j))
    (hg : cmp → ∀ u : SvmState, Below s0 u (QuadWall d m pL pS) →
      PortfolioHeader.read u p = Hpost → Leg.read u (legPtrAt p slot) = Lpost →
      Market.read u m = Mpost →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read u (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio p freshCtx s0.slot u) :
    cmp →
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
    Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
    LockedPortfolio p freshCtx s0.slot t := by
  intro h0
  exact hg h0 t (Below.trans ⟨hB07, hSp⟩ hMemT) hPt hLt hMt (fun j hj hNe =>
    (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (pf.leg hj).vl hMem07 fun _ _ hf => hf))

theorem tradeNettedCore_reducing_multi_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : MultiNettedHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeNettedCore_reducing_of_mode1 (by decide) qf H.hiL H.hiS H.room H.align H.argsRead H.cL H.cS
    H.findL H.findS H.mktKeyValid H.sideL H.sideS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
    (fun subArgs s7 hRoom7 hAlign7 hSlot7 hSp7le hMem07 hMemB07 hRdMd hArgs7 cL7 cS7 hFL7 hFS7 hMk7 =>
      tradeCore_mode1_multi_exists qf
        { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
          slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
          execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
          hiL := H.hiL, hiS := H.hiS, room := hRoom7, align := hAlign7
          modeRead := fun _ => hRdMd, argsRead := hArgs7, cL := cL7, cS := cS7
          statusOk := H.statusOk, findL := hFL7, findS := hFS7
          mktKeyL := hMk7.symm ▸ H.mktKeyL, mktKeyS := hMk7.symm ▸ H.mktKeyS
          mktKeyValid := H.mktKeyValid, mktKeyNotStack := H.mktKeyNotStack
          actL := H.actL, actS := H.actS, sideL := H.sideL, sideS := H.sideS
          entryL := H.entryL, entryS := H.entryS, pnlL := H.pnlL, pnlS := H.pnlS
          noAdlL := H.noAdlL, noAdlS := H.noAdlS, qtyPos := H.qtyPos, leL := H.leL, leS := H.leS
          mktL := H.mktL, mktS := H.mktS, cntL := H.cntL, cntS := H.cntS
          fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
          fullMmL := hSlot7 ▸ H.fullMmL, fullImL := hSlot7 ▸ H.fullImL
          fullMmS := hSlot7 ▸ H.fullMmS, fullImS := hSlot7 ▸ H.fullImS
          fitsRedL := hSlot7 ▸ H.fitsRedL, fitsRedS := hSlot7 ▸ H.fitsRedS
          clampOk := H.clampOk, sprBound := H.sprBound
          payS := hSlot7 ▸ H.payS, recvL := hSlot7 ▸ H.recvL
          payL := hSlot7 ▸ H.payL, recvS := hSlot7 ▸ H.recvS, freshNz := H.freshNz
          multiGateL := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
            rw [hSlot7] at hPt hLt ⊢
            exact netted_multiGate_lift (pf := qf.pfL) hSp7le hMemB07 hMem07 hMemT hPt hLt hMt hSib
              (fun hC => H.multiGateL h0 hC) hCmp
          multiGateS := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
            rw [hSlot7] at hPt hLt ⊢
            exact netted_multiGate_lift (pf := qf.pfS) hSp7le hMemB07 hMem07 hMemT hPt hLt hMt hSib
              (fun hC => H.multiGateS h0 hC) hCmp })

/-- Exact stack serialization before the matcher syscall. -/
def matcherCpiWire (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr)
    (packedMeta : UInt64) : SolanaM (Ptr × Ptr × UInt64) := do
  let nInfos := packedMeta &&& 3
  let reqLen := packedMeta >>> 8
  let buf   ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 88
  writeMeta metas matcherCtx 1 0
  writeAccountInfo infos matcherCtx
  if nInfos >= 2 then
    writeMeta (metas + 16) extraAcc 0 0
    writeAccountInfo (infos + 56) extraAcc
  if nInfos == 3 then
    writeMeta (metas + 32) lpPfl 0 0
    writeAccountInfo (infos + 112) lpPfl
  writeInstruction buf (AccountView.keyPtr matcherProg) metas nInfos reqPtr reqLen
  pure (buf, infos, nInfos)

/-- Values carried across the actual matcher CPI in op 23. -/
structure MatcherFront where
  dData : Ptr
  takerData : Ptr
  lpData : Ptr
  mcData : Ptr
  reqSeq : UInt64
  n : UInt64
  k : UInt64
  ixPtr : Ptr
  progId : Ptr
  mktArr : Ptr
  afterMkts : Ptr
  ctxBuf : Ptr
  wire : Ptr × Ptr × UInt64

/-- Compiled op 23 prefix, ending immediately before its external syscall. -/
def matcherFront (input : Ptr) : SolanaM MatcherFront := do
  let (n, _, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 20) Err.invalidInstructionData
  let k8 ← loadU8 ix.ptr 1
  let k := k8.toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 6 + k) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 2 + k * 18) Err.invalidInstructionData

  let (dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, _, _) ←
    TradeWithMatcherPrefixAccs.unpack input
  let mkt0 ← AccountView.nextCursor matcherCtx
  requireSigner takerOwner
  requireWritable dex
  requireWritable takerPfl
  requireWritable lpPfl
  requireWritable matcherCtx
  requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

  let dData     := AccountView.dataPtr dex
  let takerData := AccountView.dataPtr takerPfl
  let lpData    := AccountView.dataPtr lpPfl
  PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex lpData    (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch

  -- Pin LP-authorized `matcherCtx` owned by executable external `matcherProg != progId`!
  SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
  PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
  SolanaM.require (← AccountView.isExecutable matcherProg) PErr.invalidMatcher
  requireKeyNe (AccountView.keyPtr matcherProg) progId PErr.invalidMatcher
  requireKeyEq (AccountView.ownerPtr matcherCtx) (AccountView.keyPtr matcherProg) PErr.invalidMatcher
  SolanaM.require ((← AccountView.dataLen matcherCtx) >= 16 + k * 16) PErr.invalidMatcher

  let mcData  := AccountView.dataPtr matcherCtx
  let preSeq  ← MatcherRetHeader.get_seq mcData
  let reqSeq  := preSeq + 1
  let curSlot ← Core.Kernels.getClockSlot

  let mktArr  ← stackAlloc 64
  let reqBuf  ← stackAlloc 416
  let ctxBuf  ← stackAlloc 56
  storeU8  reqBuf 0  2
  storeU8  reqBuf 1  k8
  storeU64 reqBuf 8  (← PortfolioHeader.get_capital lpData)
  storeU64 reqBuf 16 curSlot
  storeU64 reqBuf 24 reqSeq
  storeU64 ctxBuf 0  (AccountView.keyPtr dex)
  storeU64 ctxBuf 8  progId
  storeU64 ctxBuf 16 ix.ptr
  storeU64 ctxBuf 24 mktArr
  storeU64 ctxBuf 32 reqBuf
  storeU64 ctxBuf 40 k
  storeU64 ctxBuf 48 curSlot

  let afterMkts ← _root_.Percolator.Core.TradeAndLiqOps.prepMatcherOffersLoop mkt0 ctxBuf 0
  let reqLen := 32 + k * 48
  let wire ← if n >= 7 + k then do
      SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
      matcherCpiWire matcherProg matcherCtx afterMkts lpPfl reqBuf ((reqLen <<< 8) ||| 3)
    else matcherCpiWire matcherProg matcherCtx 0 0 reqBuf ((reqLen <<< 8) ||| 1)
  pure ⟨dData, takerData, lpData, mcData, reqSeq, n, k, ix.ptr, progId, mktArr, afterMkts, ctxBuf, wire⟩

/-- The stack-backed freshness context and argument buffer allocated after matcher validation. -/
def matcherBackSetup (f : MatcherFront) : SolanaM Unit := do
  let trailCnt := if f.n > 6 + f.k then f.n - (6 + f.k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0  f.progId
  storeU64 freshCtx 8  f.mktArr
  storeU64 freshCtx 16 f.k
  storeU64 freshCtx 24 f.afterMkts
  storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 f.ctxBuf 0  f.ixPtr
  storeU64 f.ctxBuf 8  f.mktArr
  storeU64 f.ctxBuf 16 f.mcData
  storeU64 f.ctxBuf 24 f.k
  storeU64 f.ctxBuf 32 argsBuf

/-- The five disjoint stores initialize the freshness record exactly. -/
theorem matcherFreshStores_words (f : MatcherFront) (s : SvmState) (base : Ptr)
    (fits : base.toNat + 40 ≤ 2 ^ 64) :
    let u := ((((s.writeU64 (base + 0) f.progId).writeU64 (base + 8) f.mktArr).writeU64
      (base + 16) f.k).writeU64 (base + 24) f.afterMkts).writeU64 (base + 32)
        (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)
    u.readU64 (base + 0) = f.progId ∧ u.readU64 (base + 8) = f.mktArr ∧
      u.readU64 (base + 16) = f.k ∧ u.readU64 (base + 24) = f.afterMkts ∧
      u.readU64 (base + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_raw_read

private theorem wspan_lt_bound {a off : Ptr} {bound : Nat} {x : Ptr}
    (ha : a.toNat + 40 ≤ bound) (hbd : bound ≤ 2 ^ 64) (ho : off.toNat + 8 ≤ 40)
    (hw : SymExec.WSpan (a + off) 8 x) : x.toNat < bound := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [SymExec.WSpan.iff_inSpanNat (by omega)] at hw
  unfold inSpanNat at hw
  omega

private theorem matcherBackSetup_exec {f : MatcherFront} {s t : SvmState}
    (room : StackRoom s 80) (above : s.stackSp.toNat ≤ f.ctxBuf.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (run : matcherBackSetup f s = .ok () t) :
    t.stackSp.toNat ≤ (s.stackSp - 40).toNat ∧
    t.readU64 ((s.stackSp - 40 - 40) + 32) = s.stackSp - 40 ∧
    (t.readU64 ((s.stackSp - 40) + 0) = f.progId ∧
      t.readU64 ((s.stackSp - 40) + 8) = f.mktArr ∧
      t.readU64 ((s.stackSp - 40) + 16) = f.k ∧
      t.readU64 ((s.stackSp - 40) + 24) = f.afterMkts ∧
      t.readU64 ((s.stackSp - 40) + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) ∧
    (s.stackSp.toNat ≤ f.mktArr.toNat → f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat →
      HandlerAuto.MemBelowBoundOr f.mktArr.toNat s t (fun _ => False)) := by
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have lo := room.1
  have hi := room.2
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have sub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by u64_arith
  have sub80 : (s.stackSp - 40 - 40).toNat = s.stackSp.toNat - 80 := by u64_arith
  have addArgs : ((s.stackSp - 40 - 40) + 32).toNat = s.stackSp.toNat - 80 + 32 := by
    rw [u64_add_toNat_noWrap (by omega), sub80]
    rfl
  have awayCtx (u : SvmState) (offW v a : Ptr) (hw : offW.toNat + 8 ≤ 40)
      (ha : a.toNat + 8 ≤ s.stackSp.toNat) :
      (u.writeU64 (f.ctxBuf + offW) v).readU64 a = u.readU64 a := by
    have hW := u64_add_toNat_noWrap (a := f.ctxBuf) (b := offW) (by omega)
    exact readU64_writeU64_disjoint_span u _ a v (by omega) (by omega) (Or.inr (by omega))
  have away5 (u : SvmState) (a : Ptr) (ha : a.toNat + 8 ≤ s.stackSp.toNat) :
      (((((u.writeU64 (f.ctxBuf + 0) f.ixPtr).writeU64 (f.ctxBuf + 8) f.mktArr).writeU64
        (f.ctxBuf + 16) f.mcData).writeU64 (f.ctxBuf + 24) f.k).writeU64
        (f.ctxBuf + 32) (s.stackSp - 40 - 40)).readU64 a = u.readU64 a := by
    rw [awayCtx _ 32 _ a (by decide) ha, awayCtx _ 24 _ a (by decide) ha,
      awayCtx _ 16 _ a (by decide) ha, awayCtx _ 8 _ a (by decide) ha,
      awayCtx _ 0 _ a (by decide) ha]
  unfold matcherBackSetup at run
  svm_symexec run
  subst_vars
  simp only [writeU64_stackSp, SymExec.withStackSp_stackSp] at hframe halloc_1 ⊢
  refine ⟨by
    change (s.stackSp - 40 - 40).toNat ≤ (s.stackSp - 40).toNat
    omega, ?_, ?_, ?_⟩
  · rw [away5 _ _ (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · have words := matcherFreshStores_words f (SymExec.withStackSp s (s.stackSp - 40)) (s.stackSp - 40) (by omega)
    have eqF (u : SvmState) (off : Ptr) (ho : off.toNat + 8 ≤ 40) :
        (((((((SymExec.withStackSp u (s.stackSp - 40 - 40)).writeU64 ((s.stackSp - 40 - 40) + 32)
          (s.stackSp - 40)).writeU64 (f.ctxBuf + 0) f.ixPtr).writeU64 (f.ctxBuf + 8) f.mktArr).writeU64
          (f.ctxBuf + 16) f.mcData).writeU64 (f.ctxBuf + 24) f.k).writeU64
          (f.ctxBuf + 32) (s.stackSp - 40 - 40)).readU64 ((s.stackSp - 40) + off) =
        u.readU64 ((s.stackSp - 40) + off) := by
      have hR := u64_add_toNat_noWrap (a := s.stackSp - 40) (b := off) (by omega)
      rw [away5 _ _ (by omega),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega))]
      rfl
    exact ⟨(eqF _ 0 (by decide)).trans words.1, (eqF _ 8 (by decide)).trans words.2.1,
      (eqF _ 16 (by decide)).trans words.2.2.1, (eqF _ 24 (by decide)).trans words.2.2.2.1,
      (eqF _ 32 (by decide)).trans words.2.2.2.2⟩
  · intro arrayAbove arrayCtx x hx
    apply hframe.mem x
    intro h
    rcases h with h | h
    · exact hx (Or.inl (Nat.lt_of_lt_of_le h arrayAbove))
    · have hMktLt := f.mktArr.toNat_lt
      rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      all_goals exact hx (Or.inl (wspan_lt_bound (by omega) (by omega) (by decide) h))

/-- Setup writes the freshness pointer into the newly allocated argument buffer. -/
theorem matcherBackSetup_fresh {f : MatcherFront} {s t : SvmState}
    (room : StackRoom s 80) (above : s.stackSp.toNat ≤ f.ctxBuf.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (run : matcherBackSetup f s = .ok () t) :
    t.readU64 ((s.stackSp - 40 - 40) + 32) = s.stackSp - 40 :=
  (matcherBackSetup_exec room above ctxHi run).2.1

/-- The two allocations leave the initialized freshness words above the loop stack. -/
theorem matcherBackSetup_initialized {f : MatcherFront} {s t : SvmState}
    (room : StackRoom s 80) (above : s.stackSp.toNat ≤ f.ctxBuf.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat)
    (arrayCtx : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat)
    (run : matcherBackSetup f s = .ok () t) :
    t.stackSp.toNat ≤ (s.stackSp - 40).toNat ∧
    HandlerAuto.MemBelowBoundOr f.mktArr.toNat s t (fun _ => False) ∧
    (t.readU64 ((s.stackSp - 40) + 0) = f.progId ∧
      t.readU64 ((s.stackSp - 40) + 8) = f.mktArr ∧
      t.readU64 ((s.stackSp - 40) + 16) = f.k ∧
      t.readU64 ((s.stackSp - 40) + 24) = f.afterMkts ∧
      t.readU64 ((s.stackSp - 40) + 32) =
        (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) :=
  let h := matcherBackSetup_exec room above ctxHi run
  ⟨h.1, h.2.2.2 arrayAbove arrayCtx, h.2.2.1⟩

theorem cpiCallMatcher_factor (program context extra lp req : Ptr) (packed : UInt64) :
    cpiCallMatcher program context extra lp req packed = (do
      let wire ← matcherCpiWire program context extra lp req packed
      let rc ← sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0
      SolanaM.require (rc == 0) rc) := by
  simp only [cpiCallMatcher, matcherCpiWire, bind_assoc, TypedLiqPhases.ite_bind_solana, pure_bind]

/-- Source-level factorization retains the actual compiled op 23 entry point. -/
theorem handleTradeWithMatcher_factor (input : Ptr) :
    handleTradeWithMatcher input = (do
      let f ← matcherFront input
      let rc ← sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      SolanaM.require (rc == 0) rc
      validateMatcherHeader f.mcData f.reqSeq
      matcherBackSetup f
      settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0) := by
  simp only [matcherFront, bind_assoc]
  unfold handleTradeWithMatcher
  simp only [cpiCallMatcher_factor, matcherBackSetup, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana]

/-- Read-only offer decoding, before validating the response or writing trade arguments. -/
structure MatcherOffer where
  k : UInt64
  ixPtr : Ptr
  mktArr : Ptr
  mcData : Ptr
  argsBuf : Ptr
  mkt : AccountView
  mode : UInt8
  takerIsLong : UInt8
  maxQty : UInt64
  limitPrice : UInt64

def matcherOfferRead (ctx : Ptr) (i : UInt64) : SolanaM MatcherOffer := do
  let k ← loadU64 ctx 24
  let ixPtr ← loadU64 ctx 0
  let mktArr ← loadU64 ctx 8
  let mcData ← loadU64 ctx 16
  let argsBuf ← loadU64 ctx 32
  let mkt ← loadU64 mktArr (i * 8)
  let ixOff := 2 + i * 18
  let mode ← loadU8 ixPtr ixOff
  let takerIsLong ← loadU8 ixPtr (ixOff + 1)
  let maxQty ← loadU64 ixPtr (ixOff + 2)
  let limitPrice ← loadU64 ixPtr (ixOff + 10)
  pure ⟨k, ixPtr, mktArr, mcData, argsBuf, mkt, mode, takerIsLong, maxQty, limitPrice⟩

def matcherOfferWrite (o : MatcherOffer) (px fq : UInt64) : SolanaM Unit := do
  storeU64 o.argsBuf 0 (AccountView.keyPtr o.mkt)
  storeU64 o.argsBuf 8 o.mode.toUInt64
  storeU8 o.argsBuf 9 (if o.limitPrice != 0 then 1 else 0)
  storeU64 o.argsBuf 16 fq
  storeU64 o.argsBuf 24 px

/-- Argument stores determine the response price and fill and preserve the freshness pointer. -/
theorem matcherOfferWrite_facts {o : MatcherOffer} {px fq : UInt64} {s t : SvmState} {bound : Nat}
    (limit : o.limitPrice = 0) (mode : o.mode = 4)
    (fits : o.argsBuf.toNat + 40 ≤ bound) (hi : bound ≤ STACK_MEM_HI.toNat)
    (run : matcherOfferWrite o px fq s = .ok () t) :
    HandlerAuto.MemBelowBoundOr bound s t (fun _ => False) ∧
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    t.readU64 (o.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr o.mkt ∧
    t.readU8 (o.argsBuf + TradeArgs.allowWideCloseOff) = 0 ∧
    t.readU64 (o.argsBuf + TradeArgs.qtyOff) = fq ∧
    t.readU64 (o.argsBuf + TradeArgs.execPriceOff) = px ∧
    t.readU64 (o.argsBuf + TradeArgs.freshCtxOff) =
      s.readU64 (o.argsBuf + TradeArgs.freshCtxOff) := by
  have nw : o.argsBuf.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans fits hi) (by decide)
  unfold matcherOfferWrite at run
  rw [limit, mode] at run
  simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at run
  svm_symexec run
  subst_vars
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((below_writeU64_at (by decide) fits nw).trans_same
      (below_writeU64_at (by decide) fits nw)).trans_same
      (below_writeU8_at (by decide) fits nw)).trans_same
      (below_writeU64_at (by decide) fits nw)).trans_same
      (below_writeU64_at (by decide) fits nw)
  all_goals
    simp only [TradeArgs.mktKeyOff, TradeArgs.allowWideCloseOff, TradeArgs.qtyOff,
      TradeArgs.execPriceOff, TradeArgs.freshCtxOff]
    svm_raw_read

/-- One mode-4 offer composes the response validator, actual argument stores, and Core. -/
theorem settleMatcherOffersLoop_one {d taker lp ctx : Ptr} {s u v : SvmState} {o : MatcherOffer}
    {px fq : UInt64}
    (read : matcherOfferRead ctx 0 s = .ok o s)
    (count : o.k = 1) (mode : o.mode = 4) (side : o.takerIsLong = 1)
    (leg : validateMatcherLeg (o.mcData + 16) o.maxQty o.limitPrice 1 s = .ok (px, fq) s)
    (write : matcherOfferWrite o px fq s = .ok () u)
    (core : tradeNettedCore d (AccountView.dataPtr o.mkt) taker lp o.argsBuf u = .ok () v)
    (tail : v.readU64 (ctx + 24) = 1) :
    settleMatcherOffersLoop d taker lp ctx 0 s = .ok () v := by
  unfold matcherOfferRead at read
  svm_symexec read
  subst o
  dsimp only at count mode side leg write core
  unfold matcherOfferWrite at write
  have next : settleMatcherOffersLoop d taker lp ctx 1 v = .ok () v := by
    rw [settleMatcherOffersLoop]
    simp only [show (1 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte]
    refine bind_step (show loadU64 ctx 24 v = .ok 1 v from
      congrArg (fun x => SvmStep.ok x v) tail) ?_
    simp only [UInt64.lt_irrefl, ↓reduceIte]
    rfl
  rw [settleMatcherOffersLoop]
  simp only [show (0 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte]
  have positive : (0 : UInt64) < s.readU64 (ctx + 24) := by
    rw [count]
    decide
  refine bind_step rfl ?_
  simp only [positive, ↓reduceIte]
  iterate 9 refine bind_step rfl ?_
  simp only [mode, side]
  refine bind_step (by simpa only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0,
    show ((4 : UInt8) != 1 && (1 : UInt8) != 0 || (4 : UInt8) == 1 && (1 : UInt8) == 0) = true
      from rfl, ↓reduceIte] using leg) ?_
  simpa only [bind_assoc, mode, side, show ((4 : UInt8) == 4) = true from rfl,
    show ((1 : UInt8) != 0) = true from rfl, ↓reduceIte, show (0 : UInt64) + 1 = 1 from rfl] using
    (bind_step (k := fun _ => do
      tradeNettedCore d (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + 0 * 8)))
        taker lp (s.readU64 (ctx + 32))
      settleMatcherOffersLoop d taker lp ctx 1) write (bind_step core next))

/-- The actual syscall's decoded invocation. -/
def matcherInvocation (s : SvmState) (wire : Ptr × Ptr × UInt64) : CpiInvocation :=
  decodeCpiInvocation s.mem wire.1 wire.2.1 wire.2.2 0 0
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens

/-- Agave syscall guards, separated from the compiled matcher computation. -/
structure MatcherCpiReady (s : SvmState) (wire : Ptr × Ptr × UInt64) (proposal : Ptr → UInt8) : Prop where
  ix : wire.1 ≠ 0
  infos : wire.2.2 = 0 ∨ wire.2.1 ≠ 0
  len : wire.2.2 ≤ 255
  privileges : cpiPrivilegesValid s.mem (matcherInvocation s wire) = true
  accounts : cpiAccountInfosValid (matcherInvocation s wire) = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true
  committed : cpiModeOf s (matcherInvocation s wire) = .committed →
    cpiCommittedWritebackOk s.mem proposal (matcherInvocation s wire) = true
  lens : cpiDataLensValid s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos = true
  noWrap : s.txDataAllocated ≤ s.txDataAllocated +
    cpiTotalDataIncrease s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos
  budget : s.txDataAllocated +
    cpiTotalDataIncrease s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos ≤
      MAX_TX_DATA_ALLOC

theorem matcherCpi_exists {s : SvmState} {wire : Ptr × Ptr × UInt64} {proposal : Ptr → UInt8}
    (ready : MatcherCpiReady s wire proposal)
    (call : s.cpiHandler s.mem (matcherInvocation s wire) = (0, proposal)) :
    ∃ t, sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0 s = .ok 0 t := by
  exact ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds _ _ _ _ _ s _ proposal
    ready.ix ready.infos ready.len rfl ready.privileges ready.accounts ready.baseline call
    ready.committed ready.lens ready.noWrap ready.budget⟩

/-- Derive the bridge from the syscall's real writable-window masking. The compiled matcher
writes the context, while portfolio and market bytes outside that footprint stay unchanged. -/
theorem matcherCpi_writeback_agree {s tM sC : SvmState} {wire : Ptr × Ptr × UInt64}
    {ctx pfl m : Ptr}
    (run : sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0 s = .ok 0 sC)
    (call : s.cpiHandler s.mem (matcherInvocation s wire) = (0, tM.mem))
    (frame : MemStackOr s tM (inSpan ctx AmmOff.size))
    (outside : ∀ x, (inSpan pfl PflOff.size x ∨ inSpan m MktOff.size x ∨
        inSpan (AccountView.keyPtr (pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan ctx AmmOff.size x)
    (window : ∀ off : UInt64, off.toNat < 32 →
      cpiAddrWritable s.mem tM.mem (matcherInvocation s wire) (ctx + off)
        (cpiModeOf s (matcherInvocation s wire)) = true) :
    MatcherCoreAgree ctx ctx pfl m tM sC := by
  obtain ⟨_, _, _, proposal, handler, _, _, _, _, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s sC run
  change s.cpiHandler s.mem (matcherInvocation s wire) = (0, proposal) at handler
  have eq := (Prod.mk.inj (handler.symm.trans call)).2
  subst proposal
  have preserved (x : Ptr) (hx : inSpan pfl PflOff.size x ∨ inSpan m MktOff.size x ∨
      inSpan (AccountView.keyPtr (pfl - ABI.accDataOffset)) 32 x) : sC.mem x = tM.mem x := by
    obtain ⟨above, disjoint⟩ := outside x hx
    have before := frame x (not_or.mpr ⟨Nat.not_lt.mpr above, disjoint⟩)
    rw [writeback]
    split
    · rfl
    · exact before.symm
  refine ⟨fun x hx => preserved x (Or.inl hx), fun x hx => preserved x (Or.inr (Or.inl hx)),
    fun x hx => preserved x (Or.inr (Or.inr hx)), ?_⟩
  intro off hoff
  change sC.mem (ctx + off) = tM.mem (ctx + off)
  rw [writeback]
  exact ite_eq_left (window off hoff)

/-- Live Oracle AMM input data for a mode-4 reducing quote. -/
structure ReducingMatcher (s : SvmState) where
  ctx : Ptr
  slotPtr : Ptr
  pfl : Ptr
  feed : AccountView
  reqSeq : UInt64
  mid : UInt64
  maxQty : UInt64
  mark : UInt64
  imBps : UInt64
  mmBps : UInt64
  mSlot : UInt64
  nAllowed : UInt64
  takerIsLong : UInt8
  ramping : UInt8
  st : SvmState
  legSlot : UInt64
  feedP : UInt64
  feedC : UInt64
  imMm : mmBps ≤ imBps
  slip : coreMaxSlipNat mark.toNat imBps.toNat mmBps.toNat < mark.toNat
  hyps : QuoteHyps ctx slotPtr pfl feed reqSeq mid maxQty mark (imBps - mmBps) mSlot nAllowed
    4 takerIsLong ramping s st legSlot feedP feedC

def ReducingMatcher.quote {s : SvmState} (q : ReducingMatcher s) : SolanaM Unit :=
  oracleAmmQuoteBody q.ctx q.slotPtr q.pfl q.feed q.reqSeq q.mid q.maxQty q.mark
    (q.imBps - q.mmBps) q.mSlot q.nAllowed 4 q.takerIsLong q.ramping

/-- Execute compiled matcher code as the CPI callback, retaining its exact memory proposal. -/
def oracleQuoteResult (quote : SolanaM Unit) (s : SvmState) : UInt64 × (Ptr → UInt8) :=
  match quote s with
  | .ok () t => (0, t.mem)
  | .err e _ => (e, s.mem)

/-- CPI callback evaluating compiled Oracle AMM code on the supplied caller memory. -/
def oracleMatcherCpiHandler (quote : SolanaM Unit) (seed : SvmState)
    (mem : Ptr → UInt8) (_inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  oracleQuoteResult quote { seed with mem := mem }

/-- The range established by the compiled quote, used only to state pre-CPI capacity. -/
def MatcherQuoteRange (M : Market) (maxQty qty px : UInt64) : Prop :=
  0 < qty.toNat ∧ qty.toNat ≤ maxQty.toNat ∧ 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧
    absDiffNat px.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat

/-- Core data checked before CPI. Financial capacity covers every positive fill up to the request.
The response price, fill, argument reads, and clamp are established by execution. -/
structure MatcherPreCoreHyps (d m pL pS mktKey freshCtx ctx : Ptr)
    (maxQty : UInt64) (f : MatcherFront) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  leL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → qty ≤ LL.rawBasis
  leS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  sprBound : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  multiGateL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    let Hpost := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧
        t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
        t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    let Hpost := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧
        t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
        t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t
  arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat
  arraySetupAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat
  arrayHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat
  freshNz : freshCtx ≠ 0
  disjoint : ∀ x, QuadWall d m pL pS x → ¬ inSpan ctx AmmOff.size x
  keyDisjoint : ∀ x, inSpan mktKey 32 x → ¬ inSpan ctx AmmOff.size x

/-- A key outside the response and stack survives CPI and the caller's stack stores. -/
theorem matcher_key_preserved {s t : SvmState} {key ctx : Ptr}
    (valid : SpanValid key 32) (mem : MemStackOr s t (inSpan ctx AmmOff.size))
    (outside : ∀ x, inSpan key 32 x → ¬ inSpan ctx AmmOff.size x) :
    readPubkey t key = readPubkey s key := by
  have eq := mem.readPubkey_outside valid (off := 0) (by decide)
    (fun x hx => outside x (by simpa only [u64_add_0] using hx))
  simpa only [u64_add_0] using eq

/-- Certificates for the caller's stack setup, offer decoding, and actual argument stores.
These contain no portfolio, price-clamp, or post-CPI Core hypotheses.
The last field frames the loop count across a successful Core invocation. -/
structure MatcherTailReady (f : MatcherFront) (sC : SvmState) (px fq : UInt64) where
  sLoop : SvmState
  sCore : SvmState
  offer : MatcherOffer
  setup : matcherBackSetup f sC = .ok () sLoop
  frame : MemStackOr sC sLoop (fun _ => False)
  read : matcherOfferRead f.ctxBuf 0 sLoop = .ok offer sLoop
  count : offer.k = 1
  mode : offer.mode = 4
  side : offer.takerIsLong = 1
  context : offer.mcData = f.mcData
  limit : offer.limitPrice = 0
  write : matcherOfferWrite offer px fq sLoop = .ok () sCore
  quad : QuadFrame f.dData (AccountView.dataPtr offer.mkt) f.lpData f.takerData
  stackLe : sLoop.stackSp.toNat ≤ sC.stackSp.toNat
  room : StackRoom sLoop 616
  align : sLoop.stackSp.toNat % 8 = 0
  slot : sLoop.slot = sC.slot
  argsBound : offer.argsBuf.toNat + 40 ≤ sC.stackSp.toNat
  argsBase : offer.argsBuf = sC.stackSp - 40 - 40
  ctxAbove : sC.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64
  loopFrame : ∀ t, tradeNettedCore f.dData (AccountView.dataPtr offer.mkt)
    f.takerData f.lpData offer.argsBuf sCore = .ok () t → t.readU64 (f.ctxBuf + 24) = 1

private theorem matcher_pf_preserve {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {slot : UInt64}
    (memD : ∀ x, inSpan d Dex.size x → t.mem x = s.mem x)
    (memM : ∀ x, inSpan m MktOff.size x → t.mem x = s.mem x)
    (memP : ∀ x, inSpan p PflOff.size x → t.mem x = s.mem x)
    (hi : slot.toNat < 8) (c : Ctx s s d m p (legPtrAt p slot) D M H L)
    (find : findLegLoop p M.marketId 0 s = .ok slot s) :
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    Ctx t t d m p (legPtrAt p slot) D M H L ∧
    findLegLoop p M.marketId 0 t = .ok slot t := by
  have legEq (j : UInt64) (hj : j.toNat < 8) :
      Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    Leg.read_eq_of_mem_agree (pf.leg hj).vl (fun x hx => (memP x (legPtrAt_inSpan_pfl pf hj hx)).symm)
  have rdD := Dex.read_eq_of_mem_agree pf.vd (fun x hx => (memD x hx).symm)
  have rdM := Market.read_eq_of_mem_agree pf.vm (fun x hx => (memM x hx).symm)
  have rdH := PortfolioHeader.read_eq_of_mem_agree
    (SpanValid.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat from by decide) pf.vp)
    (fun x hx => (memP x (hdr_pfl hx)).symm)
  exact ⟨legEq, ⟨rdD.trans c.rd, rdM.trans c.rm, rdH.trans c.rh, (legEq _ hi).trans c.rl,
    MemStackOr.refl _ _⟩, findLegLoop_of_mem_agree pf M.marketId 0 memP find⟩

private theorem matcher_fresh_and_array_words {mCore freshCtx px fq : Ptr} {sM sC : SvmState}
    {f : MatcherFront} (pf : QuadFrame f.dData mCore f.lpData f.takerData)
    (cRoom : StackRoom sC 80) (spC : sC.stackSp = sM.stackSp) (freshPtr : freshCtx = sM.stackSp - 40)
    (arrayAbove : sM.stackSp.toNat ≤ f.mktArr.toNat) (arraySetupAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat)
    (arrayHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat)
    (tail : MatcherTailReady f sC px fq)
    (spWrite : tail.sCore.stackSp = tail.sLoop.stackSp)
    (writeBelow : HandlerAuto.MemBelowBoundOr sC.stackSp.toNat tail.sLoop tail.sCore (fun _ => False))
    (cpiArray : ∀ x : Ptr, f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      sC.mem x = sM.mem x) :
    (∀ t, Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData) →
      t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
      t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
      t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) ∧
    (∀ t, Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData) →
      ∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) = sM.readU64 (f.mktArr + UInt64.ofNat (i * 8))) := by
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have r1 := cRoom.1
  have r2 := cRoom.2
  have spCNat : sC.stackSp.toNat = sM.stackSp.toNat := congrArg UInt64.toNat spC
  have sub40 : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) r1)
  have freshNat : freshCtx.toNat = sC.stackSp.toNat - 40 := freshPtr ▸ spC ▸ sub40
  have leN : (40 : UInt64) ≤ sC.stackSp - 40 := UInt64.le_iff_toNat_le.mpr (by
    change 40 ≤ (sC.stackSp - 40).toNat
    rw [sub40]
    omega)
  have argsNat : tail.offer.argsBuf.toNat = sC.stackSp.toNat - 80 := by
    rw [tail.argsBase, UInt64.toNat_sub_of_le _ _ leN, sub40]
    change sC.stackSp.toNat - 40 - 40 = sC.stackSp.toNat - 80
    omega
  obtain ⟨loopFresh, arraySetup, initialized⟩ := matcherBackSetup_initialized cRoom
    tail.ctxAbove tail.ctxHi (spC ▸ arrayAbove) arraySetupAbove tail.setup
  have freshLe : tail.sCore.stackSp.toNat ≤ freshCtx.toNat := spWrite ▸ freshPtr ▸ spC ▸ loopFresh
  have tightWrite := (matcherOfferWrite_facts tail.limit tail.mode (bound := freshCtx.toNat)
    (by omega) (by omega) tail.write).1
  have cellEq (a : Ptr) (h1 : tail.sCore.stackSp.toNat ≤ a.toNat)
      (h2 : a.toNat + 8 ≤ STACK_MEM_HI.toNat) (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData)) :
      t.readU64 a = tail.sCore.readU64 a :=
    AbstractLiqMode1ExistsB.cell_eq ht h1 h2 fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx
  refine ⟨fun t ht => ?_, fun t ht i hi => ?_⟩
  · have eq (off : UInt64) (h : off.toNat + 8 ≤ 40) :
        t.readU64 (freshCtx + off) = tail.sLoop.readU64 (freshCtx + off) := by
      have addr : (freshCtx + off).toNat = freshCtx.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact (cellEq _ (by omega) (by omega) t ht).trans
        (tightWrite.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim)
    rw [eq 0 (by decide), eq 8 (by decide), eq 16 (by decide), eq 24 (by decide), eq 32 (by decide)]
    simpa only [freshPtr, ← spC] using initialized
  · have offNat : (UInt64.ofNat (i * 8)).toNat = i * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have addr : (f.mktArr + UInt64.ofNat (i * 8)).toNat = f.mktArr.toNat + i * 8 := by
      rw [u64_add_toNat_noWrap (by omega), offNat]
    have spCoreLe : tail.sCore.stackSp.toNat ≤ sC.stackSp.toNat := spWrite ▸ tail.stackLe
    refine (cellEq _ (by omega) (by omega) t ht).trans
      ((writeBelow.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim).trans
      ((arraySetup.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim).trans
      (readU64_eq_of_memEqRange (by omega) fun x hx => ?_)))
    simp only [inSpan, UInt64.reduceToNat, addr] at hx
    exact cpiArray x (by omega) (by omega)

/-- Compiled Oracle AMM quote, actual CPI writeback, multi-leg reducing Core, op 23, and dispatch.
The wire/setup certificates describe the surrounding ABI operations. No matcher/Core agreement,
IM execution, core execution, handler execution, or dispatch execution is assumed. -/
theorem dispatch_matcher_reducing_multi_exists {input : Ptr} {s sM sQuote : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM) (q : ReducingMatcher sQuote)
    (entryMem : sQuote.mem = sM.mem)
    (context : f.mcData = q.ctx) (sequence : f.reqSeq = q.reqSeq)
    (ctxSpan : SpanValid q.ctx AmmOff.size)
    (handler : sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote)
    (ready : ∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem)
    (mCore : Ptr)
    (outside : ∀ x, (inSpan q.pfl PflOff.size x ∨ inSpan mCore MktOff.size x ∨
        inSpan (AccountView.keyPtr (q.pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q.ctx AmmOff.size x)
    (window : ∀ tM, q.quote sQuote = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) (q.ctx + off)
        (cpiModeOf sM (matcherInvocation sM f.wire)) = true)
    (arrayWindow : ∀ tM, q.quote sQuote = .ok () tM → ∀ x : Ptr,
      f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
        (cpiModeOf sM (matcherInvocation sM f.wire)) = false)
    (market : AccountView) (freshCtx : Ptr)
    (pre : MatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧ q.takerIsLong = 1)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : MatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))), tail.offer.maxQty = q.maxQty ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore )
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx q.pfl mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧
      ∃ tail : MatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tradeNettedCore f.dData (AccountView.dataPtr tail.offer.mkt)
          f.takerData f.lpData tail.offer.argsBuf tail.sCore = .ok () t ∧
        Market.read t (AccountView.dataPtr tail.offer.mkt) =
          reducedMkt pre.M pre.LL pre.LS (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))) := by
  obtain ⟨tM, quote, quoteFrame, fill, pos, maxP, divergence, magic, status, seq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard q.imMm q.hyps q.slip
      (fun h => absurd h (by decide))
  change q.quote sQuote = .ok () tM at quote
  have call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem) := by
    simp only [handler, oracleMatcherCpiHandler, oracleQuoteResult, ← entryMem, quote]
  obtain ⟨sC, syscall⟩ := matcherCpi_exists (ready tM quote) call
  have callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size) :=
    fun x hx => (quoteFrame x hx).trans (congrFun entryMem x)
  have agree := matcherCpi_writeback_agree syscall call callbackFrame outside (window tM quote)
  have hdr := validateMatcherHeader_of_oracleAmm
    ((agree.response_readU32 AmmOff.magic (by decide)).trans magic)
    ((agree.response_readU32 AmmOff.status (by decide)).trans status)
    ((agree.response_readU64 AmmOff.seq (by decide)).trans seq)
  obtain ⟨tail, maxQty, offerMarket, dataMarket⟩ := prepare tM sC quote syscall
  have facts := amm_reducing_facts sQuote q.pfl q.legSlot 4 q.takerIsLong q.hyps.hk q.hyps.hRed
  have fillPos : 0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat := by
    rw [fill]
    simp only [execQty, ammInvOf, q.hyps.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨q.hyps.hq, q.hyps.hmf⟩, facts.2⟩
  have fillMax : (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat := by
    rw [fill]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have pxRead := rd64 tail.frame ctxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)
  have fqRead := rd64 tail.frame ctxSpan
    (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)
  have leg := validateMatcherLeg_of_oracleAmm (d := q.ctx) (t := tail.sLoop) (maxQty := q.maxQty)
    (limitPrice := 0) (takerIsBuying := 1)
  rw [pxRead, fqRead, agree.response_readU64 AmmOff.quotesBase (by decide),
    agree.response_readU64 (AmmOff.quotesBase + 8) (by decide)] at leg
  have leg := leg ⟨pos, maxP⟩ ⟨fillPos, fillMax⟩ (fun h => absurd rfl h)
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  have range : MatcherQuoteRange pre.M q.maxQty fq px := by
    rw [MatcherQuoteRange, mark, im, mm]
    exact ⟨fillPos, fillMax, pos, maxP, divergence⟩
  obtain ⟨_, _, _, proposal, callback, spC, _, _, slotC, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  change sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, proposal) at callback
  have proposalEq := (Prod.mk.inj (callback.symm.trans call)).2
  subst proposal
  have cpiFrame : MemStackOr sM sC (inSpan q.ctx AmmOff.size) := by
    intro x hx
    rw [writeback]
    split
    · exact callbackFrame x hx
    · rfl
  obtain ⟨writeBelow, spWrite, slotWrite, rdMk, rdAw, rdQty, rdPx, rdFresh⟩ :=
    matcherOfferWrite_facts tail.limit tail.mode tail.argsBound (spC ▸ stackRoom.2) tail.write
  have cRoom : StackRoom sC 80 := ⟨spC ▸ stackRoom.1, spC ▸ stackRoom.2⟩
  have freshRead : tail.sLoop.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = freshCtx := by
    rw [tail.argsBase, TradeArgs.freshCtxOff, freshPtr, ← spC]
    exact matcherBackSetup_fresh cRoom tail.ctxAbove tail.ctxHi tail.setup
  have writeFrame : MemStackOr tail.sLoop tail.sCore (fun _ => False) :=
    writeBelow.mono_bound (spC ▸ stackRoom.2)
  have mem : MemStackOr sM tail.sCore (inSpan q.ctx AmmOff.size) :=
    cpiFrame.trans_same ((tail.frame.trans_same writeFrame).weaken (fun _ h => h.elim))
  have spLe : tail.sCore.stackSp.toNat ≤ sM.stackSp.toNat :=
    Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat spWrite)) (spC ▸ tail.stackLe)
  have slotEq : tail.sCore.slot = sM.slot := slotWrite.trans (tail.slot.trans slotC)
  have pf := tail.quad
  rw [dataMarket] at pf
  obtain ⟨freshWords, arrayWords⟩ := matcher_fresh_and_array_words pf cRoom spC freshPtr
    pre.arrayAbove pre.arraySetupAbove pre.arrayHi tail spWrite writeBelow (fun x hx1 hx2 => by
      have hw := arrayWindow tM quote x hx1 hx2
      dsimp only [matcherInvocation] at hw
      rw [writeback, hw]
      simp only [Bool.false_eq_true, ↓reduceIte])
  have memP (x) (hx : QuadWall f.dData mCore f.lpData f.takerData x) :
      tail.sCore.mem x = sM.mem x :=
    mem x (not_or.mpr ⟨fun h => (AbstractLiqMode1ExistsB.stack_not_wall pf h) hx, pre.disjoint x hx⟩)
  obtain ⟨legL, cL', findL'⟩ := matcher_pf_preserve pf.pfL
    (fun x hx => memP x (Or.inl hx)) (fun x hx => memP x (Or.inr (Or.inl hx)))
    (fun x hx => memP x (Or.inr (Or.inr (Or.inl hx)))) pre.hiL pre.cL pre.findL
  obtain ⟨legS, cS', findS'⟩ := matcher_pf_preserve pf.pfS
    (fun x hx => memP x (Or.inl hx)) (fun x hx => memP x (Or.inr (Or.inl hx)))
    (fun x hx => memP x (Or.inr (Or.inr (Or.inr hx)))) pre.hiS pre.cS pre.findS
  have keyEq := matcher_key_preserved pre.mktKeyValid mem pre.keyDisjoint
  have mkSub (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData)) :
      MemStackOr sM t (fun x => QuadWall f.dData mCore f.lpData f.takerData x ∨ inSpan q.ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ sM.stackSp.toNat :=
    ⟨mem.weaken (fun _ h => Or.inr h) |>.trans_same
      ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
      Nat.le_trans ht.2 spLe⟩
  let coreHyps : MultiNettedHyps f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore := by
    refine
      { D := pre.D, M := pre.M, HL := pre.HL, HS := pre.HS, LL := pre.LL, LS := pre.LS
        slotL := pre.slotL, slotS := pre.slotS, mktKey := AccountView.keyPtr market
        qty := fq, execPrice := px, freshCtx := freshCtx, allowWide := 0
        hiL := pre.hiL, hiS := pre.hiS
        room := ⟨spWrite ▸ tail.room.1, spWrite ▸ tail.room.2⟩
        align := spWrite ▸ tail.align
        modeRead := fun h => by cases h
        argsRead := ⟨by simpa only [offerMarket] using rdMk, rdAw, rdQty, rdPx, rdFresh.trans freshRead⟩
        cL := dataMarket ▸ cL', cS := dataMarket ▸ cS'
        findL := findL', findS := findS'
        mktKeyL := pre.mktKeyL.trans keyEq.symm, mktKeyS := pre.mktKeyS.trans keyEq.symm
        qtyPos := fillPos
        clampOk := fun _ _ _ => by
          rw [mark, im, mm]
          refine ⟨q.imMm, ?_, divergence⟩
          rw [UInt64.toNat_sub_of_le _ _ q.imMm]
          exact Nat.lt_trans q.slip q.mark.toNat_lt
        freshNz := fun _ _ => pre.freshNz, statusOk := pre.statusOk
        mktKeyValid := pre.mktKeyValid, mktKeyNotStack := pre.mktKeyNotStack
        actL := pre.actL, actS := pre.actS, sideL := pre.sideL, sideS := pre.sideS
        entryL := pre.entryL, entryS := pre.entryS, pnlL := pre.pnlL, pnlS := pre.pnlS
        noAdlL := pre.noAdlL, noAdlS := pre.noAdlS
        leL := pre.leL fq px range, leS := pre.leS fq px range
        mktL := pre.mktL, mktS := pre.mktS
        cntL := pre.cntL fq px range, cntS := pre.cntS fq px range
        fitsSettleL := pre.fitsSettleL, fitsSettleS := pre.fitsSettleS
        fullMmL := slotEq ▸ pre.fullMmL fq px range, fullImL := slotEq ▸ pre.fullImL fq px range
        fullMmS := slotEq ▸ pre.fullMmS fq px range, fullImS := slotEq ▸ pre.fullImS fq px range
        fitsRedL := slotEq ▸ pre.fitsRedL fq px range, fitsRedS := slotEq ▸ pre.fitsRedS fq px range
        sprBound := pre.sprBound fq px range
        payS := slotEq ▸ pre.payS fq px range, recvL := slotEq ▸ pre.recvL fq px range
        payL := slotEq ▸ pre.payL fq px range, recvS := slotEq ▸ pre.recvS fq px range
        multiGateL := fun h0 hCmp t ht hp hl hm hs => by
          rw [dataMarket] at ht hm
          rw [slotEq] at hp hl ⊢
          exact pre.multiGateL fq px range h0 hCmp t (mkSub t ht) (freshWords t ht) (arrayWords t ht)
            hp hl hm (fun j hj hn => (hs j hj hn).trans (legL j hj))
        multiGateS := fun h0 hCmp t ht hp hl hm hs => by
          rw [dataMarket] at ht hm
          rw [slotEq] at hp hl ⊢
          exact pre.multiGateS fq px range h0 hCmp t (mkSub t ht) (freshWords t ht) (arrayWords t ht)
            hp hl hm (fun j hj hn => (hs j hj hn).trans (legS j hj)) }
  obtain ⟨t, core, _, postM, _, _, _, _⟩ := tradeNettedCore_reducing_multi_exists tail.quad coreHyps
  have loop := settleMatcherOffersLoop_one tail.read tail.count tail.mode tail.side
    (by simpa only [tail.context, context, maxQty, tail.limit, AmmOff.quotesBase] using leg)
    tail.write core (tail.loopFrame t core)
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step front (bind_step syscall (bind_step (guard (by decide)) ?_))
    refine bind_step (by simpa only [context, sequence] using hdr) (bind_step tail.setup loop)
  have dispatch : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  exact ⟨tM, sC, t, quote, syscall, agree, hHandler, dispatch, tail, core, postM⟩

#print axioms requirePortfolioIm_multi_exists
#print axioms tradeNettedCore_reducing_multi_exists
#print axioms dispatch_matcher_reducing_multi_exists

end Percolator.Verify.TypedReduceOnlyMultiLegDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyMultiLegDispatch."
