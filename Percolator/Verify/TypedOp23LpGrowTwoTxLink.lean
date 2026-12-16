import Percolator.Verify.TypedOp23LpGrowDispatch
import Percolator.Verify.TypedOp23SettledOracleAmmDispatch

/-!
Two-transaction compiled LP-flip building blocks (Issue #157):
1. `SameAccounts` & `MatcherCpiInputMarshaled`: byte-level inter-tx & CPI input-marshalling links.
2. `dispatch_oracleAmm_reducing_mode1_entry_exists`: Tx 1 (`mode = 1`) through full compiled
   `OracleAmmMatcher.entrypoint` & `Core.entrypoint`, preserving sibling legs and `mcData`.
3. `sysInvoke_mcOnly_frame`: Agave write-window frame for 3-account matcher CPIs.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowTwoTxLink

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedOp23BatchDispatch Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedOp23OracleAmmDispatch Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledOracleAmmHyps Percolator.Verify.TypedOp23SettledOracleAmmDispatch

/-- Account-state link between Tx 1's post-state `sMid` and Tx 2's pre-state `s2Pre`:
    every Core account (Dex, Market, Taker Portfolio, LP Portfolio, all 8 leg slots of both
    portfolios) AND all `AmmOff.size` bytes of the live matcher context account (`mcData`)
    carry over verbatim from `sMid` to `s2Pre`. -/
def SameAccounts (sMid s2Pre : SvmState) (dData mCore takerData lpData mcData : Ptr) : Prop :=
  Dex.read s2Pre dData = Dex.read sMid dData ∧
  Market.read s2Pre mCore = Market.read sMid mCore ∧
  PortfolioHeader.read s2Pre takerData = PortfolioHeader.read sMid takerData ∧
  PortfolioHeader.read s2Pre lpData = PortfolioHeader.read sMid lpData ∧
  (∀ j : UInt64, j.toNat < 8 →
    Leg.read s2Pre (legPtrAt takerData j) = Leg.read sMid (legPtrAt takerData j) ∧
    Leg.read s2Pre (legPtrAt lpData j) = Leg.read sMid (legPtrAt lpData j)) ∧
  (∀ o : Nat, o < AmmOff.size.toNat →
    s2Pre.mem (mcData + UInt64.ofNat o) = sMid.mem (mcData + UInt64.ofNat o))

/-- Explicit CPI input-marshalling linkage from Core Op 23's pre-CPI state `sM` (via `f.wire`)
    to `OracleAmmMatcher.entrypoint`'s input state `sAmm`: decoded CPI accounts match `f.mcData`
    and `f.lpData`, and matcher context (`AmmOff.size` bytes), LP portfolio (`PflOff.size` bytes),
    request payload (`inv.dataLen` bytes), and `slot` match byte-for-byte. -/
def MatcherCpiInputMarshaled (sM sAmm : SvmState) (f : MatcherFront)
    (ammCtx ammLp ammReq : Ptr) : Prop :=
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  (∃ ctxInfo feedInfo lpInfo rest,
    inv.infos = ctxInfo :: feedInfo :: lpInfo :: rest ∧
    ctxInfo.dataPtr = f.mcData ∧ lpInfo.dataPtr = f.lpData) ∧
  sAmm.slot = sM.slot ∧
  (∀ o : Nat, o < AmmOff.size.toNat →
    sAmm.mem (ammCtx + UInt64.ofNat o) = sM.mem (f.mcData + UInt64.ofNat o)) ∧
  (∀ o : Nat, o < PflOff.size.toNat →
    sAmm.mem (ammLp + UInt64.ofNat o) = sM.mem (f.lpData + UInt64.ofNat o)) ∧
  (∀ o : Nat, o < inv.dataLen.toNat →
    sAmm.mem (ammReq + UInt64.ofNat o) = sM.mem (inv.dataPtr + UInt64.ofNat o))

/-- Full compiled `OracleAmmMatcher.entrypoint` + `Core.dispatch` / `Core.entrypoint` for Tx 1
    (`mode = 1` inventory-reducing close, returning exact `SettledTradeOutcome`, sibling-leg
    preservation, and full `AmmOff.size`-byte matcher context preservation on `sMid`). -/
theorem dispatch_oracleAmm_reducing_mode1_entry_exists
    {input ammInput ammCtx : Ptr} {s sM sC sAmm0 tAmm : SvmState} {f : MatcherFront}
    {mCore : Ptr} {px fq : UInt64} {side : UInt8}
    (front : matcherFront input s = .ok f sM)
    (ammEntry : OracleAmmMatcher.entrypoint ammInput sAmm0 = (0, tAmm))
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (retAgree : sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (ammCtx + AmmOff.magic) ∧
      sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (ammCtx + AmmOff.status) ∧
      sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (ammCtx + AmmOff.seq) ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (ammHdr : tAmm.readU32 (ammCtx + AmmOff.magic) = MAGIC_MRET ∧
      tAmm.readU32 (ammCtx + AmmOff.status) = 0 ∧
      tAmm.readU64 (ammCtx + AmmOff.seq) = f.reqSeq ∧
      tAmm.readU64 (ammCtx + AmmOff.quotesBase) = px ∧
      tAmm.readU64 (ammCtx + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hCtxSpan : SpanValid f.mcData AmmOff.size)
    (hMcDisj : ∀ x, inSpan f.mcData AmmOff.size x →
      ¬ QuadWall f.dData mCore
        (offerLongPfl f.takerData f.lpData 1 side) (offerShortPfl f.takerData f.lpData 1 side) x)
    (hMode : tail.offer.mode = 1) (hSide : tail.offer.takerIsLong = side)
    (hMkt : AccountView.dataPtr tail.offer.mkt = mCore)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 side)
    (H : SettledMultiHyps 752 1 f.dData mCore
      (offerLongPfl f.takerData f.lpData 1 side) (offerShortPfl f.takerData f.lpData 1 side)
      tail.offer.argsBuf tail.sCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let pL := offerLongPfl f.takerData f.lpData 1 side
    let pS := offerShortPfl f.takerData f.lpData 1 side
    ∃ sMid : SvmState,
      OracleAmmMatcher.entrypoint ammInput sAmm0 = (0, tAmm) ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      handleTradeWithMatcher input s = .ok () sMid ∧
      Core.dispatch input s = .ok () sMid ∧
      Core.entrypoint input s = (0, sMid) ∧
      dispatchOfferCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf 1 side tail.sCore = .ok () sMid ∧
      SettledTradeOutcome f.dData mCore pL pS H.qty H.execPrice tail.sCore.slot
        H.D H.M H.HL H.HS H.LL H.LS H.slotL H.slotS sMid ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read sMid (legPtrAt pL j) = Leg.read tail.sCore (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
        Leg.read sMid (legPtrAt pS j) = Leg.read tail.sCore (legPtrAt pS j)) ∧
      (∀ o : Nat, o < AmmOff.size.toNat →
        sMid.mem (f.mcData + UInt64.ofNat o) = sC.mem (f.mcData + UInt64.ofNat o)) := by
  have hdr := validateMatcherHeader_of_oracleAmm (retAgree.1.trans ammHdr.1)
    (retAgree.2.1.trans ammHdr.2.1) (retAgree.2.2.1.trans ammHdr.2.2.1)
  have pxLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16) = px := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 = f.mcData + AmmOff.quotesBase := by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 = f.mcData + 16
      simp
    rw [h0, rd64 tail.frame hCtxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact retAgree.2.2.2.1
  have fqLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16 + 8) = fq := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 + 8 = f.mcData + (AmmOff.quotesBase + 8) := by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 + 8 = f.mcData + (16 + 8)
      rw [UInt64.zero_mul, u64_add_0, UInt64.add_assoc]
    rw [h0, rd64 tail.frame hCtxSpan (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact retAgree.2.2.2.2
  have hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop := by
    have hG := validateMatcherLeg_general (mcData := tail.offer.mcData) (i := 0)
      (maxQty := tail.offer.maxQty) (limitPrice := tail.offer.limitPrice)
      (mode := tail.offer.mode) (takerIsLong := tail.offer.takerIsLong) (s := tail.sLoop)
      (pxLoop.symm ▸ ⟨hQuoteOk.1, hQuoteOk.2.1⟩) (fqLoop.symm ▸ ⟨hQuoteOk.2.2.1, hQuoteOk.2.2.2.1⟩)
      (pxLoop.symm ▸ hMode.symm ▸ hSide.symm ▸ hQuoteOk.2.2.2.2)
    simpa only [pxLoop, fqLoop] using hG
  have qfM : QuadFrame f.dData mCore (offerLongPfl f.takerData f.lpData 1 side)
      (offerShortPfl f.takerData f.lpData 1 side) := by
    rw [← hMkt, ← hMode, ← hSide]
    exact tail.quad
  obtain ⟨sMid, hCore, _, hBel, _, _, hOut, hSibL, hSibS⟩ :=
    dispatchOfferCore_settled_exists (Or.inl rfl) qfM H
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hBelOffer : Below tail.sCore sMid
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt)
        (offerLongPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)
        (offerShortPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)) := by
    rw [hMkt, hMode, hSide]
    exact hBel
  have hKDone : sMid.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBelOffer).trans hKLoop
  have hDone : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 1 sMid = .ok () sMid :=
    settleMatcherOffersLoop_done (k := 1) hKDone
  have hCoreOffer : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong
      tail.sCore = .ok () sMid := by
    rw [hMkt, hMode, hSide]
    exact hCore
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop = .ok () sMid :=
    settleMatcherOffersLoop_step (i := 0) (tail.count.symm ▸ by decide) (tail.count.symm ▸ by decide)
      tail.read (Or.inl hMode) hLeg tail.write hCoreOffer hDone
  have hHandler : handleTradeWithMatcher input s = .ok () sMid := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step syscall (bind_step (guard (by decide))
      (bind_step hdr (bind_step tail.setup hLoop))))
  have hDisp : Core.dispatch input s = .ok () sMid := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hWrFacts := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans tail.argsBound (Nat.le_trans tail.ctxAbove (by
      have := tail.ctxHi
      omega))) (Nat.le_refl _) tail.write
  have hMcPres : ∀ o : Nat, o < AmmOff.size.toNat →
      sMid.mem (f.mcData + UInt64.ofNat o) = sC.mem (f.mcData + UInt64.ofNat o) := by
    intro o ho
    have hO : (UInt64.ofNat o).toNat = o :=
      UInt64.toNat_ofNat_of_lt (Nat.lt_trans ho (by decide))
    have hAdd : (f.mcData + UInt64.ofNat o).toNat = f.mcData.toNat + o := by
      have := hCtxSpan.2
      rw [u64_add_toNat_noWrap (by omega), hO]
    have hGe : STACK_MEM_HI.toNat ≤ (f.mcData + UInt64.ofNat o).toNat := by
      have := hCtxSpan.1
      omega
    have hSpCore : tail.sCore.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hWrFacts.2.1]
      have := tail.stackLe
      have := tail.ctxAbove
      have := tail.ctxHi
      omega
    exact (hBel.1 _ fun h => h.elim (fun hlt => by omega) (hMcDisj _ ⟨by omega, by omega⟩)).trans
      ((hWrFacts.1 _ fun h => h.elim (fun hlt => by omega) False.elim).trans
        (tail.frame _ fun h => h.elim (fun hlt => by omega) False.elim))
  exact ⟨sMid, ammEntry, syscall, hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp,
    hCore, hOut, hSibL, hSibS, hMcPres⟩

/-- `sysInvokeSignedC` with 3 accounts where only `ctxInfo` is writable preserves `stackSp`,
    `slot`, and every byte at `a ≥ lo` outside `[ctxInfo.ownerPtr, ctxInfo.dataPtr + 12096)`. -/
theorem sysInvoke_mcOnly_frame {ixPtr infosPtr infosLen lo : UInt64} {sM sC : SvmState}
    {ctxInfo feedInfo lpInfo : CpiAccountInfo}
    (hInv : (decodeCpiInvocation sM.mem ixPtr infosPtr infosLen 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
      sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens).infos = [ctxInfo, feedInfo, lpInfo])
    (hRO1 : cpiMetaAllowsWrite sM.mem (decodeCpiInvocation sM.mem ixPtr infosPtr infosLen 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
      sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens) feedInfo = false)
    (hRO2 : cpiMetaAllowsWrite sM.mem (decodeCpiInvocation sM.mem ixPtr infosPtr infosLen 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
      sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens) lpInfo = false)
    (hGeo : ctxInfo.ownerPtr.toNat + 32 ≤ ctxInfo.lamportsPtr.toNat ∧
      ctxInfo.lamportsPtr.toNat + 16 ≤ ctxInfo.dataPtr.toNat ∧ ctxInfo.dataLen = AmmOff.size ∧
      ctxInfo.infoPtr.toNat + 24 ≤ lo.toNat ∧ ctxInfo.dataPtr.toNat + 12096 < 2 ^ 64)
    (hCpi : sysInvokeSignedC ixPtr infosPtr infosLen 0 0 sM = .ok 0 sC) :
    sC.stackSp = sM.stackSp ∧ sC.slot = sM.slot ∧
    (∀ a : Ptr, lo.toNat ≤ a.toNat →
      ¬ (ctxInfo.ownerPtr.toNat ≤ a.toNat ∧ a.toNat < ctxInfo.dataPtr.toNat + 12096) →
      sC.mem a = sM.mem a) := by
  unfold sysInvokeSignedC at hCpi
  dsimp only at hCpi
  split at hCpi
  · cases hCpi
  · split at hCpi
    · cases hCpi
    · split at hCpi
      · cases hCpi
      · split at hCpi
        · cases hCpi
        · split at hCpi
          · cases hCpi
          · split at hCpi
            · cases hCpi
            · split at hCpi
              · cases hCpi
              · injection hCpi with _ hEq
                subst hEq
                refine ⟨rfl, rfl, fun a hGe hOut => ?_⟩
                dsimp only
                rw [hInv]
                simp only [List.filterMap_cons, List.filterMap_nil, cpiWriteWindowOf,
                  hRO1, hRO2, Bool.not_false, ite_true]
                let inv := decodeCpiInvocation sM.mem ixPtr infosPtr infosLen 0 0
                  sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
                  sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
                  sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
                by_cases hWr : cpiMetaAllowsWrite sM.mem inv ctxInfo = true
                · simp only [inv, hWr, Bool.not_true, Bool.false_eq_true, ite_false,
                    List.any_cons, List.any_nil, Bool.or_false, CpiWriteWindow.contains]
                  have hSub (x y d : UInt64) (hnw : y.toNat + d.toNat < 2 ^ 64)
                      (hd : x.toNat < y.toNat ∨ y.toNat + d.toNat ≤ x.toNat) : decide (x - y < d) = false := by
                    rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
                    have hx := x.toNat_lt
                    have : UInt64.size = 2 ^ 64 := rfl
                    omega
                  have hMax (b : Bool) :
                      (if b = true then cpiWritebackDataLen ctxInfo.dataLen
                        (memReadU64 (sM.cpiHandler sM.mem inv).2 (ctxInfo.infoPtr + 16)) else 0).toNat ≤ 12096 := by
                    cases b
                    · simp only [Bool.false_eq_true, ite_false]
                      decide
                    · have hLe := cpiWritebackDataLen_le (origLen := ctxInfo.dataLen)
                        (newLen := memReadU64 (sM.cpiHandler sM.mem inv).2 (ctxInfo.infoPtr + 16))
                        (by
                          rw [hGeo.2.2.1]
                          decide)
                      rw [UInt64.le_iff_toNat_le, hGeo.2.2.1] at hLe
                      simpa only [ite_true, hGeo.2.2.1] using Nat.le_trans hLe
                        (show (AmmOff.size + MAX_PERMITTED_DATA_INCREASE).toNat ≤ 12096 by decide)
                  have hLo := lo.toNat_lt
                  have ⟨h8n, h16n, h32n⟩ : (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧
                      (32 : UInt64).toNat = 32 := ⟨rfl, rfl, rfl⟩
                  have h16 : (ctxInfo.infoPtr + 16).toNat = ctxInfo.infoPtr.toNat + 16 :=
                    u64_add_toNat_noWrap (by omega)
                  have h8 : (ctxInfo.lamportsPtr + 8).toNat = ctxInfo.lamportsPtr.toNat + 8 :=
                    u64_add_toNat_noWrap (by omega)
                  have hMax' := hMax (cpiModeOf sM inv == .committed || memEq32 sM.mem ctxInfo.ownerPtr inv.progKeyPtr)
                  have h5 := hSub a ctxInfo.dataPtr
                    (if (cpiModeOf sM inv == .committed || memEq32 sM.mem ctxInfo.ownerPtr inv.progKeyPtr) = true
                      then cpiWritebackDataLen ctxInfo.dataLen
                        (memReadU64 (sM.cpiHandler sM.mem inv).2 (ctxInfo.infoPtr + 16)) else 0)
                    (by omega) (by omega)
                  simp only [hSub a ctxInfo.lamportsPtr 8 (by omega) (by omega),
                    hSub a ctxInfo.ownerPtr 32 (by omega) (by omega),
                    hSub a (ctxInfo.infoPtr + 16) 8 (by omega) (by omega),
                    hSub a (ctxInfo.lamportsPtr + 8) 8 (by omega) (by omega),
                    Bool.and_false, Bool.or_false, Bool.false_or]
                  rw [show decide (a - ctxInfo.dataPtr < _) = false from h5]
                  simp only [Bool.and_false, Bool.false_eq_true, ite_false]
                · simp only [inv, Bool.eq_false_iff.mpr hWr, Bool.not_false, ite_true,
                    List.any_nil, Bool.false_eq_true, ite_false]

end Percolator.Verify.TypedOp23LpGrowTwoTxLink

#print axioms Percolator.Verify.TypedOp23LpGrowTwoTxLink.dispatch_oracleAmm_reducing_mode1_entry_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowTwoTxLink."
