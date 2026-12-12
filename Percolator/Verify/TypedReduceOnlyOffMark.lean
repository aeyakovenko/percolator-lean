import Percolator.Verify.TypedReduceOnlyAdmission
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedLiqMode1Exists
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene

/-!
# Off-mark reduce-only admission (issue #104)

Closes the proof gap in `TypedReduceOnlyAdmission` (#90):
1. Characterizes Core's compiled divergence guard (`applyExecSpread` `PErr.execPriceClamp` and
   `validateMatcherLeg`) and proves that compiled `OracleAmmMatcher.oracleAmmQuoteBody` quotes
   respect it (unconditionally in `mode = 4` when `maxMove = imBps - mmBps`, and under explicit
   feed/spread/skew bounds in `mode = 1` when `allowWideClose = 0`).
2. Proves constructive forward admission directly on compiled Core (`tradeCore` `mode = 1`,
   `tradeNettedCore` `mode = 4`, and `handleTrade` Op 11) at off-mark `execPrice`, capturing the
   exact asymmetric `requirePortfolioIm` and spread-solvency conditions.
3. Composes compiled `OracleAmmMatcher` forward execution with compiled Core off-mark reducing
   close (`tradeCore`/`tradeNettedCore` and Op 23 `handleTradeWithMatcher`).
-/

namespace Percolator.Verify.TypedReduceOnlyOffMark

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedCompanionSuite Percolator.Verify.TypedReduceOnlyAdmission
open Percolator.Verify.TypedReduceOnlyForwardPrefix Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1Exists (foreign_leg hdr_pfl Below)
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMultiMarketOutageExit

/-! ### Part 1: Matcher off-mark quote & Core divergence guard -/

/-- Absolute difference of two `Nat` values. -/
def absDiffNat (a b : Nat) : Nat :=
  if a > b then a - b else b - a

/-- Core's compiled `applyExecSpread` divergence bound `⌊markP · (imBps - mmBps) / BPS_DEN⌋`. -/
def coreMaxSlipNat (markP imBps mmBps : Nat) : Nat :=
  floorMulDiv markP (imBps - mmBps) BPS_DEN.toNat

/-- Response-buffer writeback exposing all five written header and quote fields. -/
theorem response_writes_rb_full (d : Ptr) (execPrice fillQty reqSeq : UInt64) (s : SvmState)
    (W : Ptr → Prop) (hv : SpanValid d AmmOff.size) (hw : ∀ x, inSpan d AmmOff.size x → W x) :
    ∃ u, (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq : SolanaM Unit) s = .ok () u ∧ MemStackOr s u W ∧
      u.readU64 (d + AmmOff.quotesBase) = execPrice ∧
      u.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
      u.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      u.readU32 (d + AmmOff.status) = 0 ∧
      u.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨u, run, m⟩ := response_writes_ok d execPrice fillQty reqSeq s W hv hw
  refine ⟨u, run, m, ?_⟩
  svm_symexec run
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_frame_close

/-- Quoted execution price produced by `oracleAmmQuoteBody` on a reducing fill, as a pure function
    of the entry state `s` and live feed `(feedP, feedC)`. -/
def quotedReducingExecPrice (d sPtr fData : Ptr) (markP maxMove : UInt64)
    (mode takerIsLong isRamping : UInt8) (s : SvmState) (k feedP feedC : UInt64) : UInt64 :=
  let buying := isBuyingB mode takerIsLong
  let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
  let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
  let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
  let redSp := s.readU64 (d + AmmOff.reduceSpreadBps)
  let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
  let md := UInt64.ofNat (floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat)
  let effInv := if ammInv < maxInv then ammInv else maxInv
  let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
  let refP := redRef buying markP feedP pad
  let skew := redSkew isRamping rs maxSkew
  let markLo := if markP > md then markP - md else 1
  let markHi := markP + md
  reducingBandValue mode buying (reducingRawValue buying refP skew redSp) markLo markHi

/-- Forward existence of compiled `oracleAmmQuoteBody` exposing the exact written off-mark
    `execPrice`, `fillQty`, and `MatcherReturn` header `(MAGIC_MRET, 0, reqSeq)`. -/
theorem oracleAmmQuoteBody_reducing_price_exists {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      t.readU64 (d + AmmOff.quotesBase) =
        quotedReducingExecPrice d sPtr fData markP maxMove mode takerIsLong isRamping s k feedP feedC ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨hk, hd, hlv, hs, hm, acc, slot, hRed, hls, hbk, hpo, cap, mhb, mmb, cpb, hvol, hinv, hq, hmf, hmode,
    hramp, hrew, hadd, hpx, room, hi, align⟩ := H
  obtain ⟨b, cs, ct, mc, hclock, hparse, hmul, hconf⟩ := acc
  obtain ⟨hcs, hb1, hb2, clockC⟩ := clock_cert (by omega) hi align hclock
  obtain ⟨hmq, hq1, hq2, mulC⟩ := mul_cert (by omega) (by omega) hmul
  unfold oracleAmmQuoteBody
  iterate 23 svm_fwd_step using [fwd_of_eq slot, clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  have cst : MemStackOr s st (fun _ => False) := by svm_wire_commit
  have rst : StackRoom st 352 :=
    StackStep.room_after (StackStep.room_after (k := 40) ⟨room, hi⟩ ⟨hb1, hb2⟩) ⟨hq1, hq2⟩
  refine confPad_cont_ok feedC _ _ _ _ ?_ ?_ ?_
  · rw [rd64 cst hd (by decide)]
    exact cpb
  · exact rst.mono (by decide)
  intro pad t1 fr1 hpad
  rw [rd64 cst hd (by decide)] at hpad
  obtain ⟨fs1, fm1⟩ := fr1
  have hc : (decide (k < MAX_LEGS) &&
      s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side) != SIDE_FLAT) = true := by
    have h := hRed
    simp only [AmmReducing, hk, ↓reduceIte] at h
    simp only [hk, decide_true, Bool.true_and, bne_iff_ne, ne_eq]
    intro e
    simp [e, SIDE_FLAT, SIDE_LONG, SIDE_SHORT] at h
  have rt1 : StackRoom t1 344 := fs1.room_after rst
  refine seq_mul (by decide) mmb (rt1.mono (by decide)) fun md w fr hmd => ?_
  have rw0 : StackRoom w 336 := fr.1.room_after rt1
  have cum : MemStackOr s w (fun _ => False) := (cst.trans_same fm1).trans_same fr.2
  refine seq_add (by omega) ?_
  refine seq_ld rfl (seq_ld rfl ?_)
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  rw [ite_eq_left hc]
  refine seq_ld rfl (seq_ld rfl (seq_req ?_ (seq_ld rfl (seq_req ?_ ?_))))
  · rw [rd8 cum hlv (by decide), rd64 cum hlv (by decide), Bool.and_eq_true]
    exact ⟨hbk, by simp only [hls, hcs, beq_self_eq_true]⟩
  · rw [rd8 cum hlv (by decide)]
    exact hpo
  show ∃ u, _ = _ ∧ _
  iterate 5 svm_fwd_step using [fwd_of_eq slot, clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  obtain ⟨hS, hSin⟩ := ammSlot_in_context d mSlot hd hm
  rw [← hs] at hS hSin
  refine ewma_vol_cont_ok _ _ _ _ _ _ _ _ _ _ (rw0.mono (by decide)) ?_ ?_ fun vol w2 fr2 hvol2 => ?_
  · rw [rd32 cum hS (by decide)]
    simp only [UInt32.toNat_toUInt64]
    exact UInt32.toNat_lt _
  · simp (disch := decide) only [rd64 cum hS, rd8 cum hS, rd16 cum hd, hcs]
    exact hvol
  show ∃ u, _ = _ ∧ _
  have cum2 : MemStackOr s w2 (fun _ => False) := cum.trans_same fr2.2
  have rw2 : StackRoom w2 320 := fr2.1.room_after rw0
  refine ewma_flow_cont_ok _ _ _ _ _ _ _ _ _ (rw2.mono (by decide)) ?_ ?_ fun flow w3 fr3 => ?_
  · split
    · decide
    · simp only [UInt32.toNat_toUInt64]
      exact UInt32.toNat_lt _
  · intro _ _
    rw [rd64 cst hS (by decide)]
    exact hinv
  show ∃ u, _ = _ ∧ _
  have cum3 : MemStackOr s w3 (fun _ => False) := cum2.trans_same fr3.2
  have rw3 : StackRoom w3 304 := fr3.1.room_after rw2
  have hfacts := amm_reducing_facts s fData k mode takerIsLong hk hRed
  refine seq_if hfacts.1 ?_
  refine reducing_price_and_fill_cont_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd (rw3.mono (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hmode
  · exact hramp
  · rw [rd64 cst hS (by decide)]
    exact (fill_of_reducing _ hfacts.1 maxQty _ _ hq hmf hfacts.2).1
  · rw [rd64 cst hS (by decide)]
    exact hinv
  · exact hadd pad hpad
  · intro rs hrs
    simp (disch := decide) only [rd64 cst hS, rd64 cst hd, rd64 cum3 hd] at hrs ⊢
    exact hpx pad md rs hpad hmd hrs
  · intro rs px t fr4 hrs hpx'
    simp (disch := decide) only [rd64 cst hS, rd64 cst hd, rd64 cum3 hd] at hrs hpx'
    have hP := hpx pad md rs hpad hmd hrs
    have hb : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat := hpx' ▸ ⟨hP.2.2.2.1, hP.2.2.2.2⟩
    have hreq : (decide (px > 0) && decide (px ≤ MAX_PRICE)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      exact hb
    have cum4 : MemStackOr s t (fun _ => False) := cum3.trans_same fr4.2
    have rt : StackRoom t 288 := fr4.1.room_after rw3
    refine seq_u (updateAmmRewardCounters_exists d _ feedP _ cs t hd (rt.mono (by decide)) ?_) fun t1 ⟨m1, _⟩ => ?_
    · simp (disch := decide) only [rd64 cum hS, rd8 cum hS]
      exact hrew
    refine seq_req hreq ?_
    refine seq_u (persistAmmInvLegacy_exists d sPtr _ _ _ _ t1 hd hS hSin) fun t2 ⟨m2, _⟩ => ?_
    refine persist_writeback_cont_ok sPtr _ _ _ _ _ _ _ _ _ _ t2 (inSpan d AmmOff.size) (fun _ => _) _ hS hSin
      fun t3 m3 => ?_
    obtain ⟨u, run, m, rp, rq, rmg, rst2, rsq⟩ :=
      response_writes_rb_full d px _ reqSeq t3 (inSpan d AmmOff.size) hd fun _ h => h
    have hPadW : pad = UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps))) :=
      UInt64.toNat_inj.mp (hpad.trans (Nat.mod_eq_of_lt cpb).symm)
    have hMdW : md = UInt64.ofNat (floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat) :=
      UInt64.toNat_inj.mp (hmd.trans (Nat.mod_eq_of_lt mmb).symm)
    have hRsBound : floorMulDiv (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
        s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
        LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
        (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat < 2 ^ 64 := by
      have le : (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
          s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
          LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat ≤
          (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := by
        split
        · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
        · exact Nat.le_refl _
      exact Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (s.readU64 (d + AmmOff.maxSkewBps)).toNat_lt
    have hRsW : rs = UInt64.ofNat (floorMulDiv
        (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
          s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
          LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
        (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat) :=
      UInt64.toNat_inj.mp (hrs.trans (Nat.mod_eq_of_lt hRsBound).symm)
    refine ⟨u, run, ((cum4.weaken fun _ h => h.elim).trans_same m1).trans_same (m2.trans_same (m3.trans_same m)),
      ?_, ?_, rmg, rst2, rsq⟩
    · unfold quotedReducingExecPrice
      dsimp only
      rw [rp, hpx', ← hPadW, ← hMdW, ← hRsW]
      rfl
    · rw [rq, rd64 cst hS (by decide)]
      have h := (fill_of_reducing _ hfacts.1 maxQty _ _ hq hmf hfacts.2).2
      simp only [ammInvOf, hk, ↓reduceIte]
      exact h

/-- In `mode = 4`, any reducing quote satisfying `PriceOk` lies in `[markP - md, markP + md]`
    when `md < markP` and `markP + md < 2 ^ 64`, hence passes Core's `applyExecSpread` divergence guard. -/
theorem reducingBandValue_mode4_within_divergence (buying : Bool) (refP skewBps redSp markP md : UInt64)
    (hLt : md.toNat < markP.toNat) (hAdd : markP.toNat + md.toNat < 2 ^ 64)
    (hOk : PriceOk buying 4 refP skewBps redSp (if markP > md then markP - md else 1) (markP + md)) :
    let px := reducingBandValue 4 buying (reducingRawValue buying refP skewBps redSp)
      (if markP > md then markP - md else 1) (markP + md)
    0 < px.toNat ∧ absDiffNat px.toNat markP.toNat ≤ md.toNat := by
  have hGt : markP > md := UInt64.lt_iff_toNat_lt.mpr hLt
  have hLoNat : (markP - md).toNat = markP.toNat - md.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  have hHiNat : (markP + md).toNat = markP.toNat + md.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAdd]
  have hGuard := hOk.2.2.1 (by decide)
  have hPos := hOk.2.2.2.1
  dsimp only
  simp only [hGt, ↓reduceIte, reducingBandValue, show ((4 : UInt8) == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hGuard hPos ⊢
  cases buying
  · simp only [Bool.false_eq_true, ↓reduceIte] at hGuard hPos ⊢
    have hGe : markP.toNat - md.toNat ≤ (reducingRawValue false refP skewBps redSp).toNat := by
      have := UInt64.le_iff_toNat_le.mp hGuard
      omega
    by_cases hCap : reducingRawValue false refP skewBps redSp > markP + md
    · simp only [hCap, ↓reduceIte, hHiNat] at hPos ⊢
      refine ⟨hPos, ?_⟩
      unfold absDiffNat
      split
      · omega
      · omega
    · simp only [hCap, ↓reduceIte] at hPos ⊢
      have hLe : (reducingRawValue false refP skewBps redSp).toNat ≤ markP.toNat + md.toNat := by
        have := UInt64.not_lt.mp hCap
        rw [UInt64.le_iff_toNat_le, hHiNat] at this
        exact this
      refine ⟨hPos, ?_⟩
      unfold absDiffNat
      split
      · omega
      · omega
  · simp only [↓reduceIte] at hGuard hPos ⊢
    have hLe : (reducingRawValue true refP skewBps redSp).toNat ≤ markP.toNat + md.toNat := by
      have := UInt64.le_iff_toNat_le.mp hGuard
      omega
    by_cases hCap : reducingRawValue true refP skewBps redSp < markP - md
    · simp only [hCap, ↓reduceIte, hLoNat] at hPos ⊢
      refine ⟨hPos, ?_⟩
      unfold absDiffNat
      split
      · omega
      · omega
    · simp only [hCap, ↓reduceIte] at hPos ⊢
      have hGe : markP.toNat - md.toNat ≤ (reducingRawValue true refP skewBps redSp).toNat := by
        have := UInt64.not_lt.mp hCap
        rw [UInt64.le_iff_toNat_le, hLoNat] at this
        exact this
      refine ⟨hPos, ?_⟩
      unfold absDiffNat
      split
      · omega
      · omega

/-- Exact divergence bound for `mode = 1` (`reducingRawValue` without matcher band clamp): whenever
    `|refP - markP| + reducingDelta refP skewBps redSp ≤ md` (and `md < markP`, no u64 wrap on add),
    the raw reducing quote stays within `md` of `markP` and passes Core's `PErr.execPriceClamp`. -/
theorem reducingRawValue_within_divergence (buying : Bool) (refP skewBps redSp markP : UInt64) (md : Nat)
    (hBnd : reducingDelta refP skewBps redSp < 2 ^ 64)
    (hAdd : reducingAdds buying skewBps redSp = true →
      refP.toNat + reducingDelta refP skewBps redSp < 2 ^ 64)
    (hLt : md < markP.toNat)
    (hClose : absDiffNat refP.toNat markP.toNat + reducingDelta refP skewBps redSp ≤ md) :
    absDiffNat (reducingRawValue buying refP skewBps redSp).toNat markP.toNat ≤ md := by
  unfold reducingRawValue
  dsimp only
  have hd : (UInt64.ofNat (reducingDelta refP skewBps redSp)).toNat = reducingDelta refP skewBps redSp :=
    Nat.mod_eq_of_lt hBnd
  by_cases ha : reducingAdds buying skewBps redSp = true
  · simp only [ha, ↓reduceIte]
    have hOv := hAdd ha
    have hVal : (refP + UInt64.ofNat (reducingDelta refP skewBps redSp)).toNat =
        refP.toNat + reducingDelta refP skewBps redSp := by
      rw [UInt64.toNat_add, hd, Nat.mod_eq_of_lt hOv]
    rw [hVal]
    unfold absDiffNat at hClose ⊢
    split at hClose
    · split
      · omega
      · omega
    · split
      · omega
      · omega
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : refP > UInt64.ofNat (reducingDelta refP skewBps redSp)
    · simp only [hgt, ↓reduceIte]
      have hSub : (refP - UInt64.ofNat (reducingDelta refP skewBps redSp)).toNat =
          refP.toNat - reducingDelta refP skewBps redSp := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hgt), hd]
      rw [hSub]
      unfold absDiffNat at hClose ⊢
      split at hClose
      · split
        · omega
        · omega
      · split
        · omega
        · omega
    · simp only [hgt, ↓reduceIte]
      have hLe : refP.toNat ≤ reducingDelta refP skewBps redSp := by
        have := UInt64.not_lt.mp hgt
        rw [UInt64.le_iff_toNat_le, hd] at this
        exact this
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1]
      unfold absDiffNat at hClose ⊢
      split at hClose
      · split
        · omega
        · omega
      · split
        · omega
        · omega

/-- Clean specialization for `mode = 1` at `feedP = markP`, `confPad = 0`:
    any spread/skew delta `reducingDelta markP skewBps redSp ≤ md < markP` stays inside `md`. -/
theorem reducingRawValue_aligned_within_divergence (buying : Bool) (skewBps redSp markP : UInt64) (md : Nat)
    (hMarkPos : 0 < markP.toNat)
    (hBnd : reducingDelta markP skewBps redSp < 2 ^ 64)
    (hAdd : reducingAdds buying skewBps redSp = true →
      markP.toNat + reducingDelta markP skewBps redSp < 2 ^ 64)
    (hLt : md < markP.toNat)
    (hDelta : reducingDelta markP skewBps redSp ≤ md) :
    absDiffNat (reducingRawValue buying (redRef buying markP markP 0) skewBps redSp).toNat markP.toNat ≤ md := by
  have hRef : redRef buying markP markP 0 = markP := by
    unfold redRef
    cases buying
    · rw [ite_eq_right (UInt64.lt_irrefl markP)]
      by_cases hgt0 : markP > 0
      · simp [hgt0]
      · exact absurd (show (0 : UInt64) < markP from UInt64.lt_iff_toNat_lt.mpr hMarkPos) hgt0
    · simp
  rw [hRef]
  refine reducingRawValue_within_divergence buying markP skewBps redSp markP md hBnd hAdd hLt ?_
  simpa [absDiffNat] using hDelta

/-- Compiled `oracleAmmQuoteBody` produces an off-mark quote satisfying Core's divergence guard
    `coreMaxSlipNat markP imBps mmBps` when `maxMove = imBps - mmBps` (as passed by Core Op 23):
    unconditionally in `mode = 4`, and under `hMode1` in `mode = 1`, where `hMode1` is EXACTLY Core's
    divergence guard on the raw reducing quote (off-mark quotes beyond the triangle bound
    `|refP - markP| + delta ≤ md` are accepted too). `reducingRawValue_within_divergence` remains
    the convenient sufficient corollary that discharges `hMode1`. -/
theorem oracleAmmQuoteBody_reducing_within_core_guard {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (hMode1 : mode = 1 →
      let buying := isBuyingB mode takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
      let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
      let redSp := s.readU64 (d + AmmOff.reduceSpreadBps)
      let effInv := if ammInv < maxInv then ammInv else maxInv
      let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
      let refP := redRef buying markP feedP pad
      let skew := redSkew isRamping rs maxSkew
      absDiffNat (reducingRawValue buying refP skew redSp).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) ∧
      0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
      (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      absDiffNat (t.readU64 (d + AmmOff.quotesBase)).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨t, run, mem, pxEq, fillEq, hMag, hSt, hSeq⟩ := oracleAmmQuoteBody_reducing_price_exists H
  have hSub : (imBps - mmBps).toNat = imBps.toNat - mmBps.toNat :=
    UInt64.toNat_sub_of_le _ _ hImMm
  have hSlipEq : floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat =
      coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat := by
    rw [coreMaxSlipNat, hSub]
  have hPadNat : (UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))).toNat =
      confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) := Nat.mod_eq_of_lt H.cpb
  have hMdNat : (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat =
      floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat := Nat.mod_eq_of_lt H.mmb
  have hRsBound : floorMulDiv (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
      s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
      LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat < 2 ^ 64 := by
    have le : (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
        s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
        LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat ≤
        (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := by
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    exact Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (s.readU64 (d + AmmOff.maxSkewBps)).toNat_lt
  have hRsNat : (UInt64.ofNat (floorMulDiv (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
      LegOff.rawBasis) < s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize +
      k * PflOff.legStride + LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat)).toNat =
      floorMulDiv (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
      s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
      LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat :=
    Nat.mod_eq_of_lt hRsBound
  refine ⟨t, run, mem, fillEq, ?_, ?_, ?_, hMag, hSt, hSeq⟩
  · rw [pxEq]
    exact (H.hpx _ _ _ hPadNat hMdNat hRsNat).2.2.2.1
  · rw [pxEq]
    exact (H.hpx _ _ _ hPadNat hMdNat hRsNat).2.2.2.2
  · rw [pxEq]
    unfold quotedReducingExecPrice
    dsimp only
    rcases Bool.or_eq_true _ _ |>.mp H.hmode with hm1 | hm4
    · obtain rfl : mode = 1 := beq_iff_eq.mp hm1
      simp only [reducingBandValue, beq_self_eq_true, ↓reduceIte]
      exact hMode1 rfl
    · obtain rfl : mode = 4 := beq_iff_eq.mp hm4
      have hPok := H.hpx _ _ _ hPadNat hMdNat hRsNat
      have hMhb : markP.toNat + (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat <
          2 ^ 64 := by
        rw [hMdNat]
        exact H.mhb
      have hMdLt' : (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat <
          markP.toNat := by
        rw [hMdNat, hSlipEq]
        exact hMdLt
      have hBound := (reducingBandValue_mode4_within_divergence (isBuyingB 4 takerIsLong) _ _ _ markP _
        hMdLt' hMhb hPok).2
      have hEqR : (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat =
          coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat := by
        rw [hMdNat, hSlipEq]
      rw [hEqR] at hBound
      exact hBound

/-! ### Part 2: Compiled Core off-mark reduce-only admission -/

/-- Exact `sideCapAndRedU64` when no ADL is active (`oiSide = rMktSide`) and `0 < qty ≤ rLeg ≤ rMktSide`. -/
theorem sideCapAndRedU64_noAdl_ok (oi rLeg qty : UInt64) (s : SvmState)
    (hq : 0 < qty.toNat) (hl : qty ≤ rLeg) (hm : rLeg ≤ oi) :
    sideCapAndRedU64 oi oi rLeg qty s = .ok qty s := by
  have ho : qty ≤ oi := UInt64.le_trans hl hm
  have hrPos : (0 : UInt64) < rLeg := UInt64.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mpr hq) hl
  have hoPos : (0 : UInt64) < oi := UInt64.lt_of_lt_of_le hrPos hm
  have hqPos : (0 : UInt64) < qty := UInt64.lt_iff_toNat_lt.mpr hq
  have h1 : (decide (qty ≤ oi) && decide (rLeg > 0) && decide (oi > 0)) = true := by
    simp [ho, hrPos, hoPos]
  have hcap : (if qty < rLeg then qty else rLeg) = qty := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hl
  have hcap2 : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hm
  have hprop : proportionalRawRedU64 qty rLeg oi oi s = .ok qty s := by
    unfold proportionalRawRedU64
    have ho0 : (oi == 0) = false :=
      beq_eq_false_iff_ne.mpr (fun e => by
        rw [e] at hoPos
        exact absurd hoPos (by decide))
    simp [ho0, hcap]
  unfold sideCapAndRedU64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, h1, ↓reduceIte, beq_self_eq_true,
    Pure.pure, SolanaM.pure, hcap2, decide_eq_true hl, hprop]
  have h2 : (if qty == rLeg then rLeg else qty) = qty := by
    split
    · exact (beq_iff_eq.mp ‹_›).symm
    · rfl
  rw [h2]
  have hReqEnd : (decide (qty > 0) && decide (rLeg ≥ qty) && decide (oi ≥ qty)) = true := by
    simp [hqPos, hl, ho]
  simp only [hReqEnd, ↓reduceIte]
  rfl

/-- Exact `deriveAdlU64` when `oi ≤ raw` and `oi = raw` (no ADL). -/
theorem deriveAdlU64_eq_ok (oi : UInt64) (s : SvmState) :
    deriveAdlU64 oi oi s = .ok ADL_ONE s := by
  unfold deriveAdlU64
  simp

/-- Exact `legCloseCap` when `oi = raw` and `raw > 0`. -/
theorem legCloseCap_eq_ok (rem oi : UInt64) (ho : 0 < oi.toNat) (s : SvmState) :
    legCloseCap rem oi oi s = .ok rem s := by
  unfold legCloseCap
  have ho0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr (fun e => by
    subst e
    simp at ho)
  simp [ho0]

private theorem openMargins_pub {s : SvmState} {M : Market} {L : Leg}
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40)
    (notional : ((effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000) < 2 ^ 64)
    (mm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (im : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ eff a nM b nI t,
      effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  have effOk : ∃ eff a, effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a := by
    unfold effQtyCeil
    by_cases hRaw0 : (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = 0
    · simp [hRaw0]
    · have hRawB : ((if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) == 0) = false :=
        beq_eq_false_iff_ne.mpr hRaw0
      simp only [hRawB, Bool.false_eq_true, ↓reduceIte]
      by_cases hOiGe : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) ≥
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort)
      · simp [hOiGe]
      · simp only [hOiGe, ↓reduceIte]
        have le := UInt64ArithAuto.mulDivCeil_le_left (a := L.rawBasis.toNat)
          (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hOiGe)))
        obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full L.rawBasis _ _ s hRaw0
          (Nat.lt_of_le_of_lt le L.rawBasis.toNat_lt) (room.mono (by omega))
        exact ⟨q, s', h⟩
  obtain ⟨eff, a, run⟩ := effOk
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by
    simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr]
  have cmaf (bps) (fit : marginReqNat (effNat L M) M.markPrice.toNat bps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
      {st} (r : MathSpecs.StackRoom st 16) :
      ∃ r0 t0, computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice bps M.minMm st = .ok r0 t0 := by
    unfold computeMarginWithAdlFloor
    by_cases he : (eff == 0) = true
    · exact ⟨0, st, by simp [he]⟩
    rw [ite_eq_right he]
    have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
    obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff M.markPrice POS_SCALE st (by decide)
      (value ▸ notional) (r.mono (by omega))
    have hmr : marginReqNat eff.toNat M.markPrice.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
      rw [marginReqNat, ite_eq_right hne, hq1]
      rfl
    have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 :=
      hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (value ▸ fit)
    obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
      (StackStep.room_after (need := 8) (k := 8) r hs1)
    have hReq : computeMarginReq eff M.markPrice bps st = .ok q2 s2 := by
      rw [computeMarginReq, ite_eq_right he]
      exact bind_step r1 r2
    have hq2 := (computeMarginReq_spec (r.mono (by omega)) hReq).1
    have hf : q2.toNat + (adlDustMargin eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort)).toNat < 2 ^ 64 := by
      rw [adlDustMargin_toNat, hq2]
      exact value ▸ fit
    exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 hf) rfl)⟩
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM⟩ := cmaf M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI⟩ := cmaf M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI,
    newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩

private theorem afterSet {s : SvmState} {set : SolanaM Unit} {k : Unit → SolanaM α} {C : SvmState → Prop}
    {Q : α → SvmState → Prop}
    (write : ∃ t, set s = .ok () t ∧ t.stackSp = s.stackSp ∧ C t)
    (next : ∀ t, C t → ExecAuto.ExecOk (k ()) t Q) : ExecAuto.ExecOk (set >>= k) s Q :=
  match write with | ⟨t, run, _, post⟩ => ExecAuto.ExecOk.bind_of_eq run (next t post)

/-- `syncLegMargins` forward existence on an open leg (`side ≠ SIDE_FLAT`, `rawBasis > 0`). -/
theorem syncLegMargins_act_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ t nM nI, syncLegMargins m p i curSlot s = .ok () t ∧ StackStep s t 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, hEffStep, hCm1S, hCm2S, mm, im⟩ :=
    openMargins_pub hs hr room hE1 hDm hDi
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have runOnly : ∃ s', syncLegMargins m p i curSlot s = .ok () s' := by
    have hExec : ∃ b s', syncLegMargins m p i curSlot s = .ok b s' ∧ True := by
      unfold syncLegMargins
      refine bind_totP _ (fieldRun Leg.cachedMm c.rl) (bind_totP _ (fieldRun Leg.cachedIm c.rl) ?_)
      refine bind_totP _ (fieldRun Leg.side c.rl) (bind_totP _ (fieldRun Leg.rawBasis c.rl) ?_)
      refine bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
        (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
      refine bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
        M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
      refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
      have c1 := c.stackOnly f hEffStep.2.1
      refine bind_totP _ (fieldRun Market.markPrice c1.rm) (bind_totP _ (fieldRun Market.minMm c1.rm)
        (bind_totP _ (fieldRun Market.mmBps c1.rm) ?_))
      refine bind_totP n0 hCm1 ?_
      have c2 := c1.stackOnly f hCm1S.2.1
      refine bind_totP _ (fieldRun Market.imBps c2.rm) (bind_totP n1 hCm2 ?_)
      have c3 := c2.stackOnly f hCm2S.2.1
      refine bind_totP _ (fieldRun PortfolioHeader.totalMm c3.rh)
        (bind_totP _ (fieldRun PortfolioHeader.totalIm c3.rh) ?_)
      generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
        then M.minMm else n0) = nM at mm ⊢
      generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
        then M.minMm else n1) = nI at im ⊢
      refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
      refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
      refine afterSet (ctx_set_PortfolioHeader_totalMm f c3 _) fun _ c4 => ?_
      refine afterSet (ctx_set_PortfolioHeader_totalIm f c4 _) fun _ c5 => ?_
      refine afterSet (ctx_set_Leg_cachedMm f c5 nM) fun _ c6 => ?_
      refine afterSet (ctx_set_Leg_cachedIm f c6 nI) fun _ c7 => ?_
      refine afterSet (ctx_set_Leg_lastRefreshSlot f c7 curSlot) fun _ c8 => ?_
      refine afterSet (ctx_set_Leg_bankruptMark f c8 0) fun _ c9 => ?_
      refine bind_totP _ (fieldRun Market.lastOracleSlot c9.rm) ?_
      refine afterSet (ctx_set_Leg_postOracle f c9 _) fun _ c10 => ?_
      refine bind_totP _ (fieldRun Leg.lockedMm c10.rl) ?_
      by_cases hA : L.lockedMm > nM
      all_goals simp only [hA, ↓reduceIte]
      · have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
        refine afterSet (ctx_set_Leg_lockedMm f c10 nM) fun _ c11 => ?_
        obtain ⟨r1, s9, h9, -, c12⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c11 (L.lockedMm - nM)
          (show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat by omega)
        obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c12 (L.lockedMm - nM)
          (show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64 by omega)
        exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩)
      by_cases hB : nM > L.lockedMm
      all_goals simp only [hB, ↓reduceIte]
      · refine bind_totP _ (fieldRun PortfolioHeader.capital c10.rh) ?_
        generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
        have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
        by_cases hT : tu > 0
        all_goals simp only [hT, ↓reduceIte]
        · refine afterSet (ctx_set_PortfolioHeader_capital f c10 (H.capital - tu)) fun _ c11 => ?_
          obtain ⟨r1, s9, h9, -, c12⟩ := ctx_add_PortfolioHeader_totalLockedMm f c11 tu
            (show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64 by omega)
          obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c12 (L.lockedMm + tu)
          exact bind_totP r1 h9 ⟨(), s10, h10, trivial⟩
        exact ⟨(), _, rfl, trivial⟩
      exact ⟨(), _, rfl, trivial⟩
    obtain ⟨_, s', h, _⟩ := hExec
    exact ⟨s', h⟩
  obtain ⟨t, run⟩ := runOnly
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ :=
    syncLegMargins_spec pf hi curSlot s t c.rd c.rm c.rh c.rl room run
  have hsp : StackStep s t 40 :=
    TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s t room run
  exact ⟨t, nM, nI, run, hsp, hnM, hnI, c.trans cs, hLF⟩

/-- Expected leg after `debitLegRaw` by `rawSub`. -/
def debitedLeg (L : Leg) (rawSub : UInt64) : Leg :=
  if L.rawBasis = rawSub then { L with rawBasis := 0, side := SIDE_FLAT }
  else { L with rawBasis := L.rawBasis - rawSub }

/-- Expected market after `debitLegRaw` by `rawSub` (`activeLegs` decrements iff full close). -/
def debitedMkt (M : Market) (L : Leg) (rawSub : UInt64) : Market :=
  if L.rawBasis = rawSub then { M with activeLegs := M.activeLegs - 1 } else M

/-- Forward existence for `debitLegRaw` covering BOTH full close (`rawSub = L.rawBasis`) and
    partial close (`rawSub < L.rawBasis`). -/
theorem debitLegRaw_reduce_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (_hPos : 0 < rawSub.toNat) (hle : rawSub ≤ L.rawBasis)
    (hCnt : L.rawBasis = rawSub → 1 ≤ M.activeLegs.toNat)
    (hFullMm : L.rawBasis = rawSub →
      (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullIm : L.rawBasis = rawSub →
      (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFits : SyncFits (debitedLeg L rawSub) (debitedMkt M L rawSub) H) :
    ∃ t nM nI, debitLegRaw m p i rawSub curSlot s = .ok () t ∧ StackStep s t 40 ∧
      nM.toNat = newMarginNat (debitedLeg L rawSub) (debitedMkt M L rawSub) M.mmBps ∧
      nI.toNat = newMarginNat (debitedLeg L rawSub) (debitedMkt M L rawSub) M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D (debitedMkt M L rawSub)
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { debitedLeg L rawSub with
          cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  have hSubNat : (L.rawBasis - rawSub).toNat = L.rawBasis.toNat - rawSub.toNat :=
    UInt64.toNat_sub_of_le _ _ hle
  obtain ⟨s1, r1, sp1, c1⟩ := ctx_set_Leg_rawBasis f c (L.rawBasis - rawSub)
  by_cases hFull : L.rawBasis = rawSub
  · have hRem0 : L.rawBasis - rawSub = 0 := by rw [hFull, UInt64.sub_self]
    have hEqB : (L.rawBasis - rawSub == 0) = true := beq_iff_eq.mpr hRem0
    obtain ⟨s2, r2, sp2, c2⟩ := ctx_set_Leg_side f c1 SIDE_FLAT
    obtain ⟨_, s3, r3, sp3, c3⟩ := ctx_sub_Market_activeLegs f c2 1 (hCnt hFull)
    have hL' : debitedLeg L rawSub = { L with rawBasis := 0, side := SIDE_FLAT } := by
      simp [debitedLeg, hFull]
    have hM' : debitedMkt M L rawSub = { M with activeLegs := M.activeLegs - 1 } := by
      simp [debitedMkt, hFull]
    rw [hL', hM'] at hFits ⊢
    obtain ⟨-, -, -, -, -, -, -, hlock, hcap⟩ := hFits
    have room3 : MathSpecs.StackRoom s3 40 := room.of_sp_eq (sp3.trans (sp2.trans sp1))
    obtain ⟨t, nM, nI, sync, spt, -, -, flat, ct, lf⟩ :=
      sync_run pf hi curSlot (by simpa [hRem0] using c3) room3 (Or.inl rfl)
        (by simpa using hFullMm hFull) (by simpa using hFullIm hFull) hlock hcap
    obtain ⟨rfl, rfl⟩ := flat rfl
    have hStep : StackStep s t 40 := by
      unfold StackStep
      rw [spt, sp3, sp2, sp1]
      have := room.1
      omega
    refine ⟨t, 0, 0, ?_, hStep, ?_, ?_, ct, lf⟩
    · unfold debitLegRaw
      refine bind_step (fieldRun Leg.rawBasis c.rl) (bind_step r1 ?_)
      simp only [hEqB, ↓reduceIte]
      exact bind_step r2 (bind_step r3 sync)
    · simp [newMarginNat, effNat, marginAdlFloorNat]
    · simp [newMarginNat, effNat, marginAdlFloorNat]
  · have hRemPos : 0 < (L.rawBasis - rawSub).toNat := by
      have hne : L.rawBasis.toNat ≠ rawSub.toNat := fun h => hFull (UInt64.toNat_inj.mp h)
      have := UInt64.le_iff_toNat_le.mp hle
      omega
    have hRemNe : (L.rawBasis - rawSub == 0) = false :=
      beq_eq_false_iff_ne.mpr (fun e => by
        rw [e] at hRemPos
        simp at hRemPos)
    have hL' : debitedLeg L rawSub = { L with rawBasis := L.rawBasis - rawSub } := by
      simp [debitedLeg, hFull]
    have hM' : debitedMkt M L rawSub = M := by
      simp [debitedMkt, hFull]
    rw [hL', hM'] at hFits ⊢
    have room1 : MathSpecs.StackRoom s1 40 := room.of_sp_eq sp1
    obtain ⟨t, nM, nI, sync, spt, hm, hi', ct, lf⟩ :=
      syncLegMargins_act_exists pf hi curSlot c1 room1 hs hRemPos hFits
    have hStep : StackStep s t 40 := by
      have h1 := spt.1
      have h2 := spt.2
      unfold StackStep
      rw [sp1] at h1 h2
      exact ⟨h1, h2⟩
    refine ⟨t, nM, nI, ?_, hStep, hm, hi', ct, lf⟩
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis c.rl) (bind_step r1 ?_)
    simp only [hRemNe, Bool.false_eq_true, ↓reduceIte]
    exact sync

/-- Frame transport across two disjoint portfolios inside `QuadFrame` (yielding a fresh `Ctx s1 s1`). -/
theorem quad_transport_other_pfl {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {iB : UInt64} (hiB : iB.toNat < 8)
    {s0 s1 : SvmState} {D D1 : Dex} {M M1 : Market} {HA : PortfolioHeader} {LA : Leg}
    {HB : PortfolioHeader} {LB : Leg} {iA : UInt64} (hiA : iA.toNat < 8)
    (cA : Ctx s0 s1 d m pA (legPtrAt pA iA) D1 M1 HA LA)
    (cB : Ctx s0 s0 d m pB (legPtrAt pB iB) D M HB LB) :
    Ctx s1 s1 d m pB (legPtrAt pB iB) D1 M1 HB LB :=
  TypedLiqMode1Exists.Ctx.foreign qf hiA hiB cA cB

/-- Pre-debit market state after bilateral OI/rawBasis decrement and ADL reset to `ADL_ONE`. -/
def baseRedMkt (M : Market) (qty : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty,
           rawBasisLong := M.rawBasisLong - qty, rawBasisShort := M.rawBasisShort - qty,
           adlLong := ADL_ONE, adlShort := ADL_ONE }

/-- `bilateralReduceCore` forward existence (with `requirePosRemEff = true`) when no ADL is active
    (`oiLong = rawBasisLong`, `oiShort = rawBasisShort`) and `0 < qty ≤ min rLegL rLegS`. -/
theorem bilateralReduceCore_noAdl_exists {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (qty curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg}
    (cL : Ctx s0 s d m pL (legPtrAt pL slotL) D M HL LL)
    (cS : Ctx s0 s d m pS (legPtrAt pS slotS) D M HS LS)
    (room : MathSpecs.StackRoom s 80)
    (hsL : LL.side ≠ SIDE_FLAT) (hsS : LS.side ≠ SIDE_FLAT)
    (hNoAdlL : M.oiLong = M.rawBasisLong) (hNoAdlS : M.oiShort = M.rawBasisShort)
    (hq : 0 < qty.toNat) (hleL : qty ≤ LL.rawBasis) (hleS : qty ≤ LS.rawBasis)
    (hMktL : LL.rawBasis ≤ M.oiLong) (hMktS : LS.rawBasis ≤ M.oiShort)
    (hCntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat)
    (hCntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat)
    (hFullMmL : LL.rawBasis = qty →
      (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImL : LL.rawBasis = qty →
      (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullMmS : LS.rawBasis = qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImS : LS.rawBasis = qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFitsL : SyncFits (debitedLeg LL qty) (debitedMkt (baseRedMkt M qty) LL qty) HL)
    (hFitsS : SyncFits (debitedLeg LS qty) (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) HS) :
    let M1 := baseRedMkt M qty
    let M2 := debitedMkt M1 LL qty
    let M3 := debitedMkt M2 LS qty
    let nML := UInt64.ofNat (newMarginNat (debitedLeg LL qty) M2 M.mmBps)
    let nIL := UInt64.ofNat (newMarginNat (debitedLeg LL qty) M2 M.imBps)
    let nMS := UInt64.ofNat (newMarginNat (debitedLeg LS qty) M3 M.mmBps)
    let nIS := UInt64.ofNat (newMarginNat (debitedLeg LS qty) M3 M.imBps)
    ∃ t, bilateralReduceCore m pL pS slotL slotS qty qty qty curSlot true s = .ok () t ∧
      StackStep s t 80 ∧
      MemStackOr s t (QuadWall d m pL pS) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
      Ctx t t d m pL (legPtrAt pL slotL) D M3
        { HL with totalMm := (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0) + nML
                  totalIm := (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0) + nIL
                  capital := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).2.1
                  totalLockedMm := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).2.2 }
        { debitedLeg LL qty with
          cachedMm := nML, cachedIm := nIL, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).1 } ∧
      Ctx t t d m pS (legPtrAt pS slotS) D M3
        { HS with totalMm := (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0) + nMS
                  totalIm := (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0) + nIS
                  capital := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).2.1
                  totalLockedMm := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).2.2 }
        { debitedLeg LS qty with
          cachedMm := nMS, cachedIm := nIS, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).1 } := by
  have fL := qf.pfL.leg hiL
  have fS := qf.pfS.leg hiS
  have cL0 : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL := ⟨cL.rd, cL.rm, cL.rh, cL.rl, MemStackOr.refl _ _⟩
  have cS0 : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS := ⟨cS.rd, cS.rm, cS.rh, cS.rl, MemStackOr.refl _ _⟩
  have hqMktL : qty ≤ M.oiLong := UInt64.le_trans hleL hMktL
  have hqMktS : qty ≤ M.oiShort := UInt64.le_trans hleS hMktS
  have hqRawL : qty ≤ M.rawBasisLong := hNoAdlL ▸ hqMktL
  have hqRawS : qty ≤ M.rawBasisShort := hNoAdlS ▸ hqMktS
  have hqU : (0 : UInt64) < qty := UInt64.lt_iff_toNat_lt.mpr hq
  have hReq1 : (decide (qty ≤ M.oiLong) && decide (qty ≤ M.oiShort) && decide (qty > 0) && decide (qty > 0) &&
      decide (M.rawBasisLong ≥ qty) && decide (M.rawBasisShort ≥ qty)) = true := by
    simp [hqMktL, hqMktS, hqRawL, hqRawS, hqU]
  have hReq2 : (decide (LL.rawBasis ≥ qty) && decide (LS.rawBasis ≥ qty)) = true := by
    simp [hleL, hleS]
  have hOiEqL : M.oiLong - qty = M.rawBasisLong - qty := by rw [hNoAdlL]
  have hOiEqS : M.oiShort - qty = M.rawBasisShort - qty := by rw [hNoAdlS]
  have hReq3 : (decide (M.oiLong - qty ≤ M.rawBasisLong - qty) &&
      decide (M.oiShort - qty ≤ M.rawBasisShort - qty)) = true := by
    simp [hOiEqL, hOiEqS]
  have hAdlL : deriveAdlU64 (M.oiLong - qty) (M.rawBasisLong - qty) s = .ok ADL_ONE s := by
    rw [hOiEqL]
    exact deriveAdlU64_eq_ok _ s
  have hAdlS : deriveAdlU64 (M.oiShort - qty) (M.rawBasisShort - qty) s = .ok ADL_ONE s := by
    rw [hOiEqS]
    exact deriveAdlU64_eq_ok _ s
  have hRemCapL : (if LL.rawBasis - qty > 0 then do
        SolanaM.require ((← legCloseCap (LL.rawBasis - qty) (M.oiLong - qty) (M.rawBasisLong - qty)) > 0)
          PErr.invalidParams
      else pure ()) s = .ok () s := by
    by_cases h0 : LL.rawBasis - qty > 0
    · simp only [h0, ↓reduceIte]
      have h0n : 0 < (LL.rawBasis - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
      have hoiPos : 0 < (M.rawBasisLong - qty).toNat := by
        have := UInt64.le_iff_toNat_le.mp hleL
        have := UInt64.le_iff_toNat_le.mp hMktL
        rw [hNoAdlL] at this
        rw [UInt64.toNat_sub_of_le _ _ hleL] at h0n
        rw [UInt64.toNat_sub_of_le _ _ hqRawL]
        omega
      refine bind_step (by
        rw [hOiEqL]
        exact legCloseCap_eq_ok _ _ hoiPos s) ?_
      simp only [SolanaM.require, h0, decide_true, ↓reduceIte]
      rfl
    · simp only [h0, ↓reduceIte]
      rfl
  have hRemCapS : (if LS.rawBasis - qty > 0 then do
        SolanaM.require ((← legCloseCap (LS.rawBasis - qty) (M.oiShort - qty) (M.rawBasisShort - qty)) > 0)
          PErr.invalidParams
      else pure ()) s = .ok () s := by
    by_cases h0 : LS.rawBasis - qty > 0
    · simp only [h0, ↓reduceIte]
      have h0n : 0 < (LS.rawBasis - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
      have hoiPos : 0 < (M.rawBasisShort - qty).toNat := by
        have := UInt64.le_iff_toNat_le.mp hleS
        have := UInt64.le_iff_toNat_le.mp hMktS
        rw [hNoAdlS] at this
        rw [UInt64.toNat_sub_of_le _ _ hleS] at h0n
        rw [UInt64.toNat_sub_of_le _ _ hqRawS]
        omega
      refine bind_step (by
        rw [hOiEqS]
        exact legCloseCap_eq_ok _ _ hoiPos s) ?_
      simp only [SolanaM.require, h0, decide_true, ↓reduceIte]
      rfl
    · simp only [h0, ↓reduceIte]
      rfl
  obtain ⟨s1, hs1, sp1, c1L⟩ := ctx_set_Market_oiLong fL cL0 (M.oiLong - qty)
  obtain ⟨s2, hs2, sp2, c2L⟩ := ctx_set_Market_oiShort fL c1L (M.oiShort - qty)
  obtain ⟨s3, hs3, sp3, c3L⟩ := ctx_set_Market_rawBasisLong fL c2L (M.rawBasisLong - qty)
  obtain ⟨s4, hs4, sp4, c4L⟩ := ctx_set_Market_rawBasisShort fL c3L (M.rawBasisShort - qty)
  obtain ⟨s5, hs5, sp5, c5L⟩ := ctx_set_Market_adlLong fL c4L ADL_ONE
  obtain ⟨s6, hs6, sp6, c6L⟩ := ctx_set_Market_adlShort fL c5L ADL_ONE
  have sp6Eq : s6.stackSp = s.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  have room6 : MathSpecs.StackRoom s6 40 := (room.mono (by omega)).of_sp_eq sp6Eq
  have c6L' : Ctx s s6 d m pL (legPtrAt pL slotL) D (baseRedMkt M qty) HL LL := c6L
  have hCntL' : LL.rawBasis = qty → 1 ≤ (baseRedMkt M qty).activeLegs.toNat := hCntL
  obtain ⟨s7, nML, nIL, hDebL, sp7, hnML, hnIL, c7L, _⟩ :=
    debitLegRaw_reduce_exists qf.pfL hiL qty curSlot c6L' room6 hsL hq hleL hCntL' hFullMmL hFullImL hFitsL
  have c7S : Ctx s7 s7 d m pS (legPtrAt pS slotS) D _ HS LS :=
    quad_transport_other_pfl qf hiS hiL c7L cS0
  have room7 : MathSpecs.StackRoom s7 40 := by
    have h1 := sp7.1
    have h2 := sp7.2
    rw [sp6Eq] at h1 h2
    exact ⟨by
      have := room.1
      omega, by
      have := room.2
      omega⟩
  have hCntS' : LS.rawBasis = qty → 1 ≤ (debitedMkt (baseRedMkt M qty) LL qty).activeLegs.toNat := by
    intro hEq
    have h0 := hCntS hEq
    unfold debitedMkt at h0 ⊢
    by_cases hL : LL.rawBasis = qty
    · simp [hL, baseRedMkt] at h0 ⊢
      exact h0
    · simp [hL, baseRedMkt] at h0 ⊢
      exact h0
  have hFullMmS' : LS.rawBasis = qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat +
        (debitedMkt (baseRedMkt M qty) LL qty).minMm.toNat < 2 ^ 64 := by
    intro hEq
    have h0 := hFullMmS hEq
    rwa [show (debitedMkt (baseRedMkt M qty) LL qty).minMm = M.minMm by
      unfold debitedMkt baseRedMkt
      split
      · rfl
      · rfl]
  have hFullImS' : LS.rawBasis = qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat +
        (debitedMkt (baseRedMkt M qty) LL qty).minMm.toNat < 2 ^ 64 := by
    intro hEq
    have h0 := hFullImS hEq
    rwa [show (debitedMkt (baseRedMkt M qty) LL qty).minMm = M.minMm by
      unfold debitedMkt baseRedMkt
      split
      · rfl
      · rfl]
  obtain ⟨s8, nMS, nIS, hDebS, sp8, hnMS, hnIS, c8S, _⟩ :=
    debitLegRaw_reduce_exists qf.pfS hiS qty curSlot c7S room7 hsS hq hleS hCntS' hFullMmS' hFullImS' hFitsS
  have c7L0 : Ctx s7 s7 d m pL (legPtrAt pL slotL) D _ _ _ :=
    ⟨c7L.rd, c7L.rm, c7L.rh, c7L.rl, MemStackOr.refl _ _⟩
  have c8L_mid : Ctx s8 s8 d m pL (legPtrAt pL slotL) D _ _ _ :=
    quad_transport_other_pfl qf.swap hiL hiS c8S c7L0
  have hW07 : MemStackOr s s7 (Op17Wall d m pL (legPtrAt pL slotL)) := op17_wall_of_ctx fL c7L
  have hW78 : MemStackOr s7 s8 (Op17Wall d m pS (legPtrAt pS slotS)) := op17_wall_of_ctx fS c8S
  have hWall78 : MemStackOr s s8 (QuadWall d m pL pS) := by
    have hW1 : MemStackOr s s7 (QuadWall d m pL pS) :=
      MemStackOr.weaken (fun _ h => by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
        · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hiL h)))) hW07
    have hW2 : MemStackOr s7 s8 (QuadWall d m pL pS) :=
      MemStackOr.weaken (fun _ h => by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
        · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hiS h)))) hW78
    exact hW1.trans_same hW2
  have hSp8 : StackStep s s8 80 := by
    have h1 := sp7.1
    have h2 := sp7.2
    have h3 := sp8.1
    have h4 := sp8.2
    rw [sp6Eq] at h1 h2
    exact ⟨by omega, Nat.le_trans h4 h2⟩
  have hOtherL : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      Leg.read s8 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := by
    intro j hj hne
    have h1 := Ctx.other_leg qf.pfL hiL hj hne.symm c7L
    have h2 := foreign_leg qf.swap hiS hj hW78
    exact h2.trans h1
  have hOtherS : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      Leg.read s8 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := by
    intro j hj hne
    have h1 := foreign_leg qf hiL hj hW07
    have h2 := Ctx.other_leg qf.pfS hiS hj hne.symm c8S
    exact h2.trans h1
  have hTail : (do
      Market.set_oiLong m (M.oiLong - qty)
      Market.set_oiShort m (M.oiShort - qty)
      Market.set_rawBasisLong m (M.rawBasisLong - qty)
      Market.set_rawBasisShort m (M.rawBasisShort - qty)
      Market.set_adlLong m ADL_ONE
      Market.set_adlShort m ADL_ONE
      debitLegRaw m pL slotL qty curSlot
      debitLegRaw m pS slotS qty curSlot : SolanaM Unit) s = .ok () s8 :=
    bind_step hs1 (bind_step hs2 (bind_step hs3 (bind_step hs4
      (bind_step hs5 (bind_step hs6 (bind_step hDebL hDebS))))))
  have hStepCapS : (do
      if LS.rawBasis - qty > 0 then
        SolanaM.require ((← legCloseCap (LS.rawBasis - qty) (M.oiShort - qty) (M.rawBasisShort - qty)) > 0)
          PErr.invalidParams
      Market.set_oiLong m (M.oiLong - qty)
      Market.set_oiShort m (M.oiShort - qty)
      Market.set_rawBasisLong m (M.rawBasisLong - qty)
      Market.set_rawBasisShort m (M.rawBasisShort - qty)
      Market.set_adlLong m ADL_ONE
      Market.set_adlShort m ADL_ONE
      debitLegRaw m pL slotL qty curSlot
      debitLegRaw m pS slotS qty curSlot : SolanaM Unit) s = .ok () s8 := by
    by_cases h0 : LS.rawBasis - qty > 0
    · simp only [h0, ↓reduceIte]
      have h0n : 0 < (LS.rawBasis - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
      have hoiPos : 0 < (M.rawBasisShort - qty).toNat := by
        have := UInt64.le_iff_toNat_le.mp hleS
        have := UInt64.le_iff_toNat_le.mp hMktS
        rw [hNoAdlS] at this
        rw [UInt64.toNat_sub_of_le _ _ hleS] at h0n
        rw [UInt64.toNat_sub_of_le _ _ hqRawS]
        omega
      refine bind_step (by
          rw [hOiEqS]
          exact legCloseCap_eq_ok _ _ hoiPos s)
        (bind_step (guard (by simp [h0])) hTail)
    · simp only [h0, ↓reduceIte]
      exact hTail
  have run : bilateralReduceCore m pL pS slotL slotS qty qty qty curSlot true s = .ok () s8 := by
    unfold bilateralReduceCore
    refine bind_step (fieldRun Market.oiLong cL.rm) (bind_step (fieldRun Market.oiShort cL.rm) ?_)
    refine bind_step (fieldRun Market.rawBasisLong cL.rm) (bind_step (fieldRun Market.rawBasisShort cL.rm) ?_)
    refine bind_step (guard hReq1) ?_
    refine bind_step (fieldRun Leg.rawBasis cL.rl) (bind_step (fieldRun Leg.rawBasis cS.rl) ?_)
    refine bind_step (guard hReq2) (bind_step (guard hReq3) ?_)
    refine bind_step hAdlL (bind_step hAdlS ?_)
    simp only [↓reduceIte]
    by_cases h0 : LL.rawBasis - qty > 0
    · simp only [h0, ↓reduceIte]
      have h0n : 0 < (LL.rawBasis - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
      have hoiPos : 0 < (M.rawBasisLong - qty).toNat := by
        have := UInt64.le_iff_toNat_le.mp hleL
        have := UInt64.le_iff_toNat_le.mp hMktL
        rw [hNoAdlL] at this
        rw [UInt64.toNat_sub_of_le _ _ hleL] at h0n
        rw [UInt64.toNat_sub_of_le _ _ hqRawL]
        omega
      exact bind_step (by
          rw [hOiEqL]
          exact legCloseCap_eq_ok _ _ hoiPos s)
        (bind_step (guard (by simp [h0])) hStepCapS)
    · simp only [h0, ↓reduceIte]
      exact hStepCapS
  have hBaseMm : (baseRedMkt M qty).mmBps = M.mmBps := rfl
  have hBaseIm : (baseRedMkt M qty).imBps = M.imBps := rfl
  have hBaseOr : (baseRedMkt M qty).lastOracleSlot = M.lastOracleSlot := rfl
  have hM2mm : (debitedMkt (baseRedMkt M qty) LL qty).mmBps = M.mmBps := by
    unfold debitedMkt
    split
    · rfl
    · rfl
  have hM2im : (debitedMkt (baseRedMkt M qty) LL qty).imBps = M.imBps := by
    unfold debitedMkt
    split
    · rfl
    · rfl
  have hM2or : (debitedMkt (baseRedMkt M qty) LL qty).lastOracleSlot = M.lastOracleSlot := by
    unfold debitedMkt
    split
    · exact hBaseOr
    · exact hBaseOr
  have hM3mm : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).mmBps = M.mmBps := by
    unfold debitedMkt
    split
    · exact hM2mm
    · exact hM2mm
  have hM3im : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).imBps = M.imBps := by
    unfold debitedMkt
    split
    · exact hM2im
    · exact hM2im
  have hM3or : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).lastOracleSlot = M.lastOracleSlot := by
    unfold debitedMkt
    split
    · split
      · exact hBaseOr
      · exact hBaseOr
    · split
      · exact hBaseOr
      · exact hBaseOr
  have hNML_w : UInt64.ofNat (newMarginNat (debitedLeg LL qty)
      (debitedMkt (baseRedMkt M qty) LL qty) M.mmBps) = nML :=
    UInt64.toNat_inj.mp (by rw [← hBaseMm, ← hnML, UInt64.ofNat_toNat])
  have hNIL_w : UInt64.ofNat (newMarginNat (debitedLeg LL qty)
      (debitedMkt (baseRedMkt M qty) LL qty) M.imBps) = nIL :=
    UInt64.toNat_inj.mp (by rw [← hBaseIm, ← hnIL, UInt64.ofNat_toNat])
  have hNMS_w : UInt64.ofNat (newMarginNat (debitedLeg LS qty)
      (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) M.mmBps) = nMS :=
    UInt64.toNat_inj.mp (by rw [← hM2mm, ← hnMS, UInt64.ofNat_toNat])
  have hNIS_w : UInt64.ofNat (newMarginNat (debitedLeg LS qty)
      (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) M.imBps) = nIS :=
    UInt64.toNat_inj.mp (by rw [← hM2im, ← hnIS, UInt64.ofNat_toNat])
  refine ⟨s8, run, hSp8, hWall78, hOtherL, hOtherS, ?_, ?_⟩
  · refine ⟨c8L_mid.rd, c8L_mid.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [hNML_w, hNIL_w] using c8L_mid.rh
    · simpa only [hNML_w, hNIL_w, hBaseOr] using c8L_mid.rl
  · refine ⟨c8S.rd, c8S.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [hNMS_w, hNIS_w, hM3mm, hM3im] using c8S.rh
    · simpa only [hNMS_w, hNIS_w, hM3mm, hM3im, hM2or] using c8S.rl

/-- Exact off-mark spread computed by `applyExecSpread`. -/
def execSpreadNat (qty execPrice markPrice : Nat) : Nat :=
  if execPrice = 0 ∨ execPrice = markPrice then 0
  else ceilMulDiv qty (absDiffNat execPrice markPrice) POS_SCALE.toNat

/-- Constructive forward existence for `applyExecSpread m pA pB qty execPrice clamp`:
    when `clamp = true`, requires `|execPrice - markP| ≤ coreMaxSlipNat markP imBps mmBps`, and
    when `clamp = false`, no divergence guard is enforced.
    When `execPrice > markP`, `pA` pays `spread` to `pB`, and when `execPrice < markP`,
    `pB` pays `spread` to `pA`. -/
theorem applyExecSpread_exists {d m pA pB : Ptr} (qf : QuadFrame d m pA pB)
    {slotA slotB : UInt64} (hiA : slotA.toNat < 8) (hiB : slotB.toNat < 8)
    (qty execPrice : UInt64) (clamp : Bool) {s0 s : SvmState}
    {D : Dex} {M : Market} {HA HB : PortfolioHeader} {LA LB : Leg}
    (cA : Ctx s0 s d m pA (legPtrAt pA slotA) D M HA LA)
    (cB : Ctx s0 s d m pB (legPtrAt pB slotB) D M HB LB)
    (room : MathSpecs.StackRoom s 16)
    (hClamp : clamp = true → execPrice ≠ 0 → execPrice ≠ M.markPrice →
      M.mmBps ≤ M.imBps ∧
      floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat)
    (hSprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPayA : execPrice ≠ 0 → execPrice > M.markPrice →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HA.capital.toNat)
    (hRecvB : execPrice ≠ 0 → execPrice > M.markPrice →
      HB.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPayB : execPrice ≠ 0 → execPrice < M.markPrice →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HB.capital.toNat)
    (hRecvA : execPrice ≠ 0 → execPrice < M.markPrice →
      HA.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64) :
    let sprW := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat)
    let HA' := if execPrice = 0 ∨ execPrice = M.markPrice then HA
      else if execPrice > M.markPrice then { HA with capital := HA.capital - sprW }
      else { HA with capital := HA.capital + sprW }
    let HB' := if execPrice = 0 ∨ execPrice = M.markPrice then HB
      else if execPrice > M.markPrice then { HB with capital := HB.capital + sprW }
      else { HB with capital := HB.capital - sprW }
    ∃ t, applyExecSpread m pA pB qty execPrice clamp s = .ok () t ∧
      StackStep s t 16 ∧ MemStackOr s t (QuadWall d m pA pB) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pA j) = Leg.read s (legPtrAt pA j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pB j) = Leg.read s (legPtrAt pB j)) ∧
      Ctx t t d m pA (legPtrAt pA slotA) D M HA' LA ∧
      Ctx t t d m pB (legPtrAt pB slotB) D M HB' LB := by
  have fA := qf.pfL.leg hiA
  have fB := qf.pfS.leg hiB
  have cA0 : Ctx s s d m pA (legPtrAt pA slotA) D M HA LA := ⟨cA.rd, cA.rm, cA.rh, cA.rl, MemStackOr.refl _ _⟩
  have cB0 : Ctx s s d m pB (legPtrAt pB slotB) D M HB LB := ⟨cB.rd, cB.rm, cB.rh, cB.rl, MemStackOr.refl _ _⟩
  by_cases h0 : execPrice = 0
  · refine ⟨s, ?_, StackStep.refl s 16, MemStackOr.refl s _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · unfold applyExecSpread
      simp [h0]
    · simp [h0]
      exact cA0
    · simp [h0]
      exact cB0
  by_cases hm : execPrice = M.markPrice
  · refine ⟨s, ?_, StackStep.refl s 16, MemStackOr.refl s _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · unfold applyExecSpread
      have h0n : ¬ (execPrice == 0) = true := by simp [h0]
      have hmb : (execPrice == M.markPrice) = true := beq_iff_eq.mpr hm
      refine (congrFun (ite_eq_right h0n) s).trans ?_
      refine bind_step (fieldRun Market.markPrice cA.rm) ?_
      simp [hmb]
    · simp [hm]
      exact cA0
    · simp [hm]
      exact cB0
  have h0n : ¬ (execPrice == 0) = true := by simp [h0]
  have hmn : ¬ (execPrice == M.markPrice) = true := by simp [hm]
  have hDiffNat : (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat =
      absDiffNat execPrice.toNat M.markPrice.toNat := by
    unfold absDiffNat
    by_cases hgt : execPrice > M.markPrice
    · have hgtN : execPrice.toNat > M.markPrice.toNat := UInt64.lt_iff_toNat_lt.mp hgt
      simp only [hgt, hgtN, ↓reduceIte]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hgt)
    · have hleN : execPrice.toNat ≤ M.markPrice.toNat := by
        rw [← UInt64.le_iff_toNat_le]
        exact UInt64.not_lt.mp hgt
      have hneN : execPrice.toNat ≠ M.markPrice.toNat := fun e => hm (UInt64.toNat_inj.mp e)
      have hNotGt : ¬ (execPrice.toNat > M.markPrice.toNat) := by omega
      simp only [hgt, hNotGt, ↓reduceIte]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hClampStep : ∃ sC, (if clamp = true then do
        let imBps ← Market.get_imBps m
        let mmBps ← Market.get_mmBps m
        let maxSlip ← LeanSVM.Math.mulDiv64 M.markPrice (imBps - mmBps) BPS_DEN
        let diff := if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice
        SolanaM.require (decide (diff ≤ maxSlip)) PErr.execPriceClamp
      else pure ()) s = .ok () sC ∧ StackStep s sC 8 ∧ MemStackOr s sC (fun _ => False) ∧
      Market.read sC m = M ∧
      (∀ (K : SolanaM Unit) {t : SvmState}, K sC = .ok () t →
        (do if clamp = true then do
              let imBps ← Market.get_imBps m
              let mmBps ← Market.get_mmBps m
              let maxSlip ← LeanSVM.Math.mulDiv64 M.markPrice (imBps - mmBps) BPS_DEN
              let diff := if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice
              SolanaM.require (decide (diff ≤ maxSlip)) PErr.execPriceClamp
            K) s = .ok () t) := by
    by_cases hc : clamp = true
    · obtain ⟨hImMm, hSlipBnd, hDiffLe⟩ := hClamp hc h0 hm
      have hSub : (M.imBps - M.mmBps).toNat = M.imBps.toNat - M.mmBps.toNat :=
        UInt64.toNat_sub_of_le _ _ hImMm
      have hBnd' : floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 := by
        rw [hSub]
        rw [hSub] at hSlipBnd
        exact hSlipBnd
      obtain ⟨maxSlip, sC, hMul, hVal, _, hSt, hFr, _⟩ :=
        mulDiv64_succeeds_full M.markPrice (M.imBps - M.mmBps) BPS_DEN s (by decide) hBnd' (room.mono (by omega))
      have hMem : MemStackOr s sC (fun _ => False) := fun x hx => hFr x (fun h => hx (Or.inl h))
      have hReq : decide ((if execPrice > M.markPrice then execPrice - M.markPrice
          else M.markPrice - execPrice) ≤ maxSlip) = true := by
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hDiffNat, hVal, hSub]
        exact hDiffLe
      refine ⟨sC, ?_, hSt, hMem, (Market.read_eq_of_memStackOr fA.vm hMem fun _ _ h => h).trans cA0.rm, ?_⟩
      · simp only [hc, ↓reduceIte]
        exact bind_step (fieldRun Market.imBps cA.rm) (bind_step (fieldRun Market.mmBps cA.rm)
          (bind_step hMul (guard hReq)))
      · intro K t hK
        simp only [hc, ↓reduceIte]
        exact bind_step (fieldRun Market.imBps cA.rm) (bind_step (fieldRun Market.mmBps cA.rm)
          (bind_step hMul (bind_step (guard hReq) hK)))
    · refine ⟨s, ?_, StackStep.refl s 8, MemStackOr.refl s _, cA0.rm, ?_⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rfl
      · intro K t hK
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact hK
  obtain ⟨sC, -, hCst, hCmem, hCm, hCbind⟩ := hClampStep
  have hSprEq : ceilMulDiv qty.toNat
      (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat
      POS_SCALE.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
    unfold execSpreadNat
    have h0n' : execPrice.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have hmn' : execPrice.toNat ≠ M.markPrice.toNat := fun e => hm (UInt64.toNat_inj.mp e)
    simp only [h0n', hmn', or_self, ↓reduceIte, hDiffNat]
  have hSprBnd' : (qty.toNat *
      (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat +
      POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 := by
    change ceilMulDiv qty.toNat
      (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat
      POS_SCALE.toNat < 2 ^ 64
    rwa [hSprEq]
  have roomC : MathSpecs.StackRoom sC 8 := hCst.room_after (room.mono (by omega))
  obtain ⟨sprVal, sS, hSprRun, hSprVal, _, hSst, hSfr, _⟩ :=
    mulDiv64Ceil_succeeds_full qty
      (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice)
      POS_SCALE sC (by decide) hSprBnd' roomC
  have hSmem : MemStackOr sC sS (fun _ => False) := fun x hx => hSfr x (fun h => hx (Or.inl h))
  have hCumMem : MemStackOr s sS (fun _ => False) := hCmem.trans_same hSmem
  have hSpWord : sprVal = UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) :=
    UInt64.toNat_inj.mp (hSprVal.trans (by
      rw [← hSprEq]
      exact (Nat.mod_eq_of_lt (hSprEq ▸ hSprBound)).symm))
  have hSpNat : sprVal.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
    rw [hSpWord]
    exact UInt64.toNat_ofNat_of_lt hSprBound
  have cSA : Ctx s sS d m pA (legPtrAt pA slotA) D M HA LA := cA0.stackOnly fA hCumMem
  have cSB : Ctx s sS d m pB (legPtrAt pB slotB) D M HB LB := cB0.stackOnly fB hCumMem
  have cSA0 : Ctx sS sS d m pA (legPtrAt pA slotA) D M HA LA := ⟨cSA.rd, cSA.rm, cSA.rh, cSA.rl, MemStackOr.refl _ _⟩
  have cSB0 : Ctx sS sS d m pB (legPtrAt pB slotB) D M HB LB := ⟨cSB.rd, cSB.rm, cSB.rh, cSB.rl, MemStackOr.refl _ _⟩
  have hLegSA : ∀ j : UInt64, j.toNat < 8 → Leg.read sS (legPtrAt pA j) = Leg.read s (legPtrAt pA j) :=
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCumMem fun _ _ h => h
  have hLegSB : ∀ j : UInt64, j.toNat < 8 → Leg.read sS (legPtrAt pB j) = Leg.read s (legPtrAt pB j) :=
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCumMem fun _ _ h => h
  have hStepTot : StackStep s sS 16 := by
    have := hCst.trans hSst
    exact ⟨by
      have := this.1
      omega, this.2⟩
  by_cases hPosSp : sprVal > 0
  · by_cases hGt : execPrice > M.markPrice
    · have hPay : sprVal.toNat ≤ HA.capital.toNat := by
        rw [hSpNat]
        exact hPayA h0 hGt
      have hRecv : HB.capital.toNat + sprVal.toNat < 2 ^ 64 := by
        rw [hSpNat]
        exact hRecvB h0 hGt
      obtain ⟨s1, hs1, sp1, c1A⟩ := ctx_set_PortfolioHeader_capital fA cSA0 (HA.capital - sprVal)
      have c1B : Ctx s1 s1 d m pB (legPtrAt pB slotB) D M HB LB :=
        quad_transport_other_pfl qf hiB hiA c1A cSB0
      obtain ⟨_, s2, hs2, sp2, c2B⟩ := ctx_add_PortfolioHeader_capital fB c1B sprVal hRecv
      have hW01 : MemStackOr s s1 (Op17Wall d m pA (legPtrAt pA slotA)) :=
        (MemStackOr.weaken (fun _ h => h.elim) hCumMem).trans_same (op17_wall_of_ctx fA c1A)
      have hW12 : MemStackOr s1 s2 (Op17Wall d m pB (legPtrAt pB slotB)) := op17_wall_of_ctx fB c2B
      have hWall : MemStackOr s s2 (QuadWall d m pA pB) := by
        have hW1 : MemStackOr s s1 (QuadWall d m pA pB) :=
          MemStackOr.weaken (fun _ h => by
            rcases h with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
            · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hiA h)))) hW01
        have hW2 : MemStackOr s1 s2 (QuadWall d m pA pB) :=
          MemStackOr.weaken (fun _ h => by
            rcases h with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
            · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hiB h)))) hW12
        exact hW1.trans_same hW2
      have hStep2 : StackStep s s2 16 := by
        have h1 := hStepTot.1
        have h2 := hStepTot.2
        exact ⟨by
          rw [sp2, sp1]
          omega, by
          rw [sp2, sp1]
          omega⟩
      have c1A0 : Ctx s1 s1 d m pA (legPtrAt pA slotA) D M { HA with capital := HA.capital - sprVal } LA :=
        ⟨c1A.rd, c1A.rm, c1A.rh, c1A.rl, MemStackOr.refl _ _⟩
      have c2A : Ctx s2 s2 d m pA (legPtrAt pA slotA) D M { HA with capital := HA.capital - sprVal } LA :=
        quad_transport_other_pfl qf.swap hiA hiB c2B c1A0
      have hLA2 : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pA j) = Leg.read s (legPtrAt pA j) := by
        intro j hj
        by_cases e : j = slotA
        · subst e
          exact c2A.rl.trans cA.rl.symm
        · exact (foreign_leg qf.swap hiB hj hW12).trans
            ((Ctx.other_leg qf.pfL hiA hj (Ne.symm e) c1A).trans (hLegSA j hj))
      have hLB2 : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pB j) = Leg.read s (legPtrAt pB j) := by
        intro j hj
        by_cases e : j = slotB
        · subst e
          exact c2B.rl.trans cB.rl.symm
        · exact (Ctx.other_leg qf.pfS hiB hj (Ne.symm e) c2B).trans (foreign_leg qf hiA hj hW01)
      refine ⟨s2, ?_, hStep2, hWall, hLA2, hLB2, ?_, ?_⟩
      · unfold applyExecSpread
        refine (congrFun (ite_eq_right h0n) s).trans (bind_step (fieldRun Market.markPrice cA.rm) ?_)
        refine (congrFun (ite_eq_right hmn) s).trans (hCbind _ (bind_step hSprRun ?_))
        simp only [hPosSp, hGt, ↓reduceIte]
        refine bind_step (fieldRun PortfolioHeader.capital cSA.rh) ?_
        refine bind_step (guard (decide_eq_true (show HA.capital ≥ sprVal from UInt64.le_iff_toNat_le.mpr hPay))) ?_
        exact bind_step hs1 (bind_step hs2 rfl)
      · simp only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord]
        exact c2A
      · simp only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord]
        exact ⟨c2B.rd, c2B.rm, c2B.rh, c2B.rl, MemStackOr.refl _ _⟩
    · have hLt : execPrice < M.markPrice := by
        have := UInt64.not_lt.mp hGt
        exact UInt64.lt_iff_toNat_lt.mpr (by
          have hle := UInt64.le_iff_toNat_le.mp this
          have hne : execPrice.toNat ≠ M.markPrice.toNat := fun e => hm (UInt64.toNat_inj.mp e)
          omega)
      have hPay : sprVal.toNat ≤ HB.capital.toNat := by
        rw [hSpNat]
        exact hPayB h0 hLt
      have hRecv : HA.capital.toNat + sprVal.toNat < 2 ^ 64 := by
        rw [hSpNat]
        exact hRecvA h0 hLt
      obtain ⟨s1, hs1, sp1, c1B⟩ := ctx_set_PortfolioHeader_capital fB cSB0 (HB.capital - sprVal)
      have c1A : Ctx s1 s1 d m pA (legPtrAt pA slotA) D M HA LA :=
        quad_transport_other_pfl qf.swap hiA hiB c1B cSA0
      obtain ⟨_, s2, hs2, sp2, c2A⟩ := ctx_add_PortfolioHeader_capital fA c1A sprVal hRecv
      have hW01 : MemStackOr s s1 (Op17Wall d m pB (legPtrAt pB slotB)) :=
        (MemStackOr.weaken (fun _ h => h.elim) hCumMem).trans_same (op17_wall_of_ctx fB c1B)
      have hW12 : MemStackOr s1 s2 (Op17Wall d m pA (legPtrAt pA slotA)) := op17_wall_of_ctx fA c2A
      have hWall : MemStackOr s s2 (QuadWall d m pA pB) := by
        have hW1 : MemStackOr s s1 (QuadWall d m pA pB) :=
          MemStackOr.weaken (fun _ h => by
            rcases h with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
            · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hiB h)))) hW01
        have hW2 : MemStackOr s1 s2 (QuadWall d m pA pB) :=
          MemStackOr.weaken (fun _ h => by
            rcases h with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
            · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hiA h)))) hW12
        exact hW1.trans_same hW2
      have hStep2 : StackStep s s2 16 := by
        have h1 := hStepTot.1
        have h2 := hStepTot.2
        exact ⟨by
          rw [sp2, sp1]
          omega, by
          rw [sp2, sp1]
          omega⟩
      have c1B0 : Ctx s1 s1 d m pB (legPtrAt pB slotB) D M { HB with capital := HB.capital - sprVal } LB :=
        ⟨c1B.rd, c1B.rm, c1B.rh, c1B.rl, MemStackOr.refl _ _⟩
      have c2B : Ctx s2 s2 d m pB (legPtrAt pB slotB) D M { HB with capital := HB.capital - sprVal } LB :=
        quad_transport_other_pfl qf hiB hiA c2A c1B0
      have hLA2 : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pA j) = Leg.read s (legPtrAt pA j) := by
        intro j hj
        by_cases e : j = slotA
        · subst e
          exact c2A.rl.trans cA.rl.symm
        · exact (Ctx.other_leg qf.pfL hiA hj (Ne.symm e) c2A).trans (foreign_leg qf.swap hiB hj hW01)
      have hLB2 : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pB j) = Leg.read s (legPtrAt pB j) := by
        intro j hj
        by_cases e : j = slotB
        · subst e
          exact c2B.rl.trans cB.rl.symm
        · exact (foreign_leg qf hiA hj hW12).trans ((Ctx.other_leg qf.pfS hiB hj (Ne.symm e) c1B).trans (hLegSB j hj))
      refine ⟨s2, ?_, hStep2, hWall, hLA2, hLB2, ?_, ?_⟩
      · unfold applyExecSpread
        refine (congrFun (ite_eq_right h0n) s).trans (bind_step (fieldRun Market.markPrice cA.rm) ?_)
        refine (congrFun (ite_eq_right hmn) s).trans (hCbind _ (bind_step hSprRun ?_))
        simp only [hPosSp, hGt, ↓reduceIte]
        refine bind_step (fieldRun PortfolioHeader.capital cSB.rh) ?_
        refine bind_step (guard (decide_eq_true (show HB.capital ≥ sprVal from UInt64.le_iff_toNat_le.mpr hPay))) ?_
        exact bind_step hs1 (bind_step hs2 rfl)
      · simp only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord]
        exact ⟨c2A.rd, c2A.rm, c2A.rh, c2A.rl, MemStackOr.refl _ _⟩
      · simp only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord]
        exact c2B
  · have hsp0 : sprVal = 0 := UInt64.toNat_inj.mp (by
      have := UInt64.not_lt.mp hPosSp
      rw [UInt64.le_iff_toNat_le] at this
      exact Nat.eq_zero_of_le_zero this)
    have hWall : MemStackOr s sS (QuadWall d m pA pB) :=
      MemStackOr.weaken (fun _ h => h.elim) hCumMem
    refine ⟨sS, ?_, hStepTot, hWall, hLegSA, hLegSB, ?_, ?_⟩
    · unfold applyExecSpread
      refine (congrFun (ite_eq_right h0n) s).trans (bind_step (fieldRun Market.markPrice cA.rm) ?_)
      refine (congrFun (ite_eq_right hmn) s).trans (hCbind _ (bind_step hSprRun ?_))
      simp only [hPosSp, ↓reduceIte]
      rfl
    · simp only [h0, hm, or_self, ↓reduceIte, ← hSpWord, hsp0]
      split
      · exact ⟨cSA.rd, cSA.rm, by simpa using cSA.rh, cSA.rl, MemStackOr.refl _ _⟩
      · exact ⟨cSA.rd, cSA.rm, by simpa using cSA.rh, cSA.rl, MemStackOr.refl _ _⟩
    · simp only [h0, hm, or_self, ↓reduceIte, ← hSpWord, hsp0]
      split
      · exact ⟨cSB.rd, cSB.rm, by simpa using cSB.rh, cSB.rl, MemStackOr.refl _ _⟩
      · exact ⟨cSB.rd, cSB.rm, by simpa using cSB.rh, cSB.rl, MemStackOr.refl _ _⟩

/-- On a full close of a single-leg portfolio (`totalIm = 0`, all legs inactive or flat),
    `requirePortfolioIm` succeeds unconditionally as long as `capital + totalLockedMm < 2 ^ 64`,
    with ZERO `supplied` market check and ZERO pre-trade IM/minMm requirement! -/
theorem requirePortfolioIm_full_close_single_exists {d m p : Ptr} (_pf : PFrame d m p)
    {k : UInt64} (_hk : k.toNat < 8) (ctx cur : Ptr) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L)
    (hAll : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (hIm0 : H.totalIm = 0) (hFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    requirePortfolioIm p ctx cur s = .ok () s := by
  have hLoop := checkAllLegsLockedLoop_skip p ctx cur 0 s (fun j _ hj => hAll j hj)
  unfold requirePortfolioIm
  refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital c.rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm c.rh)
    (bind_step (checkedAdd64_succeeds _ _ s hFit)
    (bind_step (fieldRun PortfolioHeader.totalIm c.rh) (guard ?_)))))
  rw [hIm0]
  simp

/-- Honest, exact post-spread IM / solvency gate for the paying side of a `mode = 1`
    off-mark reduce-only trade (`execPrice > markP` → Short buyer `pS` pays,
    `execPrice < markP` → Long seller `pL` pays). Notice the receiving side has NO `ImGate`! -/
structure PayingImGate (d m p : Ptr) (slot : UInt64) (freshCtx curSlot : Ptr) (sAfterSpread : SvmState)
    (H' : PortfolioHeader) (L' : Leg) : Prop where
  otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
    (Leg.read sAfterSpread (legPtrAt p j)).active = 0 ∨
    (Leg.read sAfterSpread (legPtrAt p j)).side = SIDE_FLAT
  fitCap : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64
  coverOrFull : (L'.side = SIDE_FLAT ∧ H'.totalIm = 0) ∨
    (L'.active ≠ 0 ∧ L'.side ≠ SIDE_FLAT ∧ L'.lastRefreshSlot = curSlot ∧
      L'.bankruptMark = 0 ∧ L'.cachedMm.toNat ≤ L'.lockedMm.toNat ∧
      H'.totalIm.toNat ≤ H'.capital.toNat + H'.totalLockedMm.toNat ∧
      ∃ sup : SuppliedLiveLeg p (legPtrAt p slot) freshCtx curSlot sAfterSpread,
        L'.cachedIm.toNat = newMarginNat L' (Market.read sAfterSpread (AccountView.dataPtr sup.market))
          (Market.read sAfterSpread (AccountView.dataPtr sup.market)).imBps)

/-- Discharge `requirePortfolioIm` from `PayingImGate`. -/
theorem requirePortfolioIm_of_payingGate {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    (freshCtx curSlot : Ptr) {s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p (legPtrAt p slot) D M H L)
    (room : MathSpecs.StackRoom s 40) (hNz : freshCtx ≠ 0)
    (hGate : PayingImGate d m p slot freshCtx curSlot s H L) :
    ∃ t, requirePortfolioIm p freshCtx curSlot s = .ok () t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) := by
  rcases hGate.coverOrFull with ⟨hFlat, hIm0⟩ | ⟨hAct, hOpen, hStamp, hBk, hLock, hCover, sup, hImEq⟩
  · have hAll : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
      intro j hj
      by_cases e : j = slot
      · subst e
        exact Or.inr (c.rl ▸ hFlat)
      · exact hGate.otherFlat j hj e
    exact ⟨s, requirePortfolioIm_full_close_single_exists pf hi freshCtx curSlot c hAll hIm0 hGate.fitCap,
      StackStep.refl s 40, MemStackOr.refl s _⟩
  · obtain ⟨u, verify, step⟩ := verifyLegMktFresh_locked_exists sup room (by
      rw [c.rl]
      exact hImEq)
    have f := pf.leg hi
    have cu := c.stackOnly f step.2.1
    have same (j : UInt64) (hj : j.toNat < 8) : Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
      by_cases e : j = slot
      · subst e
        exact cu.rl.trans c.rl.symm
      · exact (Ctx.other_leg pf hi hj (Ne.symm e) cu).trans (Ctx.other_leg pf hi hj (Ne.symm e) c).symm
    have hLoop := checkAllLegsLockedLoop_single p freshCtx curSlot slot 0 hi s u (Nat.zero_le _) hNz
      (fun j _ hj ne => hGate.otherFlat j hj ne) same (c.rl ▸ hAct) (c.rl ▸ hOpen) (c.rl ▸ hStamp)
      (c.rl ▸ hBk) (c.rl ▸ hLock) verify
    refine ⟨u, ?_, step.1, step.2.1⟩
    unfold requirePortfolioIm
    refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital cu.rh)
      (bind_step (fieldRun PortfolioHeader.totalLockedMm cu.rh)
      (bind_step (checkedAdd64_succeeds _ _ u hGate.fitCap)
      (bind_step (fieldRun PortfolioHeader.totalIm cu.rh) (guard ?_)))))
    simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hGate.fitCap] using hCover

/-- Portfolio header after `settleAndRefreshLeg` on an already-settled leg (`entryK = kSide, posPnl = 0`). -/
def settledHdr (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  let nM := UInt64.ofNat (newMarginNat L M M.mmBps)
  let nI := UInt64.ofNat (newMarginNat L M M.imBps)
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `settleAndRefreshLeg` on an already-settled leg. -/
def settledLeg (H : PortfolioHeader) (L : Leg) (M : Market) (curSlot : UInt64) : Leg :=
  let nM := UInt64.ofNat (newMarginNat L M M.mmBps)
  let nI := UInt64.ofNat (newMarginNat L M M.imBps)
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
           postOracle := (if M.lastOracleSlot == curSlot then 1 else 0),
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

/-- Market after `bilateralReduceCore` with no ADL on both sides. -/
def reducedMkt (M : Market) (LL LS : Leg) (qty : UInt64) : Market :=
  debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty

/-- Portfolio header after `bilateralReduceCore` (`debitLegRaw`) on a leg `L`. -/
def reducedHdr (H : PortfolioHeader) (L : Leg) (M_after : Market) (qty : UInt64) : PortfolioHeader :=
  let L' := debitedLeg L qty
  let nM := UInt64.ofNat (newMarginNat L' M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat L' M_after M_after.imBps)
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `bilateralReduceCore` (`debitLegRaw`). -/
def reducedLeg (H : PortfolioHeader) (L : Leg) (M_after : Market) (qty curSlot : UInt64) : Leg :=
  let L' := debitedLeg L qty
  let nM := UInt64.ofNat (newMarginNat L' M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat L' M_after M_after.imBps)
  { L' with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
            postOracle := (if M_after.lastOracleSlot == curSlot then 1 else 0),
            lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

/-- `findLegLoop` depends only on the `active` and `marketId` bytes of `p`. -/
theorem findLegLoop_of_mem_agree {d m : Ptr} (pf : PFrame d m p) (mid idx : UInt64) {s t : SvmState}
    (hMem : ∀ x, inSpan p PflOff.size x → t.mem x = s.mem x)
    {r : UInt64} (h : findLegLoop p mid idx s = .ok r s) :
    findLegLoop p mid idx t = .ok r t := by
  induction idx using Core.Kernels.findLegLoop.induct p with
  | case1 idx hi =>
    rw [Core.Kernels.findLegLoop, dite_eq_left hi] at h ⊢
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    rfl
  | case2 idx hi ih =>
    rw [Core.Kernels.findLegLoop, dite_eq_right hi] at h ⊢
    have hlt : idx.toNat < 8 :=
      Nat.lt_of_not_le (fun hge => hi (UInt64.le_iff_toNat_le.mpr hge))
    have hLeg : Leg.read t (legPtrAt p idx) = Leg.read s (legPtrAt p idx) :=
      Leg.read_eq_of_mem_agree (pf.leg hlt).vl fun x hx =>
        (hMem x (legPtrAt_inSpan_pfl pf hlt hx)).symm
    have hAct : t.readU8 (legPtrAt p idx + Leg.activeOff) = s.readU8 (legPtrAt p idx + Leg.activeOff) :=
      congrArg Leg.active hLeg
    have hMid : t.readU64 (legPtrAt p idx + Leg.marketIdOff) = s.readU64 (legPtrAt p idx + Leg.marketIdOff) :=
      congrArg Leg.marketId hLeg
    have hGetActT : Leg.get_active (legPtrAt p idx) t = .ok (s.readU8 (legPtrAt p idx + Leg.activeOff)) t := by
      have hAct0 : t.readU8 (legPtrAt p idx) = s.readU8 (legPtrAt p idx) := by simpa [Leg.activeOff] using hAct
      unfold Leg.get_active loadU8 rawLoadU8
      simp [Leg.activeOff, hAct0]
    have hGetMidT : Leg.get_marketId (legPtrAt p idx) t = .ok (s.readU64 (legPtrAt p idx + Leg.marketIdOff)) t := by
      unfold Leg.get_marketId loadU64 rawLoadU64
      simp [hMid]
    obtain ⟨act, s1, hActS, h⟩ := (bind_ok_iff ..).mp h
    have hActEq : act = s.readU8 (legPtrAt p idx + Leg.activeOff) ∧ s1 = s := by
      unfold Leg.get_active loadU8 rawLoadU8 at hActS
      exact (pure_ok_iff ..).mp hActS
    obtain ⟨hAct1, hS1⟩ := hActEq
    rw [hAct1, hS1] at h
    refine bind_step hGetActT ?_
    by_cases hA : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · simp only [hA, ↓reduceIte] at h ⊢
      obtain ⟨lmid, s2, hMidS, h⟩ := (bind_ok_iff ..).mp h
      have hMidEq : lmid = s.readU64 (legPtrAt p idx + Leg.marketIdOff) ∧ s2 = s := by
        unfold Leg.get_marketId loadU64 rawLoadU64 at hMidS
        exact (pure_ok_iff ..).mp hMidS
      obtain ⟨hMid1, hS2⟩ := hMidEq
      rw [hMid1, hS2] at h
      refine bind_step hGetMidT ?_
      by_cases hM : (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true
      · simp only [hM, ↓reduceIte] at h ⊢
        obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
        rfl
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

/-- `settleAndRefreshLeg` forward existence on a settled open leg (`entryK = kSide, posPnl = 0`)
    for ANY market status (`STATUS_ACTIVE` or `STATUS_WINDDOWN`). -/
theorem settleAndRefreshLeg_settled_anyStatus {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40)
    (side : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (raw : 0 < L.rawBasis.toNat)
    (entry : L.entryK = kSideOf L M) (pnl : L.posPnl = 0) (fits : SyncFits L M H) :
    ∃ t : SvmState, ∃ nM nI : UInt64, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      StackStep s t 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M (settledHdr H L M) (settledLeg H L M curSlot) := by
  have openSide : L.side ≠ SIDE_FLAT := by
    rcases side with h | h
    · simp [h, SIDE_LONG, SIDE_FLAT]
    · simp [h, SIDE_SHORT, SIDE_FLAT]
  have f := pf.leg hi
  obtain ⟨a, putEntry, spa, ca⟩ := ctx_set_Leg_entryK f c L.entryK
  have ca' : Ctx s0 a d m p (legPtrAt p i) D M H L := by simpa using ca
  obtain ⟨b, putPnl, spb, cb⟩ := ctx_set_Leg_posPnl f ca' L.posPnl
  have cb' : Ctx s0 b d m p (legPtrAt p i) D M H L := by simpa using cb
  have roomB := room.of_sp_eq (spb.trans spa)
  obtain ⟨t, nM, nI, sync, spt, mm, im, ct, _⟩ :=
    syncLegMargins_act_exists pf hi curSlot cb' roomB openSide raw fits
  have hNM_w : UInt64.ofNat (newMarginNat L M M.mmBps) = nM :=
    UInt64.toNat_inj.mp (by rw [← mm, UInt64.ofNat_toNat])
  have hNI_w : UInt64.ofNat (newMarginNat L M M.imBps) = nI :=
    UInt64.toNat_inj.mp (by rw [← im, UInt64.ofNat_toNat])
  have hStep : StackStep s t 40 := by
    have h1 := spt.1
    have h2 := spt.2
    unfold StackStep
    rw [← spa, ← spb]
    exact ⟨h1, h2⟩
  refine ⟨t, nM, nI, ?_, hStep, mm, im, ?_⟩
  · unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro openSide raw)]
    have k := TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
      M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
    have ke : (if L.side = SIDE_LONG then M.kLong else M.kShort) = L.entryK := by
      simpa [TypedGeneralLiveness.kSideOf] using entry.symm
    rw [ke] at k
    refine bind_step k (bind_step (fieldRun Leg.entryK c.rl) ?_)
    simp only [UInt64.lt_irrefl, ↓reduceIte]
    refine bind_step putEntry ?_
    rw [pnl] at putPnl ⊢
    exact bind_step (rfl : realizeWinnerPnl d m p 0 a = .ok 0 a)
      (bind_step putPnl (bind_step sync rfl))
  · unfold settledHdr settledLeg
    rw [hNM_w, hNI_w]
    exact ct

theorem wspan_capital_pfl {p x : Ptr} (v : SpanValid p PflOff.size)
    (h : SymExec.WSpan (p + PortfolioHeader.capitalOff) 8 x) : inSpan p PflOff.size x :=
  (SymExec.WSpan.iff_inSpan (len := PflOff.size) (by
    have := v.2
    omega)).mp ((SymExec.WSpan.of_shift h).mono (by decide))

theorem applyExecSpread_belowSp {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {qty execPrice : UInt64}
    {clamp : Bool} {s t : SvmState} (room : StackRoom s 16)
    (run : applyExecSpread m pA pB qty execPrice clamp s = .ok () t) :
    AccountFrameAuto.StepFrame (QuadWall d m pA pB) 16 s t := by
  have vm := qf.pfL.vm
  have vA := qf.pfL.vp
  have vB := qf.pfS.vp
  unfold applyExecSpread at run
  svm_symexec +split run using []
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  all_goals intro x hx
  all_goals first
    | exact Or.inr (Or.inr (Or.inl (wspan_capital_pfl vA hx)))
    | exact Or.inr (Or.inr (Or.inr (wspan_capital_pfl vB hx)))


theorem wspan_off {p x c sz : Ptr} (v : SpanValid p sz) (hc : c.toNat + 8 ≤ sz.toNat)
    (h : SymExec.WSpan (p + c) 8 x) : inSpan p sz x :=
  (SymExec.WSpan.iff_inSpan (len := sz) (by
    have := v.2
    omega)).mp ((SymExec.WSpan.of_shift h).mono hc)

theorem debitLegRaw_belowSp {d m p : Ptr} (pf : PFrame d m p) {i raw cur : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (room : StackRoom s 40)
    (run : debitLegRaw m p i raw cur s = .ok () t) :
    SymExec.SymFrame (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) s t ∧ StackStep s t 40 :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp
    (Percolator.Verify.TypedKernelInvPfl.rawLeg_frame (side := none) pf hi room run)


theorem bilateralReduceCore_belowSp {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS qty redL redS curSlot : UInt64} {req : Bool} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    {s t : SvmState} (room : StackRoom s 112)
    (run : bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot req s = .ok () t) :
    AccountFrameAuto.StepFrame (QuadWall d m pL pS) 112 s t := by
  have vm := qf.pfL.vm
  have vA := qf.pfL.vp
  have vB := qf.pfS.vp
  unfold bilateralReduceCore at run
  have pfL := qf.pfL
  have pfS := qf.pfS
  svm_symexec +split run using [deriveAdl_frame, Percolator.Verify.TypedKernelInvPfl.closeCap_frame,
    debitLegRaw_belowSp]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  all_goals first
    | exact fun x hx => Or.inr (Or.inl (wspan_off vm (by decide) hx))
    | exact fun x hx => Or.inr (Or.inl hx)
    | exact fun x hx => Or.inr (Or.inr (Or.inl hx))
    | exact fun x hx => Or.inr (Or.inr (Or.inr hx))


theorem getClockSlot_belowSp {s t : SvmState} {r : UInt64} (room : StackRoom s 41)
    (run : LeanSVM.getClockSlot s = .ok r t) :
    HandlerAuto.MemBelowSpOr s t (fun _ => False) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have := room.1
    rw [u64_sub_toNat_noWrap (by
      rw [h40]
      omega), h40]
  have hNe : s.stackSp - 40 ≠ 0 := by
    intro h
    rw [h] at hSub
    have := room.1
    simp only [UInt64.toNat_zero] at hSub
    omega
  have hRoom := room.1
  obtain ⟨-, hsp, hmem⟩ := getClockSlot_ok_spec r s t (by omega) hNe run
  refine ⟨fun x hx => hmem x fun hIn => hx (Or.inl ?_), by
    rw [hsp, hSub]
    omega⟩
  have := hIn.2
  rw [hSub] at this
  have := room.1
  omega

theorem wall_of_triL {d m pL pS x : Ptr} (h : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem wall_of_triS {d m pL pS x : Ptr} (h : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pS PflOff.size x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem wall_swap {d m pL pS x : Ptr} (h : QuadWall d m pS pL x) : QuadWall d m pL pS x := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))


/-- All inputs for compiled `Core.Kernels.tradeCore` (`reqMode = 1`) or
    `Core.Kernels.tradeNettedCore` (`reqMode = 4` reducing) at an off-mark execution price. -/
structure OffMarkHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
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
  otherFlatL : execPrice ≠ 0 → execPrice < M.markPrice →
    ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      (Leg.read s (legPtrAt pL j)).active = 0 ∨ (Leg.read s (legPtrAt pL j)).side = SIDE_FLAT
  otherFlatS : execPrice ≠ 0 → execPrice > M.markPrice →
    ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      (Leg.read s (legPtrAt pS j)).active = 0 ∨ (Leg.read s (legPtrAt pS j)).side = SIDE_FLAT
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  singleImL : execPrice ≠ 0 → execPrice < M.markPrice → LL.rawBasis = qty → HL.totalIm ≤ LL.cachedIm
  singleImS : execPrice ≠ 0 → execPrice > M.markPrice → LS.rawBasis = qty → HS.totalIm ≤ LS.cachedIm
  fitCapFullL : execPrice ≠ 0 → execPrice < M.markPrice → LL.rawBasis = qty →
    let HL' := reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty
    (HL'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) +
      HL'.totalLockedMm.toNat < 2 ^ 64
  fitCapFullS : execPrice ≠ 0 → execPrice > M.markPrice → LS.rawBasis = qty →
    let HS' := reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty
    (HS'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) +
      HS'.totalLockedMm.toNat < 2 ^ 64
  partialGateL : execPrice ≠ 0 → execPrice < M.markPrice → qty < LL.rawBasis →
    let HL' := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    let LL' := reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot
    LL'.cachedMm.toNat ≤ LL'.lockedMm.toNat ∧
    HL'.capital.toNat + HL'.totalLockedMm.toNat < 2 ^ 64 ∧
    HL'.totalIm.toNat ≤ HL'.capital.toNat + HL'.totalLockedMm.toNat ∧
    ∀ t : SvmState, HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = HL' → Leg.read t (legPtrAt pL slotL) = LL' →
      Market.read t m = reducedMkt M LL LS qty →
      ∃ sup : SuppliedLiveLeg pL (legPtrAt pL slotL) freshCtx s.slot t,
        LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps
  partialGateS : execPrice ≠ 0 → execPrice > M.markPrice → qty < LS.rawBasis →
    let HS' := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    let LS' := reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot
    LS'.cachedMm.toNat ≤ LS'.lockedMm.toNat ∧
    HS'.capital.toNat + HS'.totalLockedMm.toNat < 2 ^ 64 ∧
    HS'.totalIm.toNat ≤ HS'.capital.toNat + HS'.totalLockedMm.toNat ∧
    ∀ t : SvmState, HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = HS' → Leg.read t (legPtrAt pS slotS) = LS' →
      Market.read t m = reducedMkt M LL LS qty →
      ∃ sup : SuppliedLiveLeg pS (legPtrAt pS slotS) freshCtx s.slot t,
        LS'.cachedIm.toNat = newMarginNat LS' (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps

/-- Inputs specialized to compiled `Core.Kernels.tradeCore` (`mode = 1`). -/
abbrev Mode1OffMarkHyps (d m pL pS args : Ptr) (s : SvmState) :=
  OffMarkHyps 256 1 d m pL pS args s

/-- Inputs specialized to reducing `Core.Kernels.tradeNettedCore` (`mode = 4`),
    where `pSeller` holds the Long leg and `pBuyer` holds the Short leg. -/
abbrev NettedOffMarkHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  OffMarkHyps 296 4 d m pSeller pBuyer args s

/-- Constructive forward existence on compiled `Core.Kernels.tradeCore` (`mode = 1`) at ANY off-mark
    execution price `execPrice`:
    - Admits the receiving side (`pL` when `execPrice ≥ markP`, `pS` when `execPrice ≤ markP`) with ZERO
      `requirePortfolioIm` check (even when under-IM or below `minMm`!).
    - Admits the paying side even when pre-trade under-IM and below `minMm` on a full close
      (`capital + lockedMm ≥ spread`), and under `partialGate` on a partial close. -/
theorem tradeCore_mode1_offMark_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : Mode1OffMarkHyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) := by
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  have hMd := H.modeRead rfl
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    · simp [h]
    · simp [h]
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s (H.room.mono (by omega)) H.align
  subst hrClk
  have hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk := by
    unfold LeanSVM.getClockSlot at hClkExec
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkExec.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0] using next)))
  have hCkMem : MemStackOr s sCk (fun _ => False) := hClkExec.mem
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hCkStep : StackStep s sCk 40 := by
    unfold StackStep
    have hSubCk : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        have := H.room.1
        rw [h40]
        omega))
    rw [spCk, hSubCk]
    omega
  have roomCk : MathSpecs.StackRoom sCk 216 := hCkStep.room_after (H.room.mono (by omega))
  have hFindL_ck : findLegLoop pL H.M.marketId 0 sCk = .ok H.slotL sCk :=
    findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
      hCkMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findL
  have hFindS_ck : findLegLoop pS H.M.marketId 0 sCk = .ok H.slotS sCk :=
    findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
      hCkMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findS
  have cLCk : Ctx s sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL := H.cL.stackOnly fL hCkMem
  have cSCk : Ctx s sCk d m pS (legPtrAt pS H.slotS) H.D H.M H.HS H.LS := H.cS.stackOnly fS hCkMem
  have cLCk0 : Ctx sCk sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL :=
    ⟨cLCk.rd, cLCk.rm, cLCk.rh, cLCk.rl, MemStackOr.refl _ _⟩
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leL)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leS)
  obtain ⟨s2, nML0, nIL0, hSetL, spSetL, _, _, c2L⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfL H.hiL s.slot false cLCk0 (roomCk.mono (by omega))
      (Or.inl H.sideL) hRawL H.entryL H.pnlL H.fitsSettleL
  have c2S : Ctx s2 s2 d m pS (legPtrAt pS H.slotS) H.D H.M H.HS H.LS :=
    quad_transport_other_pfl qf H.hiS H.hiL c2L ⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩
  have room2 : MathSpecs.StackRoom s2 176 := spSetL.room_after (roomCk.mono (by omega))
  obtain ⟨s3, nMS0, nIS0, hSetS, spSetS, _, _, c3S⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfS H.hiS s.slot false c2S (room2.mono (by omega))
      (Or.inr H.sideS) hRawS H.entryS H.pnlS H.fitsSettleS
  have c2L0 : Ctx s2 s2 d m pL (legPtrAt pL H.slotL) H.D H.M
      (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) :=
    ⟨c2L.rd, c2L.rm, c2L.rh, c2L.rl, MemStackOr.refl _ _⟩
  have c3L : Ctx s3 s3 d m pL (legPtrAt pL H.slotL) H.D H.M
      (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) :=
    quad_transport_other_pfl qf.swap H.hiL H.hiS c3S c2L0
  have hWck2_op := op17_wall_of_ctx fL c2L
  have hW23_op := op17_wall_of_ctx fS c3S
  have hW12 : MemStackOr s s2 (QuadWall d m pL pS) :=
    (MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (MemStackOr.weaken (fun _ h => by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
        · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL H.hiL h)))) hWck2_op)
  have hW23 : MemStackOr s2 s3 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
      · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS H.hiS h)))) hW23_op
  have hW03 : MemStackOr s s3 (QuadWall d m pL pS) := hW12.trans_same hW23
  have room3 : MathSpecs.StackRoom s3 136 := spSetS.room_after (room2.mono (by omega))
  have hCapL : sideCapAndRedU64 H.M.oiLong H.M.rawBasisLong (settledLeg H.HL H.LL H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := by
    rw [← H.noAdlL]
    exact sideCapAndRedU64_noAdl_ok H.M.oiLong H.LL.rawBasis H.qty s3 H.qtyPos H.leL H.mktL
  have hCapS : sideCapAndRedU64 H.M.oiShort H.M.rawBasisShort (settledLeg H.HS H.LS H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := by
    rw [← H.noAdlS]
    exact sideCapAndRedU64_noAdl_ok H.M.oiShort H.LS.rawBasis H.qty s3 H.qtyPos H.leS H.mktS
  have hRL_eq : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.LL.rawBasis := rfl
  have hRS_eq : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.LS.rawBasis := rfl
  have hCntL' : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.qty → 1 ≤ H.M.activeLegs.toNat := H.cntL
  have hCntS' : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.qty →
      1 ≤ (debitedMkt H.M (settledLeg H.HL H.LL H.M s.slot) H.qty).activeLegs.toNat := by
    intro hEq
    have := H.cntS hEq
    simpa only [debitedMkt, hRL_eq] using this
  have hSideNeL : (settledLeg H.HL H.LL H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideL, SIDE_LONG, SIDE_FLAT]
  have hSideNeS : (settledLeg H.HS H.LS H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideS, SIDE_SHORT, SIDE_FLAT]
  have c3S0 : Ctx s3 s3 d m pS (legPtrAt pS H.slotS) H.D H.M
      (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) :=
    ⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩
  obtain ⟨s4, hBilat, spBilat, hW34, hBilL, hBilS, c4L, c4S⟩ :=
    bilateralReduceCore_noAdl_exists qf H.hiL H.hiS H.qty s.slot c3L c3S0 (room3.mono (by omega))
      hSideNeL hSideNeS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
      hCntL' hCntS' H.fullMmL H.fullImL H.fullMmS H.fullImS H.fitsRedL H.fitsRedS
  have hW04 : MemStackOr s s4 (QuadWall d m pL pS) := hW03.trans_same hW34
  have room4 : MathSpecs.StackRoom s4 56 := spBilat.room_after (room3.mono (by omega))
  have hM3_eq : debitedMkt (debitedMkt (baseRedMkt H.M H.qty)
      (settledLeg H.HL H.LL H.M s.slot) H.qty) (settledLeg H.HS H.LS H.M s.slot) H.qty =
      reducedMkt H.M H.LL H.LS H.qty := by
    simp only [reducedMkt, debitedMkt, hRL_eq, hRS_eq]
  have hM3_mark : (reducedMkt H.M H.LL H.LS H.qty).markPrice = H.M.markPrice := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM3_im : (reducedMkt H.M H.LL H.LS H.qty).imBps = H.M.imBps := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM3_mm : (reducedMkt H.M H.LL H.LS H.qty).mmBps = H.M.mmBps := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM3_or : (reducedMkt H.M H.LL H.LS H.qty).lastOracleSlot = H.M.lastOracleSlot := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM2_nm (bps : UInt64) : newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
      (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty) bps =
      newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty) (reducedMkt H.M H.LL H.LS H.qty) bps := by
    have h1 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).oiLong =
        (reducedMkt H.M H.LL H.LS H.qty).oiLong := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h2 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).oiShort =
        (reducedMkt H.M H.LL H.LS H.qty).oiShort := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h3 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).rawBasisLong =
        (reducedMkt H.M H.LL H.LS H.qty).rawBasisLong := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h4 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).rawBasisShort =
        (reducedMkt H.M H.LL H.LS H.qty).rawBasisShort := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h5 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).markPrice =
        (reducedMkt H.M H.LL H.LS H.qty).markPrice := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h6 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).minMm =
        (reducedMkt H.M H.LL H.LS H.qty).minMm := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    unfold newMarginNat effNat marginAdlFloorNat adlDustNat
    simp only [h1, h2, h3, h4, h5, h6]
  have c4L' : Ctx s4 s4 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
    refine ⟨c4L.rd, c4L.rm.trans hM3_eq, ?_, ?_, MemStackOr.refl _ _⟩
    · refine c4L.rh.trans ?_
      simp [reducedHdr, hM3_mm, hM3_im, hM2_nm]
    · refine c4L.rl.trans ?_
      simp [reducedLeg, hM3_mm, hM3_im, hM2_nm, hM3_or]
  have c4S' : Ctx s4 s4 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
    refine ⟨c4S.rd, c4S.rm.trans hM3_eq, ?_, ?_, MemStackOr.refl _ _⟩
    · refine c4S.rh.trans ?_
      simp [reducedHdr, hM3_eq, hM3_mm, hM3_im]
    · refine c4S.rl.trans ?_
      simp [reducedLeg, hM3_eq, hM3_mm, hM3_im, hM3_or]
  have hClamp' : (H.allowWide == 0) = true → H.execPrice ≠ 0 →
      H.execPrice ≠ (reducedMkt H.M H.LL H.LS H.qty).markPrice →
      (reducedMkt H.M H.LL H.LS H.qty).mmBps ≤ (reducedMkt H.M H.LL H.LS H.qty).imBps ∧
      floorMulDiv (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
        ((reducedMkt H.M H.LL H.LS H.qty).imBps - (reducedMkt H.M H.LL H.LS H.qty).mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat ≤
        coreMaxSlipNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
          (reducedMkt H.M H.LL H.LS H.qty).imBps.toNat (reducedMkt H.M H.LL H.LS H.qty).mmBps.toNat := by
    intro hA h0 hNe
    rw [hM3_mark] at hNe
    rw [hM3_mark, hM3_im, hM3_mm]
    exact H.clampOk (beq_iff_eq.mp hA) h0 hNe
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S, c5L⟩ :=
    applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S' c4L'
      (room4.mono (by omega)) hClamp' (hM3_mark ▸ H.sprBound)
      (fun h0 hgt => by
        rw [hM3_mark] at *
        exact H.payS h0 hgt)
      (fun h0 hgt => by
        rw [hM3_mark] at *
        exact H.recvL h0 hgt)
      (fun h0 hlt => by
        rw [hM3_mark] at *
        exact H.payL h0 hlt)
      (fun h0 hlt => by
        rw [hM3_mark] at *
        exact H.recvS h0 hlt)
  have hW05 : MemStackOr s s5 (QuadWall d m pL pS) :=
    hW04.trans_same (MemStackOr.weaken (fun _ h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))) hW45)
  have hB05 : HandlerAuto.MemBelowSpOr s s5 (QuadWall d m pL pS) := by
    have bClk := getClockSlot_belowSp (H.room.mono (by omega)) hClkExec.run
    have bL := settleAndRefreshLeg_belowSp qf.pfL H.hiL (roomCk.mono (by omega)) hSetL
    have bS := settleAndRefreshLeg_belowSp qf.pfS H.hiS (room2.mono (by omega)) hSetS
    have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3.mono (by omega)) hBilat
    have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
    exact ((((Below.weaken (fun _ h => h.elim) ⟨bClk.1, bClk.2⟩).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bL.1, bL.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩) |>.1
  have hOtherL5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
      Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := by
    intro j hj hneJ
    have h01 := Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h
    have h12 := Ctx.other_leg qf.pfL H.hiL hj hneJ.symm c2L
    have h23 := foreign_leg qf.swap H.hiS hj hW23_op
    exact (hSprL j hj).trans ((hBilL j hj hneJ).trans (h23.trans (h12.trans h01)))
  have hOtherS5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
      Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := by
    intro j hj hneJ
    have h01 := Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h
    have h12 := foreign_leg qf H.hiL hj hWck2_op
    have h23 := Ctx.other_leg qf.pfS H.hiS hj hneJ.symm c3S
    exact (hSprS j hj).trans ((hBilS j hj hneJ).trans (h23.trans (h12.trans h01)))
  have room5 : MathSpecs.StackRoom s5 40 := spSpr.room_after (room4.mono (by omega))
  have hImStep : ∃ s6, (if (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true then
        if H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice then requirePortfolioIm pS H.freshCtx s.slot
        else requirePortfolioIm pL H.freshCtx s.slot
      else pure ()) s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) ∧
      Market.read s6 m = reducedMkt H.M H.LL H.LS H.qty ∧
      Leg.read s6 (legPtrAt pL H.slotL) =
        reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot ∧
      Leg.read s6 (legPtrAt pS H.slotS) =
        reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot := by
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      have h0 : H.execPrice ≠ 0 := bne_iff_ne.mp h0b
      have hne : H.execPrice ≠ H.M.markPrice := hM3_mark ▸ bne_iff_ne.mp hmb
      have hNz : H.freshCtx ≠ 0 := H.freshNz h0 hne
      simp only [hOff, ↓reduceIte]
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      · simp only [hGt, ↓reduceIte]
        have hGt' : H.execPrice > H.M.markPrice := hM3_mark ▸ hGt
        have hCondFalse : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
        have c5S_0 := c5S
        rw [hM3_mark] at c5S_0
        have c5S' : Ctx s5 s5 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
            { reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty with
              capital := (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
            (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
              (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
          simpa only [hCondFalse, hGt', ↓reduceIte] using c5S_0
        have hS_other : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
            (Leg.read s5 (legPtrAt pS j)).active = 0 ∨ (Leg.read s5 (legPtrAt pS j)).side = SIDE_FLAT := by
          intro j hj hneJ
          rw [hOtherS5 j hj hneJ]
          exact H.otherFlatS h0 hGt' j hj hneJ
        have hGateS : PayingImGate d m pS H.slotS H.freshCtx s.slot s5
            { reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty with
              capital := (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
            (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
              (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
          refine ⟨hS_other, ?_, ?_⟩
          · by_cases hFull : H.qty = H.LS.rawBasis
            · have hEqS : H.LS.rawBasis = H.qty := hFull.symm
              have hPay := H.payS h0 hGt'
              have hSprNat : (UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat
                  H.M.markPrice.toNat)).toNat =
                  execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat :=
                UInt64.toNat_ofNat_of_lt H.sprBound
              have hSub : ((reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                  UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat)).toNat =
                  (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital.toNat -
                  execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat := by
                have hLePay : UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) ≤
                    (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                      (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital :=
                  UInt64.le_iff_toNat_le.mpr (by
                    rw [hSprNat]
                    exact hPay)
                rw [UInt64.toNat_sub_of_le _ _ hLePay, hSprNat]
              dsimp only
              rw [hSub]
              exact H.fitCapFullS h0 hGt' hEqS
            · have hPart : H.qty < H.LS.rawBasis := by
                have hneQ : H.qty.toNat ≠ H.LS.rawBasis.toNat := fun e => hFull (UInt64.toNat_inj.mp e)
                exact UInt64.lt_iff_toNat_lt.mpr (by
                  have := UInt64.le_iff_toNat_le.mp H.leS
                  omega)
              exact (H.partialGateS h0 hGt' hPart).2.1
          · by_cases hFull : H.qty = H.LS.rawBasis
            · left
              have hEqS : H.LS.rawBasis = H.qty := hFull.symm
              refine ⟨?_, ?_⟩
              · simp [reducedLeg, debitedLeg, settledLeg, hEqS]
              · have hImLe := H.singleImS h0 hGt' hEqS
                have hImSettled : (settledHdr H.HS H.LS H.M).totalIm = (settledLeg H.HS H.LS H.M s.slot).cachedIm := by
                  unfold settledHdr settledLeg
                  have hSub0 : (if H.HS.totalIm ≥ H.LS.cachedIm then H.HS.totalIm - H.LS.cachedIm else 0) = 0 := by
                    split
                    · exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
                        rw [UInt64.toNat_sub_of_le _ _ ‹_›]
                        have := UInt64.le_iff_toNat_le.mp hImLe
                        omega)) UInt64.zero_le
                    · rfl
                  simp [hSub0]
                have hNm0 : newMarginNat (debitedLeg (settledLeg H.HS H.LS H.M s.slot) H.qty)
                    (reducedMkt H.M H.LL H.LS H.qty) (reducedMkt H.M H.LL H.LS H.qty).imBps = 0 := by
                  simp [debitedLeg, settledLeg, hEqS, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
                simp [reducedHdr, hImSettled, hNm0]
            · right
              have hPart : H.qty < H.LS.rawBasis := by
                have hneQ : H.qty.toNat ≠ H.LS.rawBasis.toNat := fun e => hFull (UInt64.toNat_inj.mp e)
                exact UInt64.lt_iff_toNat_lt.mpr (by
                  have := UInt64.le_iff_toNat_le.mp H.leS
                  omega)
              have hNeS : H.LS.rawBasis ≠ H.qty := fun e => hFull e.symm
              have hPG := H.partialGateS h0 hGt' hPart
              have hActS' : (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).active ≠ 0 := by
                simpa [reducedLeg, debitedLeg, settledLeg, ite_eq_right hNeS] using H.actS
              have hOpenS' : (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).side ≠ SIDE_FLAT := by
                simp [reducedLeg, debitedLeg, settledLeg, ite_eq_right hNeS, H.sideS, SIDE_SHORT, SIDE_FLAT]
              have hStampS' : (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).lastRefreshSlot = s.slot := rfl
              have hBkS' : (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).bankruptMark = 0 := rfl
              refine ⟨hActS', hOpenS', hStampS', hBkS', hPG.1, hPG.2.2.1,
                hPG.2.2.2 s5 hB05 c5S'.rh c5S'.rl c5S'.rm⟩
        obtain ⟨s6, hReqIm, -, hM6⟩ :=
          requirePortfolioIm_of_payingGate qf.pfS H.hiS H.freshCtx s.slot c5S' room5 hNz hGateS
        exact ⟨s6, hReqIm, hM6,
          (Market.read_eq_of_memStackOr fS.vm hM6 fun _ _ h => h).trans c5S.rm,
          (Leg.read_eq_of_memStackOr fL.vl hM6 fun _ _ h => h).trans c5L.rl,
          (Leg.read_eq_of_memStackOr fS.vl hM6 fun _ _ h => h).trans c5S.rl⟩
      · have hLt' : H.execPrice < H.M.markPrice := by
          have := UInt64.not_lt.mp hGt
          rw [hM3_mark] at this
          have := UInt64.le_iff_toNat_le.mp this
          have hneN : H.execPrice.toNat ≠ H.M.markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        simp only [hGt, ↓reduceIte]
        have hNotGt' : ¬ H.execPrice > H.M.markPrice := by
          rw [← hM3_mark]
          exact hGt
        have hCondFalse : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
        have c5L_0 := c5L
        rw [hM3_mark] at c5L_0
        have c5L' : Ctx s5 s5 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
            { reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty with
              capital := (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
            (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
              (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
          simpa only [hCondFalse, hNotGt', ↓reduceIte] using c5L_0
        have hL_other : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
            (Leg.read s5 (legPtrAt pL j)).active = 0 ∨ (Leg.read s5 (legPtrAt pL j)).side = SIDE_FLAT := by
          intro j hj hneJ
          rw [hOtherL5 j hj hneJ]
          exact H.otherFlatL h0 hLt' j hj hneJ
        have hGateL : PayingImGate d m pL H.slotL H.freshCtx s.slot s5
            { reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty with
              capital := (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
            (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
              (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
          refine ⟨hL_other, ?_, ?_⟩
          · by_cases hFull : H.qty = H.LL.rawBasis
            · have hEqL : H.LL.rawBasis = H.qty := hFull.symm
              have hPay := H.payL h0 hLt'
              have hSprNat : (UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat
                  H.M.markPrice.toNat)).toNat =
                  execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat :=
                UInt64.toNat_ofNat_of_lt H.sprBound
              have hSub : ((reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                  UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat)).toNat =
                  (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital.toNat -
                  execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat := by
                have hLePay : UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) ≤
                    (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                      (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital :=
                  UInt64.le_iff_toNat_le.mpr (by
                    rw [hSprNat]
                    exact hPay)
                rw [UInt64.toNat_sub_of_le _ _ hLePay, hSprNat]
              dsimp only
              rw [hSub]
              exact H.fitCapFullL h0 hLt' hEqL
            · have hPart : H.qty < H.LL.rawBasis := by
                have hneQ : H.qty.toNat ≠ H.LL.rawBasis.toNat := fun e => hFull (UInt64.toNat_inj.mp e)
                exact UInt64.lt_iff_toNat_lt.mpr (by
                  have := UInt64.le_iff_toNat_le.mp H.leL
                  omega)
              exact (H.partialGateL h0 hLt' hPart).2.1
          · by_cases hFull : H.qty = H.LL.rawBasis
            · left
              have hEqL : H.LL.rawBasis = H.qty := hFull.symm
              refine ⟨?_, ?_⟩
              · simp [reducedLeg, debitedLeg, settledLeg, hEqL]
              · have hImLe := H.singleImL h0 hLt' hEqL
                have hImSettled : (settledHdr H.HL H.LL H.M).totalIm = (settledLeg H.HL H.LL H.M s.slot).cachedIm := by
                  unfold settledHdr settledLeg
                  have hSub0 : (if H.HL.totalIm ≥ H.LL.cachedIm then H.HL.totalIm - H.LL.cachedIm else 0) = 0 := by
                    split
                    · exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
                        rw [UInt64.toNat_sub_of_le _ _ ‹_›]
                        have := UInt64.le_iff_toNat_le.mp hImLe
                        omega)) UInt64.zero_le
                    · rfl
                  simp [hSub0]
                have hNm0 : newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
                    (reducedMkt H.M H.LL H.LS H.qty) (reducedMkt H.M H.LL H.LS H.qty).imBps = 0 := by
                  simp [debitedLeg, settledLeg, hEqL, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
                simp [reducedHdr, hImSettled, hNm0]
            · right
              have hPart : H.qty < H.LL.rawBasis := by
                have hneQ : H.qty.toNat ≠ H.LL.rawBasis.toNat := fun e => hFull (UInt64.toNat_inj.mp e)
                exact UInt64.lt_iff_toNat_lt.mpr (by
                  have := UInt64.le_iff_toNat_le.mp H.leL
                  omega)
              have hNeL : H.LL.rawBasis ≠ H.qty := fun e => hFull e.symm
              have hPG := H.partialGateL h0 hLt' hPart
              have hActL' : (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).active ≠ 0 := by
                simpa [reducedLeg, debitedLeg, settledLeg, ite_eq_right hNeL] using H.actL
              have hOpenL' : (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).side ≠ SIDE_FLAT := by
                simp [reducedLeg, debitedLeg, settledLeg, ite_eq_right hNeL, H.sideL, SIDE_LONG, SIDE_FLAT]
              have hStampL' : (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).lastRefreshSlot = s.slot := rfl
              have hBkL' : (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                  (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot).bankruptMark = 0 := rfl
              refine ⟨hActL', hOpenL', hStampL', hBkL', hPG.1, hPG.2.2.1,
                hPG.2.2.2 s5 hB05 c5L'.rh c5L'.rl c5L'.rm⟩
        obtain ⟨s6, hReqIm, -, hM6⟩ :=
          requirePortfolioIm_of_payingGate qf.pfL H.hiL H.freshCtx s.slot c5L' room5 hNz hGateL
        exact ⟨s6, hReqIm, hM6,
          (Market.read_eq_of_memStackOr fL.vm hM6 fun _ _ h => h).trans c5L.rm,
          (Leg.read_eq_of_memStackOr fL.vl hM6 fun _ _ h => h).trans c5L.rl,
          (Leg.read_eq_of_memStackOr fS.vl hM6 fun _ _ h => h).trans c5S.rl⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s5, rfl, MemStackOr.refl s5 _, c5S.rm, c5L.rl, c5S.rl⟩
  obtain ⟨s6, hImRun, hM56, hM6, hL6, hS6⟩ := hImStep
  obtain ⟨s7, hFreeL⟩ := op17_freeLeg_total pL H.slotL s6
  obtain ⟨wL7, zL7, kL7, _, _, _, hM7⟩ := freeLegIfEmpty_spec qf.pfL H.slotL H.hiL s6 s7 hFreeL
  obtain ⟨s8, hFreeS⟩ := op17_freeLeg_total pS H.slotS s7
  obtain ⟨wS8, zS8, kS8, _, _, _, hM8⟩ := freeLegIfEmpty_spec qf.pfS H.slotS H.hiS s7 s8 hFreeS
  have hW56 : MemStackOr s5 s6 (QuadWall d m pL pS) := MemStackOr.weaken (fun _ h => h.elim) hM56
  have hL7_pfl : MemStackOr s6 s7 (inSpan pL PflOff.size) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      have hg0 : g = ⟨0, Leg.size⟩ := List.mem_singleton.mp hg
      rw [hg0] at hx
      exact legPtrAt_inSpan_pfl qf.pfL H.hiL (by simpa [inFieldSpan] using hx)) wL7
  have hS8_pfl : MemStackOr s7 s8 (inSpan pS PflOff.size) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      have hg0 : g = ⟨0, Leg.size⟩ := List.mem_singleton.mp hg
      rw [hg0] at hx
      exact legPtrAt_inSpan_pfl qf.pfS H.hiS (by simpa [inFieldSpan] using hx)) wS8
  have hW67 : MemStackOr s6 s7 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inl h))) hL7_pfl
  have hW78 : MemStackOr s7 s8 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr h))) hS8_pfl
  have hW08 : MemStackOr s s8 (QuadWall d m pL pS) :=
    ((hW05.trans_same hW56).trans_same hW67).trans_same hW78
  have hS7_eq : Leg.read s7 (legPtrAt pS H.slotS) = Leg.read s6 (legPtrAt pS H.slotS) :=
    Leg.read_eq_of_memStackOr fS.vl hL7_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint qf.disjLS (legPtrAt_inSpan_pfl qf.pfS H.hiS hx) h
  have hL8_eq : Leg.read s8 (legPtrAt pL H.slotL) = Leg.read s7 (legPtrAt pL H.slotL) :=
    Leg.read_eq_of_memStackOr fL.vl hS8_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) (legPtrAt_inSpan_pfl qf.pfL H.hiL hx) h
  have hLock0 (oldLock cap tot : UInt64) : (lockRebal oldLock 0 cap tot).1 = 0 := by
    unfold lockRebal
    by_cases hPos : oldLock > 0
    · simp [hPos]
    · have hZero : oldLock = 0 := UInt64.toNat_inj.mp (by
        have hLe := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
        have hz : (0 : UInt64).toNat = 0 := rfl
        omega)
      simp [hZero]
  have hReqMktL : Leg.require_market (legPtrAt pL H.slotL) H.mktKey PErr.marketMismatch sCk = .ok () sCk := by
    refine (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩
    have hm1 := hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rw [u64_add_0] at hm1
    exact (congrArg Leg.market cLCk.rl).trans (H.mktKeyL.trans hm1.symm)
  have hReqMktS : Leg.require_market (legPtrAt pS H.slotS) H.mktKey PErr.marketMismatch sCk = .ok () sCk := by
    refine (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩
    have hm1 := hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rw [u64_add_0] at hm1
    exact (congrArg Leg.market cSCk.rl).trans (H.mktKeyS.trans hm1.symm)
  have hRunCore : tradeCore d m pL pS args s = .ok () s8 := by
    unfold tradeCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      unfold TradeArgs.get_mktKey loadU64 rawLoadU64
      rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
      simp [hMk]) ?_
    refine bind_step (show TradeArgs.get_mode args s = .ok 1 s from by
      unfold TradeArgs.get_mode loadU8 rawLoadU8
      simp [hMd]) ?_
    refine bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
      unfold TradeArgs.get_allowWideClose loadU8 rawLoadU8
      simp [hAw]) ?_
    refine bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      unfold TradeArgs.get_qty loadU64 rawLoadU64
      simp [hQy]) ?_
    refine bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      unfold TradeArgs.get_execPrice loadU64 rawLoadU64
      simp [hPx]) ?_
    refine bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      unfold TradeArgs.get_freshCtx loadU64 rawLoadU64
      simp [hFc]) ?_
    refine bind_step (guard hQpos) (bind_step (fieldRun Market.status H.cL.rm) ?_)
    refine bind_step hClk (bind_step (fieldRun Market.marketId cLCk.rm) ?_)
    have hMd0' : ((1 : UInt8) == 0) = false := rfl
    have hMd1' : ((1 : UInt8) == 1) = true := rfl
    simp only [hMd0', Bool.false_eq_true, ↓reduceIte, hMd1']
    refine bind_step (guard hStOk) (bind_step hFindL_ck (bind_step hFindS_ck ?_))
    have hSlotsOk : decide (H.slotL < MAX_LEGS && H.slotS < MAX_LEGS) = true := by
      simp [UInt64.lt_iff_toNat_lt, H.hiL, H.hiS, c_max]
    refine bind_step (guard hSlotsOk) (bind_step hReqMktL (bind_step hReqMktS ?_))
    refine bind_step (fieldRun Leg.side cLCk.rl) (bind_step (fieldRun Leg.side cSCk.rl) ?_)
    refine bind_step (guard (by
      rw [H.sideL, H.sideS]
      rfl)) ?_
    refine bind_step hSetL (bind_step hSetS ?_)
    refine bind_step (fieldRun Market.oiLong c3L.rm) (bind_step (fieldRun Market.oiShort c3L.rm) ?_)
    refine bind_step (fieldRun Leg.rawBasis c3L.rl) (bind_step (fieldRun Leg.rawBasis c3S.rl) ?_)
    refine bind_step (fieldRun Market.rawBasisLong c3L.rm) (bind_step (fieldRun Market.rawBasisShort c3L.rm) ?_)
    refine bind_step hCapL (bind_step hCapS (bind_step hBilat (bind_step hSpr ?_)))
    refine bind_step (fieldRun Market.markPrice c5S.rm) ?_
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · simp only [hOff, ↓reduceIte] at hImRun ⊢
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImRun ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImRun
      exact bind_step hFreeL hFreeS
  refine ⟨s8, hRunCore, hW08, hM8.trans (hM7.trans hM6), ?_, ?_, ?_, ?_⟩
  · intro hEqL
    rw [hL8_eq]
    refine zL7 ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm, H.actL]
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm]
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm]
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm, H.pnlL]
    · have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
          (reducedMkt H.M H.LL H.LS H.qty) (reducedMkt H.M H.LL H.LS H.qty).mmBps) = 0 := by
        simp [debitedLeg, settledLeg, hEqL.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
      simp [hL6, reducedLeg, hNm0, hLock0]
  · intro hLtL
    have hNeL' : H.LL.rawBasis ≠ H.qty := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLtL) (congrArg UInt64.toNat e.symm)
    have hKeep : s7 = s6 := kL7 (fun h => by
      have hrb : (Leg.read s6 (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty := by
        simp [hL6, reducedLeg, debitedLeg, hRL_eq, ite_eq_right hNeL']
      rw [h.2.2.1] at hrb
      have : 0 < (H.LL.rawBasis - H.qty).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ H.leL]
        have := UInt64.lt_iff_toNat_lt.mp hLtL
        omega
      rw [← hrb] at this
      simp at this)
    rw [hL8_eq, hKeep, hL6]
    simp [reducedLeg, debitedLeg, hRL_eq, ite_eq_right hNeL']
  · intro hEqS
    refine zS8 ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm, H.actS]
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm]
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm]
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm, H.pnlS]
    · have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H.HS H.LS H.M s.slot) H.qty)
          (reducedMkt H.M H.LL H.LS H.qty) (reducedMkt H.M H.LL H.LS H.qty).mmBps) = 0 := by
        simp [debitedLeg, settledLeg, hEqS.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
      simp [hS7_eq, hS6, reducedLeg, hNm0, hLock0]
  · intro hLtS
    have hNeS' : H.LS.rawBasis ≠ H.qty := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLtS) (congrArg UInt64.toNat e.symm)
    have hKeep : s8 = s7 := kS8 (fun h => by
      have hrb : (Leg.read s7 (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty := by
        simp [hS7_eq, hS6, reducedLeg, debitedLeg, hRS_eq, ite_eq_right hNeS']
      rw [h.2.2.1] at hrb
      have : 0 < (H.LS.rawBasis - H.qty).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ H.leS]
        have := UInt64.lt_iff_toNat_lt.mp hLtS
        omega
      rw [← hrb] at this
      simp at this)
    rw [hKeep, hS7_eq, hS6]
    simp [reducedLeg, debitedLeg, hRS_eq, ite_eq_right hNeS']

/-- Exact `legCloseCapU64` when no ADL is active (`oiSide = rawSide`), the leg at `slot < 8`
    is found by `findLegLoop` on `targetSide` (`SIDE_LONG` or `SIDE_SHORT`), and `0 < L.rawBasis ≤ oiSide`. -/
theorem legCloseCapU64_noAdl_ok {d m p : Ptr} {slot : UInt64} (hi : slot.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p slot) D M H L)
    (targetSide : UInt8) (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hFind : findLegLoop p M.marketId 0 s = .ok slot s)
    (hSide : L.side = targetSide) (hRawPos : 0 < L.rawBasis.toNat)
    (hNoAdl : (if targetSide = SIDE_LONG then M.oiLong else M.oiShort) =
      (if targetSide = SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hMkt : L.rawBasis ≤ (if targetSide = SIDE_LONG then M.oiLong else M.oiShort)) :
    legCloseCapU64 m p M.marketId targetSide s = .ok L.rawBasis s := by
  have hNotMax : ¬ (slot ≥ MAX_LEGS) := fun h => by
    have hLe := UInt64.le_iff_toNat_le.mp h
    have h8 : MAX_LEGS.toNat = 8 := c_max
    omega
  have hNeSide : (L.side != targetSide) = false := by simp [hSide]
  have hR0 : (L.rawBasis == 0) = false := beq_eq_false_iff_ne.mpr (fun e => by
    rw [e] at hRawPos
    simp at hRawPos)
  unfold legCloseCapU64
  refine bind_step hFind ?_
  simp only [hNotMax, ↓reduceIte]
  refine bind_step (fieldRun Leg.side c.rl) ?_
  simp only [hNeSide, Bool.false_eq_true, ↓reduceIte]
  refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
  simp only [hR0, Bool.false_eq_true, ↓reduceIte]
  rcases hTarget with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hNoAdl hMkt ⊢
    have hOiPos : (M.oiLong == 0 || M.rawBasisLong == 0) = false := by
      have hle := UInt64.le_iff_toNat_le.mp hMkt
      have h1 : M.oiLong ≠ 0 := fun e => by
        rw [e] at hle
        simp at hle
        omega
      have h2 : M.rawBasisLong ≠ 0 := fun e => by
        rw [← hNoAdl] at e
        exact h1 e
      simp [h1, h2]
    have hCapEq : (if L.rawBasis < M.oiLong then L.rawBasis else M.oiLong) = L.rawBasis := by
      by_cases hLt : L.rawBasis < M.oiLong
      · simp only [hLt, ↓reduceIte]
      · simp only [hLt, ↓reduceIte]
        exact UInt64.le_antisymm (UInt64.not_lt.mp hLt) hMkt
    refine bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.rawBasisLong c.rm) ?_)
    simp only [hOiPos, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hNoAdl, hCapEq]
    rfl
  · have hNe : (SIDE_SHORT == SIDE_LONG) = false := rfl
    have hNeEq : ¬ (SIDE_SHORT = SIDE_LONG) := by decide
    simp only [hNeEq, ↓reduceIte] at hNoAdl hMkt
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    have hOiPos : (M.oiShort == 0 || M.rawBasisShort == 0) = false := by
      have hle := UInt64.le_iff_toNat_le.mp hMkt
      have h1 : M.oiShort ≠ 0 := fun e => by
        rw [e] at hle
        simp at hle
        omega
      have h2 : M.rawBasisShort ≠ 0 := fun e => by
        rw [← hNoAdl] at e
        exact h1 e
      simp [h1, h2]
    have hCapEq : (if L.rawBasis < M.oiShort then L.rawBasis else M.oiShort) = L.rawBasis := by
      by_cases hLt : L.rawBasis < M.oiShort
      · simp only [hLt, ↓reduceIte]
      · simp only [hLt, ↓reduceIte]
        exact UInt64.le_antisymm (UInt64.not_lt.mp hLt) hMkt
    refine bind_step (fieldRun Market.oiShort c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm) ?_)
    simp only [hOiPos, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hNoAdl, hCapEq]
    rfl

theorem below_writeU64_at {s : SvmState} {a c v : UInt64} {b : Nat} (hc : c.toNat + 8 ≤ 40)
    (hb : a.toNat + 40 ≤ b) (hNw : a.toNat + 40 ≤ 2 ^ 64) :
    HandlerAuto.MemBelowBoundOr b s (s.writeU64 (a + c) v) (fun _ => False) := by
  intro x hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact mem_writeU64_outside_span s (a + c) x v (by omega) (fun hIn => hx (Or.inl (by
    have := hIn.2
    omega)))

theorem below_writeU8_at {s : SvmState} {a c : UInt64} {v : UInt8} {b : Nat} (hc : c.toNat < 40)
    (hb : a.toNat + 40 ≤ b) (hNw : a.toNat + 40 ≤ 2 ^ 64) :
    HandlerAuto.MemBelowBoundOr b s (s.writeU8 (a + c) v) (fun _ => False) := by
  intro x hx
  have hAdd : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  refine mem_writeU8_ne s (a + c) x v fun e => hx (Or.inl ?_)
  rw [e, hAdd]
  omega

private theorem stack_writeU64_memStackOr {s : SvmState} {addr v : UInt64}
    (hNw : addr.toNat + 8 ≤ 2 ^ 64) (hHi : addr.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU64 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  exact mem_writeU64_outside_span s addr x v hNw (fun hIn => Nat.not_le_of_lt (Nat.lt_of_lt_of_le hIn.2 hHi) hgt)

private theorem stack_writeU8_memStackOr {s : SvmState} {addr : UInt64} {v : UInt8}
    (hHi : addr.toNat < STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU8 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  have hne : x ≠ addr := fun e => by
    rw [e] at hgt
    exact Nat.not_le_of_lt hHi hgt
  exact mem_writeU8_ne s addr x v hne

/-- Constructive forward existence on compiled `Core.Kernels.tradeNettedCore` (`mode = 4`)
    when the trade is purely risk-reducing (`0 < qty ≤ min LL.rawBasis LS.rawBasis`,
    `pSeller` holds Long `LL` and `pBuyer` holds Short `LS`) at ANY off-mark `execPrice`. -/
theorem tradeNettedCore_reducing_offMark_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : NettedOffMarkHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - H.qty) := by
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leL)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leS)
  have hCapB : legCloseCapU64 m pBuyer H.M.marketId SIDE_SHORT s = .ok H.LS.rawBasis s :=
    legCloseCapU64_noAdl_ok H.hiS H.cS SIDE_SHORT (Or.inr rfl) H.findS H.sideS hRawS
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using H.noAdlS)
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using H.mktS)
  have hCapS : legCloseCapU64 m pSeller H.M.marketId SIDE_LONG s = .ok H.LL.rawBasis s :=
    legCloseCapU64_noAdl_ok H.hiL H.cL SIDE_LONG (Or.inl rfl) H.findL H.sideL hRawL
      (by simpa using H.noAdlL) (by simpa using H.mktL)
  have hMin : H.qty ≤ (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis) := by
    by_cases h : H.LS.rawBasis < H.LL.rawBasis
    · simp only [h, ↓reduceIte]
      exact H.leS
    · simp only [h, ↓reduceIte]
      exact H.leL
  have hCBoth : (if H.qty < (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis)
      then H.qty else (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis)) = H.qty := by
    by_cases h : H.qty < (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact UInt64.le_antisymm (UInt64.not_lt.mp h) hMin
  have hCBothPos : decide (H.qty > 0) = true := hQpos
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size s (by
    rw [h40_al, h40n]
    exact H.room.mono (by omega))
  rw [h40_al] at hAllocExec
  let subArgs := s.stackSp - 40
  let s1 := { s with stackSp := subArgs }
  have hAlloc : stackAlloc TradeArgs.size s = .ok subArgs s1 := hAllocExec.run
  have hSp1 : s1.stackSp = subArgs := rfl
  have hSpNat : subArgs.toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by
      have := H.room.1
      rw [h40n]
      omega), h40n]
  have hRoom1 : MathSpecs.StackRoom s1 256 := by
    have := H.room.1
    have := H.room.2
    exact ⟨by
      rw [hSpNat]
      omega, by
      rw [hSpNat]
      omega⟩
  have hAlign1 : s1.stackSp.toNat % 8 = 0 := by
    rw [hSpNat]
    have := H.align
    have := H.room.1
    omega
  have hNoWrapSub : subArgs.toNat + 40 ≤ 2 ^ 64 := by
    have := H.room.1
    have := H.room.2
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := H.room.1
    have := H.room.2
    rw [hSpNat]
    omega
  have h0_off : TradeArgs.mktKeyOff = 0 := rfl
  have h8_off : TradeArgs.modeOff = 8 := rfl
  have h9_off : TradeArgs.allowWideCloseOff = 9 := rfl
  have h16_off : TradeArgs.qtyOff = 16 := rfl
  have h24_off : TradeArgs.execPriceOff = 24 := rfl
  have h32_off : TradeArgs.freshCtxOff = 32 := rfl
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9n : (9 : UInt64).toNat = 9 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨s2, s3, s4, s5, s6, s7, hStep1, hStep2, hStep3, hStep4, hStep5, hStep6,
      hMem17, hBel17, hSp7, hSlot7, hRdMk, hRdMd, hRdAw, hRdQy, hRdPx, hRdFc⟩ :
      ∃ t2 t3 t4 t5 t6 t7 : SvmState,
        TradeArgs.set_mktKey subArgs H.mktKey s1 = .ok () t2 ∧
        TradeArgs.set_execPrice subArgs H.execPrice t2 = .ok () t3 ∧
        TradeArgs.set_freshCtx subArgs H.freshCtx t3 = .ok () t4 ∧
        TradeArgs.set_mode subArgs 1 t4 = .ok () t5 ∧
        TradeArgs.set_allowWideClose subArgs H.allowWide t5 = .ok () t6 ∧
        TradeArgs.set_qty subArgs H.qty t6 = .ok () t7 ∧
        MemStackOr s1 t7 (fun _ => False) ∧
        HandlerAuto.MemBelowBoundOr s.stackSp.toNat s1 t7 (fun _ => False) ∧
        t7.stackSp = s1.stackSp ∧ t7.slot = s.slot ∧
        t7.readU64 (subArgs + TradeArgs.mktKeyOff) = H.mktKey ∧
        t7.readU8 (subArgs + TradeArgs.modeOff) = 1 ∧
        t7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = H.allowWide ∧
        t7.readU64 (subArgs + TradeArgs.qtyOff) = H.qty ∧
        t7.readU64 (subArgs + TradeArgs.execPriceOff) = H.execPrice ∧
        t7.readU64 (subArgs + TradeArgs.freshCtxOff) = H.freshCtx := by
    let s2 := s1.writeU64 (subArgs + 0) H.mktKey
    let s3 := s2.writeU64 (subArgs + 24) H.execPrice
    let s4 := s3.writeU64 (subArgs + 32) H.freshCtx
    let s5 := s4.writeU8 (subArgs + 8) 1
    let s6 := s5.writeU8 (subArgs + 9) H.allowWide
    let s7 := s6.writeU64 (subArgs + 16) H.qty
    have hW12 : MemStackOr s1 s2 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_0]
        omega)
      (by
        rw [u64_add_0]
        omega)
    have hW23 : MemStackOr s2 s3 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h24n]
          omega), h24n]
        omega)
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h24n]
          omega), h24n]
        omega)
    have hW34 : MemStackOr s3 s4 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h32n]
          omega), h32n]
        omega)
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h32n]
          omega), h32n]
        omega)
    have hW45 : MemStackOr s4 s5 (fun _ => False) := stack_writeU8_memStackOr (by
      rw [u64_add_toNat_noWrap (by
        rw [h8n]
        omega), h8n]
      omega)
    have hW56 : MemStackOr s5 s6 (fun _ => False) := stack_writeU8_memStackOr (by
      rw [u64_add_toNat_noWrap (by
        rw [h9n]
        omega), h9n]
      omega)
    have hW67 : MemStackOr s6 s7 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h16n]
          omega), h16n]
        omega)
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h16n]
          omega), h16n]
        omega)
    have hSubSp : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
      have := H.room.1
      omega
    have hB12 := below_writeU64_at (s := s1) (a := subArgs) (c := 0) (v := H.mktKey) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB23 := below_writeU64_at (s := s2) (a := subArgs) (c := 24) (v := H.execPrice) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB34 := below_writeU64_at (s := s3) (a := subArgs) (c := 32) (v := H.freshCtx) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB45 := below_writeU8_at (s := s4) (a := subArgs) (c := 8) (v := 1) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB56 := below_writeU8_at (s := s5) (a := subArgs) (c := 9) (v := H.allowWide) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB67 := below_writeU64_at (s := s6) (a := subArgs) (c := 16) (v := H.qty) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    refine ⟨s2, s3, s4, s5, s6, s7, rfl, rfl, rfl, rfl, rfl, rfl,
      ((((hW12.trans_same hW23).trans_same hW34).trans_same hW45).trans_same hW56).trans_same hW67,
      ((((hB12.trans_same hB23).trans_same hB34).trans_same hB45).trans_same hB56).trans_same hB67,
      rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU64 (subArgs + 0) = H.mktKey
      rw [readU64_writeU64_field_disj s6 subArgs 0 16 H.qty (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h16n]
          omega)]
      rw [readU64_writeU8_field_disj s5 subArgs 0 9 H.allowWide (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h9n]
          omega)]
      rw [readU64_writeU8_field_disj s4 subArgs 0 8 1 (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h8n]
          omega)]
      rw [readU64_writeU64_field_disj s3 subArgs 0 32 H.freshCtx (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h32n]
          omega)]
      rw [readU64_writeU64_field_disj s2 subArgs 0 24 H.execPrice (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h24n]
          omega)]
      exact SvmState.readU64_writeU64_same _ _ _
    · rw [h8_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU8 (subArgs + 8) = 1
      rw [readU8_writeU64_field_disj s6 subArgs 8 16 H.qty (by decide)
        (by
          rw [h8n]
          omega)
        (by
          rw [h16n]
          omega)]
      have hNe89 : subArgs + 8 ≠ subArgs + 9 := fun e => by
        have ha : (subArgs + 8).toNat = subArgs.toNat + 8 := u64_add_toNat_noWrap (by
          rw [h8n]
          omega)
        have hb : (subArgs + 9).toNat = subArgs.toNat + 9 := u64_add_toNat_noWrap (by
          rw [h9n]
          omega)
        have e' := congrArg UInt64.toNat e
        rw [ha, hb] at e'
        omega
      change (s5.writeU8 (subArgs + 9) H.allowWide).mem (subArgs + 8) = 1
      rw [mem_writeU8_ne s5 (subArgs + 9) (subArgs + 8) H.allowWide hNe89]
      exact mem_writeU8_same s4 (subArgs + 8) 1
    · rw [h9_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU8 (subArgs + 9) = H.allowWide
      rw [readU8_writeU64_field_disj s6 subArgs 9 16 H.qty (by decide)
        (by
          rw [h9n]
          omega)
        (by
          rw [h16n]
          omega)]
      exact mem_writeU8_same s5 (subArgs + 9) H.allowWide
    · exact SvmState.readU64_writeU64_same _ _ _
    · rw [h24_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU64 (subArgs + 24) = H.execPrice
      rw [readU64_writeU64_field_disj s6 subArgs 24 16 H.qty (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h16n]
          omega)]
      rw [readU64_writeU8_field_disj s5 subArgs 24 9 H.allowWide (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h9n]
          omega)]
      rw [readU64_writeU8_field_disj s4 subArgs 24 8 1 (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h8n]
          omega)]
      rw [readU64_writeU64_field_disj s3 subArgs 24 32 H.freshCtx (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h32n]
          omega)]
      exact SvmState.readU64_writeU64_same _ _ _
    · rw [h32_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU64 (subArgs + 32) = H.freshCtx
      rw [readU64_writeU64_field_disj s6 subArgs 32 16 H.qty (by decide)
        (by
          rw [h32n]
          omega)
        (by
          rw [h16n]
          omega)]
      rw [readU64_writeU8_field_disj s5 subArgs 32 9 H.allowWide (by decide)
        (by
          rw [h32n]
          omega)
        (by
          rw [h9n]
          omega)]
      rw [readU64_writeU8_field_disj s4 subArgs 32 8 1 (by decide)
        (by
          rw [h32n]
          omega)
        (by
          rw [h8n]
          omega)]
      exact SvmState.readU64_writeU64_same _ _ _
  have hMem01 : MemStackOr s s1 (fun _ => False) := fun _ _ => rfl
  have hMem07 : MemStackOr s s7 (fun _ => False) := hMem01.trans_same hMem17
  have hMemB07 : HandlerAuto.MemBelowSpOr s s7 (QuadWall d m pSeller pBuyer) :=
    (HandlerAuto.MemBelowBoundOr.weaken (fun _ h => h.elim) (show HandlerAuto.MemBelowBoundOr s.stackSp.toNat s s1
      (fun _ => False) from fun _ _ => rfl)).trans_same (hBel17.weaken (fun _ h => h.elim))
  have hSp7le : s7.stackSp.toNat ≤ s.stackSp.toNat := by
    rw [hSp7, hSp1, hSpNat]
    omega
  have cL7_0 := H.cL.stackOnly fL hMem07
  have cL7 : Ctx s7 s7 d m pSeller (legPtrAt pSeller H.slotL) H.D H.M H.HL H.LL :=
    ⟨cL7_0.rd, cL7_0.rm, cL7_0.rh, cL7_0.rl, MemStackOr.refl _ _⟩
  have cS7_0 := H.cS.stackOnly fS hMem07
  have cS7 : Ctx s7 s7 d m pBuyer (legPtrAt pBuyer H.slotS) H.D H.M H.HS H.LS :=
    ⟨cS7_0.rd, cS7_0.rm, cS7_0.rh, cS7_0.rl, MemStackOr.refl _ _⟩
  have hMk7 : readPubkey s7 H.mktKey = readPubkey s H.mktKey := by
    have eq := hMem07.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rw [u64_add_0] at eq
    exact eq
  let hSub : Mode1OffMarkHyps d m pSeller pBuyer subArgs s7 :=
    { D := H.D
      M := H.M
      HL := H.HL
      HS := H.HS
      LL := H.LL
      LS := H.LS
      slotL := H.slotL
      slotS := H.slotS
      mktKey := H.mktKey
      qty := H.qty
      execPrice := H.execPrice
      freshCtx := H.freshCtx
      allowWide := H.allowWide
      hiL := H.hiL
      hiS := H.hiS
      room := ⟨by
        rw [hSp7]
        exact hRoom1.1, by
        rw [hSp7]
        exact hRoom1.2⟩
      align := by
        rw [hSp7]
        exact hAlign1
      modeRead := fun _ => hRdMd
      argsRead := ⟨hRdMk, hRdAw, hRdQy, hRdPx, hRdFc⟩
      cL := cL7
      cS := cS7
      statusOk := H.statusOk
      findL := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
        hMem07 x (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id))
        H.findL
      findS := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
        hMem07 x (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id))
        H.findS
      mktKeyL := by rw [hMk7, H.mktKeyL]
      mktKeyS := by rw [hMk7, H.mktKeyS]
      mktKeyValid := H.mktKeyValid
      mktKeyNotStack := H.mktKeyNotStack
      actL := H.actL
      actS := H.actS
      sideL := H.sideL
      sideS := H.sideS
      entryL := H.entryL
      entryS := H.entryS
      pnlL := H.pnlL
      pnlS := H.pnlS
      noAdlL := H.noAdlL
      noAdlS := H.noAdlS
      qtyPos := H.qtyPos
      leL := H.leL
      leS := H.leS
      mktL := H.mktL
      mktS := H.mktS
      cntL := H.cntL
      cntS := H.cntS
      fitsSettleL := H.fitsSettleL
      fitsSettleS := H.fitsSettleS
      fullMmL := hSlot7 ▸ H.fullMmL
      fullImL := hSlot7 ▸ H.fullImL
      fullMmS := hSlot7 ▸ H.fullMmS
      fullImS := hSlot7 ▸ H.fullImS
      fitsRedL := hSlot7 ▸ H.fitsRedL
      fitsRedS := hSlot7 ▸ H.fitsRedS
      clampOk := H.clampOk
      sprBound := H.sprBound
      payS := hSlot7 ▸ H.payS
      recvL := hSlot7 ▸ H.recvL
      payL := hSlot7 ▸ H.payL
      recvS := hSlot7 ▸ H.recvS
      otherFlatL := fun h0 hLt j hj hNe => by
        have hEq := Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 fun _ _ h => h
        rw [hEq]
        exact H.otherFlatL h0 hLt j hj hNe
      otherFlatS := fun h0 hGt j hj hNe => by
        have hEq := Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 fun _ _ h => h
        rw [hEq]
        exact H.otherFlatS h0 hGt j hj hNe
      freshNz := H.freshNz
      singleImL := H.singleImL
      singleImS := H.singleImS
      fitCapFullL := hSlot7 ▸ H.fitCapFullL
      fitCapFullS := hSlot7 ▸ H.fitCapFullS
      partialGateL := fun h0 hLt hQty => by
        obtain ⟨hM1, hCap1, hIm1, hSup1⟩ := hSlot7 ▸ H.partialGateL h0 hLt hQty
        refine ⟨hM1, hCap1, hIm1, fun t hMemT hPt hLt' hMt => ?_⟩
        exact hSlot7 ▸ hSup1 t (hMemB07.trans_same hMemT hSp7le) hPt hLt' hMt
      partialGateS := fun h0 hGt hQty => by
        obtain ⟨hM1, hCap1, hIm1, hSup1⟩ := hSlot7 ▸ H.partialGateS h0 hGt hQty
        refine ⟨hM1, hCap1, hIm1, fun t hMemT hPt hLt' hMt => ?_⟩
        exact hSlot7 ▸ hSup1 t (hMemB07.trans_same hMemT hSp7le) hPt hLt' hMt }
  obtain ⟨sPost, hCoreRun, hWallPost, hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩ :=
    tradeCore_mode1_offMark_exists qf hSub
  have hGt0 : H.qty > 0 := UInt64.lt_iff_toNat_lt.mpr H.qtyPos
  have hRemZero : ¬ (H.qty - H.qty > 0) := by
    rw [UInt64.sub_self]
    decide
  have hRunNetted : tradeNettedCore d m pBuyer pSeller args s = .ok () sPost := by
    unfold tradeNettedCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      unfold TradeArgs.get_mktKey loadU64 rawLoadU64
      rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
      simp [hMk]) ?_
    refine bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
      unfold TradeArgs.get_allowWideClose loadU8 rawLoadU8
      simp [hAw]) ?_
    refine bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      unfold TradeArgs.get_qty loadU64 rawLoadU64
      simp [hQy]) ?_
    refine bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      unfold TradeArgs.get_execPrice loadU64 rawLoadU64
      simp [hPx]) ?_
    refine bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      unfold TradeArgs.get_freshCtx loadU64 rawLoadU64
      simp [hFc]) ?_
    refine bind_step (guard hQpos) ?_
    refine bind_step (fieldRun Market.marketId H.cL.rm) ?_
    refine bind_step hCapB ?_
    refine bind_step hCapS ?_
    rw [hCBoth]
    refine bind_step hAlloc ?_
    refine bind_step hStep1 ?_
    refine bind_step hStep2 ?_
    refine bind_step hStep3 ?_
    simp only [hGt0, ↓reduceIte]
    refine bind_step hStep4 ?_
    refine bind_step hStep5 ?_
    refine bind_step hStep6 ?_
    refine bind_step hCoreRun ?_
    simp only [hRemZero, ↓reduceIte]
    rfl
  exact ⟨sPost, hRunNetted, (MemStackOr.weaken (fun _ h => h.elim) hMem07).trans_same hWallPost,
    hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩

/-! ### Part 3: End-to-End Composition with Compiled `OracleAmmMatcher` and Core Validation -/

/-- Compiled `Core.TradeAndLiqOps.validateMatcherHeader` succeeds on the quote buffer written by
    compiled `OracleAmmMatcher.oracleAmmQuoteBody`. -/
theorem validateMatcherHeader_of_oracleAmm {d : Ptr} {reqSeq : UInt64} {t : SvmState}
    (hMag : t.readU32 (d + AmmOff.magic) = MAGIC_MRET)
    (hSt : t.readU32 (d + AmmOff.status) = 0)
    (hSeq : t.readU64 (d + AmmOff.seq) = reqSeq) :
    Core.TradeAndLiqOps.validateMatcherHeader d reqSeq t = .ok () t := by
  unfold Core.TradeAndLiqOps.validateMatcherHeader MatcherRetHeader.get_magic
    MatcherRetHeader.get_status MatcherRetHeader.get_seq loadU32 loadU64 rawLoadU32 rawLoadU64
  have h1 : MatcherRetHeader.magicOff = AmmOff.magic := rfl
  have h2 : MatcherRetHeader.statusOff = AmmOff.status := rfl
  have h3 : MatcherRetHeader.seqOff = AmmOff.seq := rfl
  simp only [Bind.bind, SolanaM.bind, h1, h2, h3, hMag, hSt, hSeq, beq_self_eq_true, Bool.and_self]
  exact (require_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- Compiled `Core.TradeAndLiqOps.validateMatcherLeg` succeeds on the `(execPrice, fillQty)` slot
    written by compiled `OracleAmmMatcher.oracleAmmQuoteBody` when `limitPrice = 0` (Core
    divergence-guard clamping active) or when `execPrice` respects `limitPrice`. -/
theorem validateMatcherLeg_of_oracleAmm {d maxQty limitPrice : UInt64} {takerIsBuying : UInt8}
    {t : SvmState}
    (hPx : 0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
      (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat)
    (hFill : 0 < (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ≤ maxQty.toNat)
    (hLim : limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → t.readU64 (d + AmmOff.quotesBase) ≤ limitPrice) ∧
      (takerIsBuying = 0 → limitPrice ≤ t.readU64 (d + AmmOff.quotesBase))) :
    Core.TradeAndLiqOps.validateMatcherLeg (d + AmmOff.quotesBase) maxQty limitPrice takerIsBuying t =
      .ok (t.readU64 (d + AmmOff.quotesBase), t.readU64 (d + (AmmOff.quotesBase + 8))) t := by
  let px := t.readU64 (d + AmmOff.quotesBase)
  let fq := t.readU64 (d + (AmmOff.quotesBase + 8))
  have hReq : decide (px > 0) && decide (px ≤ MAX_PRICE) && decide (fq > 0) && decide (fq ≤ maxQty) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    exact ⟨⟨⟨hPx.1, hPx.2⟩, hFill.1⟩, hFill.2⟩
  unfold Core.TradeAndLiqOps.validateMatcherLeg
  refine bind_step (show loadU64 (d + AmmOff.quotesBase) 0 t = .ok px t from by
    unfold loadU64 rawLoadU64
    rw [u64_add_0]) ?_
  refine bind_step (show loadU64 (d + AmmOff.quotesBase) 8 t = .ok fq t from by
    unfold loadU64 rawLoadU64
    rw [u64_add_assoc]) ?_
  refine bind_step (guard hReq) ?_
  by_cases hL0 : (limitPrice != 0) = true
  · have hNe : limitPrice ≠ 0 := bne_iff_ne.mp hL0
    simp only [hL0, ↓reduceIte]
    by_cases hB : (takerIsBuying != 0) = true
    · simp only [hB, ↓reduceIte]
      exact bind_step (guard (decide_eq_true ((hLim hNe).1 (bne_iff_ne.mp hB)))) rfl
    · have hB0 : takerIsBuying = 0 := by simpa using hB
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      exact bind_step (guard (decide_eq_true ((hLim hNe).2 hB0))) rfl
  · simp only [hL0, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Entry-state transport for the paying-side IM gate. A `SuppliedLiveLeg` at the ENTRY state `s`
    (whose market account is `m`) plus the pure post-reduce margin facts about `(LL', M', HL')` give
    the gate's last clause (`∃ sup` at `t`, `cachedIm = newMarginNat ..`) at every `t` in the
    `MemBelowSpOr s t (QuadWall ..)` domain: the context, one-market array, key, owner and size bytes
    are pinned by the frame and the changed leg/header/market come from the three read equalities. -/
theorem payingGate_final_clause_of_entry {d m pL pS p lp ctx slot arr : Ptr} {s t : SvmState}
    {HL' : PortfolioHeader} {LL' : Leg} {M' : Market}
    (h : SuppliedLiveLeg p lp ctx slot s) (hm : AccountView.dataPtr h.market = m)
    (frame : HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS))
    (rh : PortfolioHeader.read t p = HL') (rl : Leg.read t lp = LL') (rm : Market.read t m = M')
    (count : s.readU64 (ctx + 16) = 1) (array : s.readU64 (ctx + 8) = arr)
    (head : s.readU64 arr = h.market)
    (hKey : readPubkey s (AccountView.keyPtr h.market) = LL'.market)
    (safe : ∀ a n, (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32),
      (h.market + ABI.accDataLenOffset, 8)] →
      a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ QuadWall d m pL pS x)
    (hMagic : M'.magic = MAGIC_MARKET) (hOpen : LL'.side ≠ SIDE_FLAT) (hPos : 0 < LL'.rawBasis.toNat)
    (hBk : LL'.bankruptMark = 0) (hEntry : LL'.entryK = kSideOf LL' M')
    (hFresh : (if slot ≥ M'.lastOracleSlot then slot - M'.lastOracleSlot else 0) ≤ M'.maxStaleness)
    (hPost : (M'.lastOracleSlot != slot || LL'.postOracle == 1) = true)
    (hMm : LL'.cachedMm.toNat = newMarginNat LL' M' M'.mmBps) (hFits : SyncFits LL' M' HL')
    (hIm : LL'.cachedIm.toNat = newMarginNat LL' M' M'.imBps) :
    ∃ sup : SuppliedLiveLeg p lp ctx slot t,
      LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
        (Market.read t (AccountView.dataPtr sup.market)).imBps := by
  have mem a n (ha : (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32),
      (h.market + ABI.accDataLenOffset, 8)]) :=
    frame.read_eq_of_disj (safe a n ha).2.1 (safe a n ha).2.2
  have word a (ha : (a, 8) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32),
      (h.market + ABI.accDataLenOffset, 8)]) :=
    frame.readU64_eq_of_disj (safe a 8 ha).2.1 (safe a 8 ha).1 (safe a 8 ha).2.2
  have pid := word ctx (by simp)
  have rarr := (word (ctx + 8) (by simp)).trans array
  have rcnt := (word (ctx + 16) (by simp)).trans count
  have rhead := (word arr (by simp)).trans head
  have size := word (h.market + ABI.accDataLenOffset) (by simp)
  have owner := (readPubkey_eq_of_memEqRange (safe (AccountView.ownerPtr h.market) 32 (by simp)).1
    (mem (AccountView.ownerPtr h.market) 32 (by simp))).symm
  have prog := (readPubkey_eq_of_memEqRange (safe (s.readU64 ctx) 32 (by simp)).1
    (mem (s.readU64 ctx) 32 (by simp))).symm
  have keyT := (readPubkey_eq_of_memEqRange (safe (AccountView.keyPtr h.market) 32 (by simp)).1
    (mem (AccountView.keyPtr h.market) 32 (by simp))).symm
  have legKey : readPubkey t (lp + Leg.marketOff) = LL'.market := by
    rw [← rl]
    rfl
  have key : readPubkey t (AccountView.keyPtr h.market) = readPubkey t (lp + Leg.marketOff) :=
    keyT.trans (hKey.trans legKey.symm)
  rcases h.facts with ⟨vl, own, sz, -, -, -, -, -, -, -, -, -⟩
  refine ⟨⟨h.market, h.market, ?_, Or.inl ⟨h.nonzero, rfl⟩, h.nonzero, ?_⟩, ?_⟩
  · rw [rcnt, rarr, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := h.market) (t := t) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using
        congrArg (fun x => SvmStep.ok x t) rhead
    · exact bind_step (fwd_pubkeyEq_true _ _ t key).run rfl
  · rw [pid]
    refine ⟨vl, owner.trans (own.trans prog.symm), size.trans sz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [rl, hm, rm, rh]
    all_goals first | assumption | exact hFresh | exact hPost
  · rw [hm, rm]
    exact hIm


/-- Entry stack bytes survive the strengthened gate domain: any `t` with
    `MemBelowSpOr s t (QuadWall ..)` agrees with `s` on every 40-byte stack-backed `freshCtx`
    that sits above the entry stack pointer (the literal `∀ x, inSpan freshCtx 40 x → t.mem x = s.mem x`). -/
theorem gateDomain_preserves_freshCtx {d m pL pS freshCtx : Ptr} {s t : SvmState}
    (frame : HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS))
    (hAbove : s.stackSp.toNat ≤ freshCtx.toNat) (hHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (qf : QuadFrame d m pL pS) :
    ∀ x, inSpan freshCtx 40 x → t.mem x = s.mem x := by
  intro x hx
  have h40 : (40 : UInt64).toNat = 40 := rfl
  refine frame x fun hor => hor.elim (fun hl => ?_) (fun hw => ?_)
  · have := hx.1
    omega
  · have := hx.2
    rw [h40] at this
    exact Percolator.Verify.TypedLiqMode1Exists.stack_not_wall qf (by omega) hw

/-- A stack-backed span above the entry stack pointer is untouched and off the wall. -/
theorem stackSpan_safe {d m pL pS a : Ptr} {n : UInt64} {s : SvmState} (qf : QuadFrame d m pL pS)
    (hAbove : s.stackSp.toNat ≤ a.toNat) (hHi : a.toNat + n.toNat ≤ STACK_MEM_HI.toNat) :
    a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ QuadWall d m pL pS x := by
  have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine ⟨by omega, hAbove, fun x hx => Percolator.Verify.TypedLiqMode1Exists.stack_not_wall qf (by
    have := hx.2
    omega)⟩


/-- **Non-vacuity of the paying-side IM gate for a stack-backed `freshCtx`.** For a 40-byte
    `freshCtx` and its 8-byte one-market array both living on the stack above the entry stack pointer
    (as `stackAlloc 40` / `stackAlloc 8` in `TradeAndLiqOps` produce), a `SuppliedLiveLeg` at the ENTRY
    state `s` plus the pure post-reduce margin facts about `(LL', M', HL')` yield the gate's last
    clause at EVERY `t` in the strengthened `MemBelowSpOr` domain. No hypothesis mentions `t` beyond
    the three header/leg/market read equalities the gate already provides. -/
theorem payingGate_final_clause_stack_backed {d m pL pS p lp ctx slot arr : Ptr} {s t : SvmState}
    {HL' : PortfolioHeader} {LL' : Leg} {M' : Market} (qf : QuadFrame d m pL pS)
    (h : SuppliedLiveLeg p lp ctx slot s) (hm : AccountView.dataPtr h.market = m)
    (frame : HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS))
    (rh : PortfolioHeader.read t p = HL') (rl : Leg.read t lp = LL') (rm : Market.read t m = M')
    (count : s.readU64 (ctx + 16) = 1) (array : s.readU64 (ctx + 8) = arr)
    (head : s.readU64 arr = h.market) (hKey : readPubkey s (AccountView.keyPtr h.market) = LL'.market)
    (hCtxLo : s.stackSp.toNat ≤ ctx.toNat) (hCtxHi : ctx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hArrLo : s.stackSp.toNat ≤ arr.toNat) (hArrHi : arr.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hOff : ∀ a n, (a, n) ∈ [(AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32),
      (s.readU64 ctx, 32), (h.market + ABI.accDataLenOffset, 8)] →
      a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ QuadWall d m pL pS x)
    (hMagic : M'.magic = MAGIC_MARKET) (hOpen : LL'.side ≠ SIDE_FLAT) (hPos : 0 < LL'.rawBasis.toNat)
    (hBk : LL'.bankruptMark = 0) (hEntry : LL'.entryK = TypedGeneralLiveness.kSideOf LL' M')
    (hFresh : (if slot ≥ M'.lastOracleSlot then slot - M'.lastOracleSlot else 0) ≤ M'.maxStaleness)
    (hPost : (M'.lastOracleSlot != slot || LL'.postOracle == 1) = true)
    (hMm : LL'.cachedMm.toNat = newMarginNat LL' M' M'.mmBps) (hFits : SyncFits LL' M' HL')
    (hIm : LL'.cachedIm.toNat = newMarginNat LL' M' M'.imBps) :
    ∃ sup : SuppliedLiveLeg p lp ctx slot t,
      LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
        (Market.read t (AccountView.dataPtr sup.market)).imBps := by
  have hH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  refine payingGate_final_clause_of_entry h hm frame rh rl rm count array head hKey ?_ hMagic hOpen hPos hBk
    hEntry hFresh hPost hMm hFits hIm
  intro a n hmem
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨ha, hn⟩ | ⟨ha, hn⟩ | ⟨ha, hn⟩ | ⟨ha, hn⟩ | h1 | h1 | h1 | h1
  · rw [ha, hn]
    exact stackSpan_safe (a := ctx) (n := 8) qf hCtxLo (by
      rw [h8]
      omega)
  · rw [ha, hn]
    have hc : (ctx + 8).toNat = ctx.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    exact stackSpan_safe (a := ctx + 8) (n := 8) qf (by
      rw [hc]
      omega) (by
      rw [hc, h8]
      omega)
  · rw [ha, hn]
    have hc : (ctx + 16).toNat = ctx.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by
        rw [h16]
        omega), h16]
    exact stackSpan_safe (a := ctx + 16) (n := 8) qf (by
      rw [hc]
      omega) (by
      rw [hc, h8]
      omega)
  · rw [ha, hn]
    exact stackSpan_safe (a := arr) (n := 8) qf hArrLo (by
      rw [h8]
      omega)
  · obtain ⟨rfl, rfl⟩ := h1
    exact hOff _ _ (by simp)
  · obtain ⟨rfl, rfl⟩ := h1
    exact hOff _ _ (by simp)
  · obtain ⟨rfl, rfl⟩ := h1
    exact hOff _ _ (by simp)
  · obtain ⟨rfl, rfl⟩ := h1
    exact hOff _ _ (by simp)

/-- Agreement with the actual post-quote matcher state `tM`: shared Market data, AMM
    Portfolio data and account key, and every byte of the 32-byte response copied to `dCtxCore`.
    The Portfolio account header starts at `fData - ABI.accDataOffset`. -/
def MatcherCoreAgree (dCtx dCtxCore fData mCore : Ptr) (tM sC : SvmState) : Prop :=
  (∀ x, inSpan fData PflOff.size x → sC.mem x = tM.mem x) ∧
  (∀ x, inSpan mCore MktOff.size x → sC.mem x = tM.mem x) ∧
  (∀ x, inSpan (AccountView.keyPtr (fData - ABI.accDataOffset)) 32 x → sC.mem x = tM.mem x) ∧
  (∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCtxCore + off) = tM.readU8 (dCtx + off))

/-- Full response agreement transports each contained 32-bit field, including magic and status. -/
theorem MatcherCoreAgree.response_readU32 {dCtx dCtxCore fData mCore : Ptr} {tM sC : SvmState}
    (h : MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) (off : UInt64)
    (hOff : off.toNat + 4 ≤ 32) :
    sC.readU32 (dCtxCore + off) = tM.readU32 (dCtx + off) := by
  have byte (i : UInt64) (hi : i.toNat < 4) :
      sC.mem (dCtxCore + off + i) = tM.mem (dCtx + off + i) := by
    have hSum : (off + i).toNat < 32 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    simpa only [SvmState.readU8, u64_add_assoc] using h.2.2.2 (off + i) hSum
  have hZero := byte 0 (by decide)
  simp only [u64_add_0] at hZero
  simp only [SvmState.readU32, hZero, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

/-- Full response agreement transports each contained 64-bit field, including sequence and quotes. -/
theorem MatcherCoreAgree.response_readU64 {dCtx dCtxCore fData mCore : Ptr} {tM sC : SvmState}
    (h : MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) (off : UInt64)
    (hOff : off.toNat + 8 ≤ 32) :
    sC.readU64 (dCtxCore + off) = tM.readU64 (dCtx + off) := by
  have hHi : (off + 4).toNat + 4 ≤ 32 := by
    rw [u64_add_toNat_noWrap (a := off) (b := 4) (by
      change off.toNat + 4 < 2 ^ 64
      omega)]
    change off.toNat + 4 + 4 ≤ 32
    omega
  simp only [SvmState.readU64, u64_add_assoc, h.response_readU32 off (by omega),
    h.response_readU32 (off + 4) hHi]

/-- **End-to-End Compiled Matcher + Compiled Core Off-Mark Reducing Close (`mode = 1`):**
    For a risk-reducing request (`mode = 1`), compiled `OracleAmmMatcher.oracleAmmQuoteBody` succeeds
    against available AMM inventory `ammInv`, producing positive `fillQty ≤ maxQty` and off-mark
    `execPrice` strictly within Core's divergence guard `coreMaxSlipNat markP imBps mmBps`.
    Compiled Core `validateMatcherHeader` and `validateMatcherLeg` accept the quote, and compiled
    `Core.Kernels.tradeCore` executes the reducing close (`allowWideClose = 0` or `1`) at that
    exact `(execPrice, fillQty)` — updating market OI/rawBasis by `fillQty` and closing/reducing the
    trader's leg even when pre-trade under-IM or below `minMm`! -/
theorem oracleAmm_and_tradeCore_reducing_offMark_exists
    {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed limitPrice : UInt64}
    {takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      1 takerIsLong isRamping sM st k feedP feedC)
    (hMode1 : let buying := isBuyingB 1 takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (sM.readU64 (dCtx + AmmOff.confMultBps)))
      let ammInv := sM.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := sM.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := sM.readU64 (dCtx + AmmOff.maxSkewBps)
      let redSp := sM.readU64 (dCtx + AmmOff.reduceSpreadBps)
      let effInv := if ammInv < maxInv then ammInv else maxInv
      let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
      let refP := redRef buying markP feedP pad
      let skew := redSkew isRamping rs maxSkew
      absDiffNat (reducingRawValue buying refP skew redSp).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat)
    (dCtxCore dCore mCore pL pS argsCore : Ptr) (qf : QuadFrame dCore mCore pL pS) {sC : SvmState}
    (hLink : ∀ (tM : SvmState),
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 1 takerIsLong isRamping sM = .ok () tM →
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf sM fData k) →
      0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat →
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat →
      (limitPrice ≠ 0 →
        ((if takerIsLong == 0 then (1 : UInt8) else 0) ≠ 0 → px ≤ limitPrice) ∧
        ((if takerIsLong == 0 then (1 : UInt8) else 0) = 0 → limitPrice ≤ px)) ∧
      ∃ HC : Mode1OffMarkHyps dCore mCore pL pS argsCore sC,
        HC.qty = fq ∧ HC.execPrice = px ∧ HC.M.markPrice = markP ∧ HC.M.imBps = imBps ∧
        HC.M.mmBps = mmBps ∧ HC.M.marketId = mid ∧
        HC.allowWide = (if limitPrice != 0 then 1 else 0) ∧
        (takerIsLong ≠ 0 → fData = pS ∧ HC.slotS = k) ∧
        (takerIsLong = 0 → fData = pL ∧ HC.slotL = k) ∧
        MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) :
    ∃ tM sPost,
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 1 takerIsLong isRamping sM = .ok () tM ∧
      MemStackOr sM tM (inSpan dCtx AmmOff.size) ∧
      MatcherCoreAgree dCtx dCtxCore fData mCore tM sC ∧
      Core.TradeAndLiqOps.validateMatcherHeader dCtxCore reqSeq sC = .ok () sC ∧
      Core.TradeAndLiqOps.validateMatcherLeg (dCtxCore + AmmOff.quotesBase) maxQty limitPrice
        (if takerIsLong == 0 then 1 else 0) sC = .ok (px, fq) sC ∧
      0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k ∧
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      tradeCore dCore mCore pL pS argsCore sC = .ok () sPost ∧
      MemStackOr sC sPost (QuadWall dCore mCore pL pS) ∧
      (Market.read sPost mCore).oiLong = (Market.read sC mCore).oiLong - fq ∧
      (Market.read sPost mCore).oiShort = (Market.read sC mCore).oiShort - fq := by
  obtain ⟨tM, hQuote, hMemM, hFillEq, hPosP, hMaxP, hDiv, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm HM hMdLt (fun _ => hMode1)
  have hFacts := amm_reducing_facts sM fData k 1 takerIsLong HM.hk HM.hRed
  have hFillPos : 0 < (tM.readU64 (dCtx + (AmmOff.quotesBase + 8))).toNat := by
    rw [hFillEq]
    simp only [execQty, ammInvOf, HM.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨HM.hq, HM.hmf⟩, hFacts.2⟩
  have hFillMax : (tM.readU64 (dCtx + (AmmOff.quotesBase + 8))).toNat ≤ maxQty.toNat := by
    rw [hFillEq]
    unfold execQty
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have hFillInv : (tM.readU64 (dCtx + (AmmOff.quotesBase + 8))).toNat ≤ ammInvOf sM fData k := by
    rw [hFillEq]
    unfold execQty
    exact Nat.min_le_right _ _
  obtain ⟨hLim, HC, hEqQ, hEqP, _, _, _, _, _, _, _, hAgree⟩ := hLink tM hQuote hFillEq ⟨hPosP, hMaxP⟩ hDiv
  have hPx := hAgree.response_readU64 AmmOff.quotesBase (by decide)
  have hFq := hAgree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hHdr := validateMatcherHeader_of_oracleAmm
    ((hAgree.response_readU32 AmmOff.magic (by decide)).trans hMag)
    ((hAgree.response_readU32 AmmOff.status (by decide)).trans hSt)
    ((hAgree.response_readU64 AmmOff.seq (by decide)).trans hSeq)
  have hLeg := validateMatcherLeg_of_oracleAmm (d := dCtxCore) (t := sC) (maxQty := maxQty)
    (limitPrice := limitPrice) (takerIsBuying := if takerIsLong == 0 then 1 else 0)
  rw [hPx, hFq] at hLeg
  have hLeg := hLeg ⟨hPosP, hMaxP⟩ ⟨hFillPos, hFillMax⟩ hLim
  obtain ⟨sPost, hCore, hWall, hPostM, _⟩ := tradeCore_mode1_offMark_exists qf HC
  have hOiL : (Market.read sPost mCore).oiLong =
      (Market.read sC mCore).oiLong - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    rw [hPostM, ← HC.cL.rm, ← hEqQ]
    simp [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hOiS : (Market.read sPost mCore).oiShort =
      (Market.read sC mCore).oiShort - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    rw [hPostM, ← HC.cL.rm, ← hEqQ]
    simp [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  exact ⟨tM, sPost, hQuote, hMemM, hAgree, hHdr, hLeg, hFillPos, hFillMax, hFillInv, hDiv,
    hCore, hWall, hOiL, hOiS⟩

/-- **End-to-End Compiled Matcher + Compiled Core Auto-Netted Reducing Close (`mode = 4`):**
    In `mode = 4` with `limitPrice = 0` (Core `allowWideClose = 0`), compiled `OracleAmmMatcher`
    unconditionally clamps `execPrice` to `markP ± (imBps - mmBps)` (no external feed/skew/spread
    bound required!), satisfies Core's `PErr.execPriceClamp` divergence guard, passes Core
    `validateMatcherHeader` and `validateMatcherLeg`, and succeeds end-to-end on compiled
    `Core.Kernels.tradeNettedCore`! -/
theorem oracleAmm_and_tradeNettedCore_reducing_offMark_exists
    {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64}
    {takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      4 takerIsLong isRamping sM st k feedP feedC)
    (dCtxCore dCore mCore pBuyer pSeller argsCore : Ptr)
    (qf : QuadFrame dCore mCore pSeller pBuyer) {sC : SvmState}
    (hLink : ∀ (tM : SvmState),
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 4 takerIsLong isRamping sM = .ok () tM →
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf sM fData k) →
      0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat →
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat →
      ∃ HC : NettedOffMarkHyps dCore mCore pBuyer pSeller argsCore sC,
        HC.qty = fq ∧ HC.execPrice = px ∧ HC.allowWide = 0 ∧ HC.M.markPrice = markP ∧
        HC.M.imBps = imBps ∧ HC.M.mmBps = mmBps ∧ HC.M.marketId = mid ∧
        (takerIsLong ≠ 0 → fData = pSeller ∧ HC.slotL = k) ∧
        (takerIsLong = 0 → fData = pBuyer ∧ HC.slotS = k) ∧
        MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) :
    ∃ tM sPost,
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 4 takerIsLong isRamping sM = .ok () tM ∧
      MemStackOr sM tM (inSpan dCtx AmmOff.size) ∧
      MatcherCoreAgree dCtx dCtxCore fData mCore tM sC ∧
      Core.TradeAndLiqOps.validateMatcherHeader dCtxCore reqSeq sC = .ok () sC ∧
      Core.TradeAndLiqOps.validateMatcherLeg (dCtxCore + AmmOff.quotesBase) maxQty 0
        (if takerIsLong != 0 then 1 else 0) sC = .ok (px, fq) sC ∧
      0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k ∧
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      tradeNettedCore dCore mCore pBuyer pSeller argsCore sC = .ok () sPost ∧
      MemStackOr sC sPost (QuadWall dCore mCore pSeller pBuyer) ∧
      (Market.read sPost mCore).oiLong = (Market.read sC mCore).oiLong - fq ∧
      (Market.read sPost mCore).oiShort = (Market.read sC mCore).oiShort - fq := by
  obtain ⟨tM, hQuote, hMemM, hFillEq, hPosP, hMaxP, hDiv, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm HM hMdLt (fun h => absurd h (by decide))
  have hFacts := amm_reducing_facts sM fData k 4 takerIsLong HM.hk HM.hRed
  have hFillPos : 0 < (tM.readU64 (dCtx + (AmmOff.quotesBase + 8))).toNat := by
    rw [hFillEq]
    simp only [execQty, ammInvOf, HM.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨HM.hq, HM.hmf⟩, hFacts.2⟩
  have hFillMax : (tM.readU64 (dCtx + (AmmOff.quotesBase + 8))).toNat ≤ maxQty.toNat := by
    rw [hFillEq]
    unfold execQty
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have hFillInv : (tM.readU64 (dCtx + (AmmOff.quotesBase + 8))).toNat ≤ ammInvOf sM fData k := by
    rw [hFillEq]
    unfold execQty
    exact Nat.min_le_right _ _
  obtain ⟨HC, hEqQ, hEqP, _, _, _, _, _, _, _, hAgree⟩ := hLink tM hQuote hFillEq ⟨hPosP, hMaxP⟩ hDiv
  have hPx := hAgree.response_readU64 AmmOff.quotesBase (by decide)
  have hFq := hAgree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hHdr := validateMatcherHeader_of_oracleAmm
    ((hAgree.response_readU32 AmmOff.magic (by decide)).trans hMag)
    ((hAgree.response_readU32 AmmOff.status (by decide)).trans hSt)
    ((hAgree.response_readU64 AmmOff.seq (by decide)).trans hSeq)
  have hLeg := validateMatcherLeg_of_oracleAmm (d := dCtxCore) (t := sC) (maxQty := maxQty)
    (limitPrice := 0) (takerIsBuying := if takerIsLong != 0 then 1 else 0)
  rw [hPx, hFq] at hLeg
  have hLeg := hLeg ⟨hPosP, hMaxP⟩ ⟨hFillPos, hFillMax⟩ (fun h => absurd rfl h)
  obtain ⟨sPost, hCore, hWall, hPostM, _⟩ := tradeNettedCore_reducing_offMark_exists qf HC
  have hOiL : (Market.read sPost mCore).oiLong =
      (Market.read sC mCore).oiLong - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    rw [hPostM, ← HC.cL.rm, ← hEqQ]
    simp [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hOiS : (Market.read sPost mCore).oiShort =
      (Market.read sC mCore).oiShort - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    rw [hPostM, ← HC.cL.rm, ← hEqQ]
    simp [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  exact ⟨tM, sPost, hQuote, hMemM, hAgree, hHdr, hLeg, hFillPos, hFillMax, hFillInv, hDiv,
    hCore, hWall, hOiL, hOiS⟩

end Percolator.Verify.TypedReduceOnlyOffMark

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyOffMark."
