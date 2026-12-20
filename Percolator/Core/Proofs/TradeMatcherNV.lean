import Percolator.Core.Proofs.TradeMatcher
import Percolator.Core.Proofs.TradeMatcherTailNV

/-!
# Percolator.Core.Proofs.TradeMatcherNV

Concrete offer-preparation, prefix, and final non-vacuity witness proofs for
Op 23 (`IxOp.tradeWithMatcher`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs (slotDirty)
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open LeanSVM.Verify.ChainLiveness (inSlotOwnerDataLen_disj_data_write)
open Percolator.Core.Proofs.TradeHelpers
open Percolator.Core.Proofs.TradeMatcherWitness
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot tradeCore_foot tradeNettedCore_foot mulDiv64CeilSat_foot TradeW SolventW
   prep_mkt ctx_cells cell_toNat wspan_range)
open Percolator.Verify.PromiseCoreMatcherFootprints
  (prep_slots matcherCpi_three_stack matcherCpi_single_stack)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
  (quad CallW LoopW callW_spans tail_rel fullB offered)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk witPolicy)

private theorem twm_prep_core {sPre s16 : SvmState} {d0Key pidPtr ixPtr d6 p6 next : Ptr}
    (hD6 : AccountView.dataPtr p6 = d6)
    (hMso : MemStackOr sPre s16 (fun _ => False))
    (h16C0 : s16.readU64 (STACK_MEM_HI - 576) = d0Key)
    (h16C8 : s16.readU64 (STACK_MEM_HI - 576 + 8) = pidPtr)
    (h16C16 : s16.readU64 (STACK_MEM_HI - 576 + 16) = ixPtr)
    (h16C24 : s16.readU64 (STACK_MEM_HI - 576 + 24) = STACK_MEM_HI - 104)
    (h16C32 : s16.readU64 (STACK_MEM_HI - 576 + 32) = STACK_MEM_HI - 520)
    (h16C40 : s16.readU64 (STACK_MEM_HI - 576 + 40) = 1)
    (hNonDup : isNonDupAcc p6 s16 = .ok true s16)
    (hWr : s16.readU8 (p6 + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : checkOwnedMagic p6 pidPtr MktOff.size MAGIC_MARKET PErr.invalidMagic s16 = .ok () s16)
    (hDex : readPubkey s16 (d6 + Market.dexOff) = readPubkey s16 d0Key)
    (hIxMode : (s16.writeU64 (STACK_MEM_HI - 104) p6).readU8 (ixPtr + 2) = 1)
    (hIxMaxQ : (s16.writeU64 (STACK_MEM_HI - 104) p6).readU64 (ixPtr + (2 + 2)) = 1)
    (hNext : ∀ u : SvmState, MemStackOr sPre u (fun _ => False) → AccountView.nextCursor p6 u = .ok next u) :
    ∃ sP0,
      prepMatcherOffersLoop p6 (STACK_MEM_HI - 576) 0 s16 = .ok next sP0 ∧
      MemStackOr sPre sP0 (fun _ => False) ∧
      sP0.readU64 (STACK_MEM_HI - 104) = p6 ∧
      sP0.stackSp = s16.stackSp ∧ sP0.cpiHandler = s16.cpiHandler ∧
      sP0.cpiBaselineMem = s16.cpiBaselineMem ∧ sP0.linkedCalleeProgs = s16.linkedCalleeProgs ∧
      sP0.txDataAllocated = s16.txDataAllocated ∧
      sP0.callerSlotPrivileges = s16.callerSlotPrivileges ∧
      sP0.callerSlotOrigDataLens = s16.callerSlotOrigDataLens ∧
      sP0.callerProgramId = s16.callerProgramId ∧ sP0.slot = s16.slot := by
  let mktArr : UInt64 := STACK_MEM_HI - 104
  let reqBuf : UInt64 := STACK_MEM_HI - 520
  let mid := s16.readU64 (d6 + Market.marketIdOff)
  let s17 := s16.writeU64 mktArr p6
  let v1 := s17.readU8 (ixPtr + (2 + 1))
  let v4 := s17.readU64 (ixPtr + (2 + 10))
  let adlL := s17.readU64 (d6 + Market.adlLongOff)
  let adlS := s17.readU64 (d6 + Market.adlShortOff)
  let curSlot := s17.readU64 (STACK_MEM_HI - 576 + 48)
  let st := s17.readU8 (d6 + Market.statusOff)
  let lastSlot := s17.readU64 (d6 + Market.lastOracleSlotOff)
  let maxStale := s17.readU64 (d6 + Market.maxStalenessOff)
  let v2 : UInt8 := (if st != STATUS_ACTIVE ||
      (decide (curSlot ≥ lastSlot) && decide (curSlot - lastSlot > maxStale))
    then 1 else 0) ||| (if decide (adlL < ADL_ONE) || decide (adlS < ADL_ONE) then 2 else 0) |||
    (if lastSlot == curSlot then 4 else 0)
  let s6 := (((((s17.writeU8 (reqBuf + 32) 1).writeU8 (reqBuf + 32 + 1) v1).writeU8
    (reqBuf + 32 + 2) v2).writeU64 (reqBuf + 32 + 8) mid).writeU64
    (reqBuf + 32 + 16) 1).writeU64 (reqBuf + 32 + 24) v4
  let mp := s6.readU64 (d6 + Market.markPriceOff)
  let s7 := s6.writeU64 (reqBuf + 32 + 32) mp
  let im := s7.readU64 (d6 + Market.imBpsOff)
  let mm := s7.readU64 (d6 + Market.mmBpsOff)
  let s8 := s7.writeU64 (reqBuf + 32 + 40) (im - mm)
  have hU64 {u : SvmState} {p q v : UInt64} (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU64 q v).readU64 p = u.readU64 p :=
    readU64_writeU64_disjoint_span u q p v hq hp (Or.elim h Or.inr Or.inl)
  have hMso17 : MemStackOr sPre s17 (fun _ => False) :=
    Percolator.Verify.PromiseCoreKernelFwd.so64 hMso mktArr p6 (by decide)
  have hMso6 : MemStackOr sPre s6 (fun _ => False) := by
    dsimp only [s6]
    iterate 3 refine Percolator.Verify.PromiseCoreKernelFwd.so64 ?_ _ _ (by decide)
    iterate 3 refine Percolator.Verify.PromiseCoreKernelFwd.so8 ?_ _ _ (by decide)
    exact hMso17
  have hMso7 : MemStackOr sPre s7 (fun _ => False) :=
    Percolator.Verify.PromiseCoreKernelFwd.so64 hMso6 _ _ (by decide)
  have hMso8 : MemStackOr sPre s8 (fun _ => False) :=
    Percolator.Verify.PromiseCoreKernelFwd.so64 hMso7 _ _ (by decide)
  have hReadPres (p : Ptr) (h1 : p.toNat + 8 ≤ (reqBuf + 32).toNat ∨ (reqBuf + 32 + 48).toNat ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) : s8.readU64 p = s17.readU64 p := by
    have h6 : s6.readU64 p = s17.readU64 p := by
      dsimp only [s6]
      have hd1 : p.toNat + 8 ≤ (reqBuf + 32 + 24).toNat ∨ (reqBuf + 32 + 24).toNat + 8 ≤ p.toNat := by
        have : (reqBuf + 32 + 24).toNat = (reqBuf + 32).toNat + 24 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      have hd2 : p.toNat + 8 ≤ (reqBuf + 32 + 16).toNat ∨ (reqBuf + 32 + 16).toNat + 8 ≤ p.toNat := by
        have : (reqBuf + 32 + 16).toNat = (reqBuf + 32).toNat + 16 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      have hd3 : p.toNat + 8 ≤ (reqBuf + 32 + 8).toNat ∨ (reqBuf + 32 + 8).toNat + 8 ≤ p.toNat := by
        have : (reqBuf + 32 + 8).toNat = (reqBuf + 32).toNat + 8 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      have hd4 : (reqBuf + 32 + 2).toNat < p.toNat ∨ p.toNat + 8 ≤ (reqBuf + 32 + 2).toNat := by
        have : (reqBuf + 32 + 2).toNat = (reqBuf + 32).toNat + 2 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      have hd5 : (reqBuf + 32 + 1).toNat < p.toNat ∨ p.toNat + 8 ≤ (reqBuf + 32 + 1).toNat := by
        have : (reqBuf + 32 + 1).toNat = (reqBuf + 32).toNat + 1 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      have hd6 : (reqBuf + 32).toNat < p.toNat ∨ p.toNat + 8 ≤ (reqBuf + 32).toNat := by
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      rw [hU64 hd1 hp (by decide), hU64 hd2 hp (by decide), hU64 hd3 hp (by decide),
        twm_readU64_writeU8 hd4 hp, twm_readU64_writeU8 hd5 hp, twm_readU64_writeU8 hd6 hp]
    have h7 : s7.readU64 p = s6.readU64 p := by
      have hd : p.toNat + 8 ≤ (reqBuf + 32 + 32).toNat ∨ (reqBuf + 32 + 32).toNat + 8 ≤ p.toNat := by
        have : (reqBuf + 32 + 32).toNat = (reqBuf + 32).toNat + 32 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      exact hU64 hd hp (by decide)
    have h8 : s8.readU64 p = s7.readU64 p := by
      have hd : p.toNat + 8 ≤ (reqBuf + 32 + 40).toNat ∨ (reqBuf + 32 + 40).toNat + 8 ≤ p.toNat := by
        have : (reqBuf + 32 + 40).toNat = (reqBuf + 32).toNat + 40 := by decide
        have : (reqBuf + 32 + 48).toNat = (reqBuf + 32).toNat + 48 := by decide
        omega
      exact hU64 hd hp (by decide)
    exact (h8.trans h7).trans h6
  have h17C40 : s17.readU64 (STACK_MEM_HI - 576 + 40) = 1 :=
    (hU64 (by decide) (by decide) (by decide)).trans h16C40
  have h17Arr : s17.readU64 mktArr = p6 := SvmState.readU64_writeU64_same _ _ _
  have h8C40 : s8.readU64 (STACK_MEM_HI - 576 + 40) = 1 :=
    (hReadPres (STACK_MEM_HI - 576 + 40) (by decide) (by decide)).trans h17C40
  have h8Arr : s8.readU64 mktArr = p6 :=
    (hReadPres mktArr (by decide) (by decide)).trans h17Arr
  have hLoopEnd : prepMatcherOffersLoop next (STACK_MEM_HI - 576) (0 + 1) s8 = .ok next s8 := by
    rw [prepMatcherOffersLoop]
    simp only [show (0 + 1 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte,
      Bind.bind, SolanaM.bind, loadU64, rawLoadU64, h8C40,
      show ¬ ((0 + 1 : UInt64) < 1) from by decide, ↓reduceIte, pure, SolanaM.pure]
  have hDist0 : checkDistinctMarketIdLoop mktArr mid 0 0 s16 = .ok () s16 := by
    rw [checkDistinctMarketIdLoop]
    simp
  have hEval : prepMatcherOffersLoop p6 (STACK_MEM_HI - 576) 0 s16 = .ok next s8 := by
    have hWrOk : (requireWritable p6) s16 = .ok () s16 := (requireWritable_ok_iff ..).mpr ⟨hWr, rfl⟩
    have hDexOk : Market.require_dex d6 d0Key PErr.dexMismatch s16 = .ok () s16 :=
      (Market.require_dex_ok_iff ..).mpr ⟨hDex, rfl⟩
    have hMidOk : Market.get_marketId d6 s16 = .ok mid s16 := rfl
    have hAdlL : Market.get_adlLong d6 s17 = .ok adlL s17 := rfl
    have hAdlS : Market.get_adlShort d6 s17 = .ok adlS s17 := rfl
    have hSt : Market.get_status d6 s17 = .ok st s17 := rfl
    have hLast : Market.get_lastOracleSlot d6 s17 = .ok lastSlot s17 := rfl
    have hMaxS : Market.get_maxStaleness d6 s17 = .ok maxStale s17 := rfl
    have hMp : Market.get_markPrice d6 s6 = .ok mp s6 := rfl
    have hIm : Market.get_imBps d6 s7 = .ok im s7 := rfl
    have hMm : Market.get_mmBps d6 s7 = .ok mm s7 := rfl
    have hM1 : s17.readU8 (ixPtr + 2) = 1 := hIxMode
    have hQ1 : s17.readU64 (ixPtr + (2 + 2)) = 1 := hIxMaxQ
    rw [prepMatcherOffersLoop]
    simp only [show (0 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte, Bind.bind]
    rw [solanaM_bind_ok (loadU64_ok (STACK_MEM_HI - 576) 40 s16), h16C40]
    rw [ite_eq_left (by decide : (0 : UInt64) < 1)]
    rw [solanaM_bind_ok (loadU64_zero_ok (STACK_MEM_HI - 576) s16), h16C0,
      solanaM_bind_ok (loadU64_ok (STACK_MEM_HI - 576) 8 s16), h16C8,
      solanaM_bind_ok (loadU64_ok (STACK_MEM_HI - 576) 16 s16), h16C16,
      solanaM_bind_ok (loadU64_ok (STACK_MEM_HI - 576) 24 s16), h16C24,
      solanaM_bind_ok (loadU64_ok (STACK_MEM_HI - 576) 32 s16), h16C32]
    rw [solanaM_bind_ok hNonDup, solanaM_bind_ok (require_succeeds _ _ s16 rfl),
      solanaM_bind_ok hWrOk, solanaM_bind_ok hOwn, hD6,
      solanaM_bind_ok hDexOk, solanaM_bind_ok hMidOk, solanaM_bind_ok hDist0]
    rw [show (0 : UInt64) * 8 = 0 from rfl, solanaM_bind_ok (storeU64_zero_ok mktArr p6 s16)]
    rw [show (2 : UInt64) + 0 * 18 = 2 from rfl,
      solanaM_bind_ok (loadU8_ok ixPtr 2 s17), hM1,
      solanaM_bind_ok (loadU8_ok ixPtr (2 + 1) s17),
      solanaM_bind_ok (loadU64_ok ixPtr (2 + 2) s17), hQ1,
      solanaM_bind_ok (loadU64_ok ixPtr (2 + 10) s17)]
    rw [solanaM_bind_ok (require_succeeds _ _ s17 (by decide :
      (((1 : UInt8) == 0 || (1 : UInt8) == 1 || (1 : UInt8) == 4) && decide ((1 : UInt64) > 0)) = true))]
    rw [show (0 : UInt64) * 48 = 0 from rfl, u64_add_0,
      solanaM_bind_ok hAdlL, solanaM_bind_ok hAdlS,
      solanaM_bind_ok (loadU64_ok (STACK_MEM_HI - 576) 48 s17),
      solanaM_bind_ok hSt, solanaM_bind_ok hLast, solanaM_bind_ok hMaxS]
    rw [solanaM_bind_ok (storeU8_zero_ok (reqBuf + 32) 1 s17),
      solanaM_bind_ok (storeU8_ok (reqBuf + 32) 1 v1 _),
      solanaM_bind_ok (storeU8_ok (reqBuf + 32) 2 v2 _),
      solanaM_bind_ok (storeU64_ok (reqBuf + 32) 8 mid _),
      solanaM_bind_ok (storeU64_ok (reqBuf + 32) 16 1 _),
      solanaM_bind_ok (storeU64_ok (reqBuf + 32) 24 v4 _),
      solanaM_bind_ok hMp,
      solanaM_bind_ok (storeU64_ok (reqBuf + 32) 32 mp s6),
      solanaM_bind_ok hIm, solanaM_bind_ok hMm,
      solanaM_bind_ok (storeU64_ok (reqBuf + 32) 40 (im - mm) s7),
      solanaM_bind_ok (hNext s8 hMso8)]
    exact hLoopEnd
  have hMeta : TwmMetaEq s8 s16 :=
    ((((((((TwmMetaEq.writeU64 ..).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU8 ..)).trans
      (TwmMetaEq.writeU8 ..)).trans (TwmMetaEq.writeU8 ..)).trans (TwmMetaEq.writeU64 ..)
  exact ⟨s8, hEval, hMso8, h8Arr, hMeta.1, hMeta.2.1, hMeta.2.2.1, hMeta.2.2.2.1, hMeta.2.2.2.2.1,
    hMeta.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2⟩

private theorem twm_build_ctx_step {sPre sClk : SvmState} {d0Key pidPtr ixPtr d3 : Ptr}
    (hClkMso : MemStackOr sPre sClk (fun _ => False)) :
    ∃ s16,
      (∀ {α : Type} (f : Ptr → Ptr → SolanaM α),
        ((stackAlloc 416).bind fun reqBuf =>
          (stackAlloc 56).bind fun ctxBuf =>
            (storeU8 reqBuf 0 2).bind fun _ =>
              (storeU8 reqBuf 1 1).bind fun _ =>
                (PortfolioHeader.get_capital d3).bind fun cap =>
                  (storeU64 reqBuf 8 cap).bind fun _ =>
                    (storeU64 reqBuf 16 1).bind fun _ =>
                      (storeU64 reqBuf 24 1).bind fun _ =>
                        (storeU64 ctxBuf 0 d0Key).bind fun _ =>
                          (storeU64 ctxBuf 8 pidPtr).bind fun _ =>
                            (storeU64 ctxBuf 16 ixPtr).bind fun _ =>
                              (storeU64 ctxBuf 24 (STACK_MEM_HI - 104)).bind fun _ =>
                                (storeU64 ctxBuf 32 reqBuf).bind fun _ =>
                                  (storeU64 ctxBuf 40 1).bind fun _ =>
                                    (storeU64 ctxBuf 48 1).bind fun _ =>
                                      f reqBuf ctxBuf) { sClk with stackSp := STACK_MEM_HI - 104 } =
          f (STACK_MEM_HI - 520) (STACK_MEM_HI - 576) s16) ∧
      MemStackOr sPre s16 (fun _ => False) ∧
      s16.stackSp = STACK_MEM_HI - 576 ∧ s16.cpiHandler = sClk.cpiHandler ∧
      s16.cpiBaselineMem = sClk.cpiBaselineMem ∧ s16.linkedCalleeProgs = sClk.linkedCalleeProgs ∧
      s16.txDataAllocated = sClk.txDataAllocated ∧
      s16.callerSlotPrivileges = sClk.callerSlotPrivileges ∧
      s16.callerSlotOrigDataLens = sClk.callerSlotOrigDataLens ∧
      s16.callerProgramId = sClk.callerProgramId ∧ s16.slot = sClk.slot ∧
      s16.readU64 (STACK_MEM_HI - 576) = d0Key ∧
      s16.readU64 (STACK_MEM_HI - 576 + 8) = pidPtr ∧
      s16.readU64 (STACK_MEM_HI - 576 + 16) = ixPtr ∧
      s16.readU64 (STACK_MEM_HI - 576 + 24) = STACK_MEM_HI - 104 ∧
      s16.readU64 (STACK_MEM_HI - 576 + 32) = STACK_MEM_HI - 520 ∧
      s16.readU64 (STACK_MEM_HI - 576 + 40) = 1 := by
  let mktArr : UInt64 := STACK_MEM_HI - 104
  let reqBuf : UInt64 := STACK_MEM_HI - 520
  let ctxBuf : UInt64 := STACK_MEM_HI - 576
  let sA := ({ sClk with stackSp := ctxBuf }.writeU8 reqBuf 2).writeU8 (reqBuf + 1) 1
  let cap := sA.readU64 (d3 + PortfolioHeader.capitalOff)
  let s16 := (((((((((sA.writeU64 (reqBuf + 8) cap).writeU64 (reqBuf + 16) 1).writeU64
    (reqBuf + 24) 1).writeU64 ctxBuf d0Key).writeU64 (ctxBuf + 8) pidPtr).writeU64
    (ctxBuf + 16) ixPtr).writeU64 (ctxBuf + 24) mktArr).writeU64
    (ctxBuf + 32) reqBuf).writeU64 (ctxBuf + 40) 1).writeU64 (ctxBuf + 48) 1
  have hA2 : stackAlloc 416 { sClk with stackSp := mktArr } = .ok reqBuf { sClk with stackSp := reqBuf } :=
    Percolator.Verify.PromiseCoreKernelFwd.allocAt reqBuf 416 416 _ (by decide) (by
      change mktArr.toNat = reqBuf.toNat + (416 : UInt64).toNat
      decide)
  have hA3 : stackAlloc 56 { sClk with stackSp := reqBuf } = .ok ctxBuf { sClk with stackSp := ctxBuf } :=
    Percolator.Verify.PromiseCoreKernelFwd.allocAt ctxBuf 56 56 _ (by decide) (by
      change reqBuf.toNat = ctxBuf.toNat + (56 : UInt64).toNat
      decide)
  have hCap : PortfolioHeader.get_capital d3 sA = .ok cap sA := rfl
  have hRun : ∀ {α : Type} (f : Ptr → Ptr → SolanaM α),
      ((stackAlloc 416).bind fun reqBuf =>
        (stackAlloc 56).bind fun ctxBuf =>
          (storeU8 reqBuf 0 2).bind fun _ =>
            (storeU8 reqBuf 1 1).bind fun _ =>
              (PortfolioHeader.get_capital d3).bind fun cap =>
                (storeU64 reqBuf 8 cap).bind fun _ =>
                  (storeU64 reqBuf 16 1).bind fun _ =>
                    (storeU64 reqBuf 24 1).bind fun _ =>
                      (storeU64 ctxBuf 0 d0Key).bind fun _ =>
                        (storeU64 ctxBuf 8 pidPtr).bind fun _ =>
                          (storeU64 ctxBuf 16 ixPtr).bind fun _ =>
                            (storeU64 ctxBuf 24 mktArr).bind fun _ =>
                              (storeU64 ctxBuf 32 reqBuf).bind fun _ =>
                                (storeU64 ctxBuf 40 1).bind fun _ =>
                                  (storeU64 ctxBuf 48 1).bind fun _ =>
                                    f reqBuf ctxBuf) { sClk with stackSp := mktArr } =
        f reqBuf ctxBuf s16 := by
    intro α f
    rw [solanaM_bind_ok hA2, solanaM_bind_ok hA3,
      solanaM_bind_ok (storeU8_zero_ok ..), solanaM_bind_ok (storeU8_ok ..),
      solanaM_bind_ok hCap,
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_zero_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..)]
  have hMsoA : MemStackOr sPre sA (fun _ => False) := by
    dsimp only [sA]
    refine Percolator.Verify.PromiseCoreKernelFwd.so8
      (Percolator.Verify.PromiseCoreKernelFwd.so8
        (Percolator.Verify.PromiseCoreKernelFwd.soSp hClkMso _) _ _ (by decide)) _ _ (by decide)
  have hMso16 : MemStackOr sPre s16 (fun _ => False) := by
    dsimp only [s16]
    iterate 10 refine Percolator.Verify.PromiseCoreKernelFwd.so64 ?_ _ _ (by decide)
    exact hMsoA
  have hMeta : TwmMetaEq s16 { sClk with stackSp := ctxBuf } :=
    (((((((((((TwmMetaEq.writeU64 ..).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)).trans
      (TwmMetaEq.writeU8 ..)).trans (TwmMetaEq.writeU8 ..)
  have hU64 {u : SvmState} {p q v : UInt64} (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU64 q v).readU64 p = u.readU64 p :=
    readU64_writeU64_disjoint_span u q p v hq hp (Or.elim h Or.inr Or.inl)
  refine ⟨s16, @hRun, hMso16, hMeta.1, hMeta.2.1, hMeta.2.2.1, hMeta.2.2.2.1, hMeta.2.2.2.2.1,
    hMeta.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s16]
    iterate 6 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [s16]
    iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [s16]
    iterate 4 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [s16]
    iterate 3 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [s16]
    iterate 2 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [s16]
    rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _

private theorem withCpi_fields {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hCpi : VerifyCpiHandler) :
    let s0 := serializeTxWithCpi c ms sg ix pid hCpi
    s0.mem = S.slots.sPre.mem ∧ s0.stackSp = STACK_MEM_HI ∧
    s0.cpiHandler = hCpi ∧ s0.cpiBaselineMem = none ∧
    s0.linkedCalleeProgs = [] ∧ s0.txDataAllocated = 0 ∧
    s0.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
    s0.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens ∧
    s0.callerProgramId = S.slots.sPre.callerProgramId ∧ s0.slot = c.slot := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem twm_prep_step {s16 : SvmState}
    (h16Mso : MemStackOr twmSetup.slots.sPre s16 (fun _ => False))
    (h16Rt : s16.stackSp = STACK_MEM_HI - 576 ∧ s16.cpiHandler = twmStub ∧ s16.cpiBaselineMem = none ∧
      s16.linkedCalleeProgs = [] ∧ s16.txDataAllocated = 0 ∧
      s16.callerSlotPrivileges = twmSetup.slots.sPre.callerSlotPrivileges ∧
      s16.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens ∧
      s16.callerProgramId = twmSetup.slots.sPre.callerProgramId ∧ s16.slot = 1)
    (h16C0 : s16.readU64 (STACK_MEM_HI - 576) = AccountView.keyPtr (twmSetup.slots.slotPtr 0))
    (h16C8 : s16.readU64 (STACK_MEM_HI - 576 + 8) = twmSetup.slots.progIdPtr)
    (h16C16 : s16.readU64 (STACK_MEM_HI - 576 + 16) = (TxBuilderAuto.ixSlice twmSetup.slots).ptr)
    (h16C24 : s16.readU64 (STACK_MEM_HI - 576 + 24) = STACK_MEM_HI - 104)
    (h16C32 : s16.readU64 (STACK_MEM_HI - 576 + 32) = STACK_MEM_HI - 520)
    (h16C40 : s16.readU64 (STACK_MEM_HI - 576 + 40) = 1) :
    ∃ sP,
      prepMatcherOffersLoop (twmSetup.slots.slotPtr 6) (STACK_MEM_HI - 576) 0 s16 =
        .ok (accPtr ACC_MEM_LO twmSetup.slots.specs 7) sP ∧
      sP.stackSp = STACK_MEM_HI - 576 ∧ sP.cpiHandler = twmStub ∧ sP.cpiBaselineMem = none ∧
      sP.linkedCalleeProgs = [] ∧ sP.txDataAllocated = 0 ∧
      sP.callerSlotPrivileges = twmSetup.slots.sPre.callerSlotPrivileges ∧
      sP.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens ∧
      sP.callerProgramId = twmSetup.slots.sPre.callerProgramId ∧ sP.slot = 1 ∧
      MemStackOr twmSetup.slots.sPre sP (fun _ => False) ∧
      sP.readU64 (STACK_MEM_HI - 104) = twmSetup.slots.slotPtr 6 := by
  let S := twmSetup
  let mktArr : UInt64 := STACK_MEM_HI - 104
  let reqBuf : UInt64 := STACK_MEM_HI - 520
  let ctxBuf : UInt64 := STACK_MEM_HI - 576
  have hv := S.slots.validInput
  have hSpecLen : S.slots.specs.length = 7 := twm_specs_len
  have hU64 {u : SvmState} {p q v : UInt64} (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU64 q v).readU64 p = u.readU64 p :=
    readU64_writeU64_disjoint_span u q p v hq hp (Or.elim h Or.inr Or.inl)
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h16Acc (a : Ptr) (ha : STACK_MEM_HI.toNat ≤ a.toNat) : s16.mem a = S.slots.sPre.mem a :=
    h16Mso a fun h => h.elim (fun lt => absurd lt (Nat.not_lt.mpr ha)) id
  have hInfo6 := S.slots.slot_info (i := ⟨6, by decide⟩) (twm_all_nonDup ⟨6, by decide⟩)
  have hp6Lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 6).toNat := hInfo6.1
  have hp6B : (S.slots.slotPtr 6).toNat + 88 + (S.slots.acct ⟨6, by decide⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo6.2.1
  have hP6Add (c : UInt64) (hc : c.toNat ≤ 88) :
      (S.slots.slotPtr 6 + c).toNat = (S.slots.slotPtr 6).toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h16NonDup6 : isNonDupAcc (S.slots.slotPtr 6) s16 = .ok true s16 := by
    unfold isNonDupAcc
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, pure, SolanaM.pure]
    have hEq : s16.readU8 (S.slots.slotPtr 6) = ABI.nonDupMarker :=
      (h16Acc _ (by omega)).trans (S.facts 6 (by decide)).marker
    simp only [hEq, beq_self_eq_true]
  have h16Wr6 : s16.readU8 (S.slots.slotPtr 6 + ABI.accIsWritableOffset) ≠ 0 := by
    have h2 := hP6Add ABI.accIsWritableOffset (by decide)
    have hEq : s16.readU8 (S.slots.slotPtr 6 + ABI.accIsWritableOffset) =
        S.slots.sPre.readU8 (S.slots.slotPtr 6 + ABI.accIsWritableOffset) :=
      h16Acc _ (by omega)
    exact fun h => (S.facts 6 (by decide)).writable_ne (S.metaWritable ⟨6, by decide⟩ rfl) (hEq.symm.trans h)
  have h16Own6 : checkOwnedMagic (S.slots.slotPtr 6) S.slots.progIdPtr MktOff.size MAGIC_MARKET
      PErr.invalidMagic s16 = .ok () s16 := by
    unfold checkOwnedMagic checkOwned checkMagic AccountView.readDataU32
    have hO : readPubkey s16 (AccountView.ownerPtr (S.slots.slotPtr 6)) = readPubkey s16 S.slots.progIdPtr := by
      have h40 := hP6Add 40 (by decide)
      have h40N : (40 : UInt64).toNat = 40 := rfl
      have h1 := readPubkey_eq_of_memEqRange (s1 := s16) (s2 := S.slots.sPre)
        (a := AccountView.ownerPtr (S.slots.slotPtr 6)) (by
          change (S.slots.slotPtr 6 + 40).toNat + 32 ≤ 2 ^ 64
          omega) fun x hx => h16Acc x (by
            have h1 := hx.1
            change (S.slots.slotPtr 6 + 40).toNat ≤ x.toNat at h1
            omega)
      have hAt := CpiCallerFrame.afterAccsPtr_toNat hv
      have hNw := hv.noWrap
      have h8N : (8 : UInt64).toNat = 8 := rfl
      have h8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO S.slots.specs) (b := 8) (by omega)
      have hI := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO S.slots.specs + 8)
        (b := UInt64.ofNat twmIx.size) (by omega)
      have h2 := readPubkey_eq_of_memEqRange (s1 := s16) (s2 := S.slots.sPre)
        (a := S.slots.progIdPtr) (by
          change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + UInt64.ofNat twmIx.size).toNat + 32 ≤ 2 ^ 64
          omega) fun x hx => h16Acc x (by
            have h1 := hx.1
            change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + UInt64.ofNat twmIx.size).toNat ≤ x.toNat at h1
            omega)
      rw [h1, h2]
      exact (S.facts 6 (by decide)).owned (by decide +kernel)
    have hL : s16.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) = MktOff.size := by
      have h80 := hP6Add ABI.accDataLenOffset (by decide)
      have h80N : ABI.accDataLenOffset.toNat = 80 := rfl
      have hPre : S.slots.sPre.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) = MktOff.size :=
        ((S.facts 6 (by decide)).dataLen.trans (congrArg UInt64.ofNat twm_acct_size6)).trans rfl
      exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
        h16Acc x (by
          have := hx.1
          omega)).trans hPre
    have hM : s16.readU32 (S.slots.dataPtr 6) = MAGIC_MARKET := by
      have h88 := hP6Add 88 (by decide)
      have h88N : (88 : UInt64).toNat = 88 := rfl
      have hSz6 := twm_acct_size6
      have hPre : S.slots.sPre.readU32 (S.slots.dataPtr 6) = MAGIC_MARKET := by
        have h0N : (0 : UInt64).toNat = 0 := rfl
        have h4 := (S.facts 6 (by decide)).readU32 0 (by omega)
        rw [u64_add_0] at h4
        exact h4.trans (by decide +kernel)
      exact (readU32_eq_of_memEqRange (by
        change (S.slots.slotPtr 6 + 88).toNat + 4 ≤ 2 ^ 64
        omega) fun x hx => h16Acc x (by
          have h1 := hx.1
          change (S.slots.slotPtr 6 + 88).toNat ≤ x.toNat at h1
          omega)).trans hPre
    simp only [Bind.bind, SolanaM.bind, (requireKeyEq_ok_iff ..).mpr ⟨hO, rfl⟩,
      AccountView.dataLen, rawLoadU64, hL, beq_self_eq_true, require_succeeds _ _ s16 rfl,
      rawLoadU32, u64_add_0,
      show S.slots.slotPtr 6 + ABI.accDataOffset = S.slots.dataPtr 6 from rfl, hM]
  have h16Dex6 : readPubkey s16 (S.slots.dataPtr 6 + Market.dexOff) =
      readPubkey s16 (AccountView.keyPtr (S.slots.slotPtr 0)) := by
    have hInfo0 := S.slots.slot_info (i := ⟨0, by decide⟩) (twm_all_nonDup ⟨0, by decide⟩)
    have hp0Lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 0).toNat := hInfo0.1
    have hp0B : (S.slots.slotPtr 0).toNat + 88 + (S.slots.acct ⟨0, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
    have h88 := hP6Add 88 (by decide)
    have h88N : (88 : UInt64).toNat = 88 := rfl
    have hSz6 := twm_acct_size6
    have hD6 : (S.slots.dataPtr 6).toNat = (S.slots.slotPtr 6 + 88).toNat := rfl
    have h16Off := u64_add_toNat_noWrap (a := S.slots.dataPtr 6) (b := Market.dexOff) (by
      have : Market.dexOff.toNat = 16 := rfl
      omega)
    have h1 := readPubkey_eq_of_memEqRange (s1 := s16) (s2 := S.slots.sPre)
      (a := S.slots.dataPtr 6 + Market.dexOff) (by
        have : Market.dexOff.toNat = 16 := rfl
        omega) fun x hx => h16Acc x (by
          have := hx.1
          omega)
    have h0Off := u64_add_toNat_noWrap (a := S.slots.slotPtr 0) (b := 8) (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have h2 := readPubkey_eq_of_memEqRange (s1 := s16) (s2 := S.slots.sPre)
      (a := AccountView.keyPtr (S.slots.slotPtr 0)) (by
        change (S.slots.slotPtr 0 + 8).toNat + 32 ≤ 2 ^ 64
        have : (8 : UInt64).toNat = 8 := rfl
        omega) fun x hx => h16Acc x (by
          have h1 := hx.1
          change (S.slots.slotPtr 0 + 8).toNat ≤ x.toNat at h1
          omega)
    have hK0 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) = wk 10 :=
      (S.facts 0 (by decide)).key
    have hM6 := (S.facts 6 (by decide)).readStruct (svm_codec Market) (by decide +kernel)
    rw [h1, h2, hK0]
    exact (congrArg Market.dex hM6).trans (by decide +kernel)
  let s17 := s16.writeU64 mktArr (S.slots.slotPtr 6)
  have h17Mso : MemStackOr S.slots.sPre s17 (fun _ => False) :=
    Percolator.Verify.PromiseCoreKernelFwd.so64 h16Mso mktArr (S.slots.slotPtr 6) (by decide)
  have h17Acc (a : Ptr) (ha : STACK_MEM_HI.toNat ≤ a.toNat) : s17.mem a = S.slots.sPre.mem a :=
    h17Mso a fun h => h.elim (fun lt => absurd lt (Nat.not_lt.mpr ha)) id
  have hIx17 (off : UInt64) (hoff : off.toNat < 20) :
      s17.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayRead twmIx off.toNat := by
    have hAt := CpiCallerFrame.afterAccsPtr_toNat hv
    have hNoW := hv.noWrap
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have h20N : (UInt64.ofNat twmIx.size).toNat = 20 := by
      rw [twmIx_size]
      rfl
    have h8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO S.slots.specs) (b := 8) (by omega)
    have hPtrEq : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
        (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat := rfl
    have hP := u64_add_toNat_noWrap (a := (TxBuilderAuto.ixSlice S.slots).ptr) (b := off) (by omega)
    exact (h17Acc _ (by omega)).trans (S.ixByte off (twmIx_size ▸ hoff))
  have hIxU64_17 (off : UInt64) (hoff : off.toNat + 8 ≤ 20) :
      s17.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayReadU64 twmIx off.toNat := by
    have hAt := CpiCallerFrame.afterAccsPtr_toNat hv
    have hNoW := hv.noWrap
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have h20N : (UInt64.ofNat twmIx.size).toNat = 20 := by
      rw [twmIx_size]
      rfl
    have h8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO S.slots.specs) (b := 8) (by omega)
    have hPtrEq : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
        (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat := rfl
    have hP := u64_add_toNat_noWrap (a := (TxBuilderAuto.ixSlice S.slots).ptr) (b := off) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => h17Acc x (by
      have := hx.1
      omega)).trans (S.ixWord off (twmIx_size ▸ hoff))
  have h17Mode : (s16.writeU64 (STACK_MEM_HI - 104) (S.slots.slotPtr 6)).readU8
      ((TxBuilderAuto.ixSlice S.slots).ptr + 2) = 1 :=
    (hIx17 2 (by decide)).trans (by decide +kernel)
  have h17MaxQ : (s16.writeU64 (STACK_MEM_HI - 104) (S.slots.slotPtr 6)).readU64
      ((TxBuilderAuto.ixSlice S.slots).ptr + (2 + 2)) = 1 :=
    (hIxU64_17 (2 + 2) (by decide)).trans (by decide +kernel)
  have hNext6 : ∀ u : SvmState, MemStackOr S.slots.sPre u (fun _ => False) →
      AccountView.nextCursor (S.slots.slotPtr 6) u = .ok (accPtr ACC_MEM_LO S.slots.specs 7) u := by
    intro u hU
    have hUAcc (a : Ptr) (ha : STACK_MEM_HI.toNat ≤ a.toNat) : u.mem a = S.slots.sPre.mem a :=
      hU a fun h => h.elim (fun lt => absurd lt (Nat.not_lt.mpr ha)) id
    have hN6 := hv.nextCursor_at (k := 6) (hSpecLen ▸ (by decide : 6 < 7))
    have hA := (nextCursor_ok_iff ..).mp hN6
    have h80 := hP6Add ABI.accDataLenOffset (by decide)
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
    rw [show u.readU8 (S.slots.slotPtr 6) = S.slots.sPre.readU8 (S.slots.slotPtr 6) from
      hUAcc _ (by omega)]
    rw [show u.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) from
      readU64_eq_of_memEqRange (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        omega) fun x hx => hUAcc x (by
          have := hx.1
          omega)]
    exact hA.2
  obtain ⟨sP0, hPostOk, hP0Mso, hP0Arr, hSp8, hHdl8, hBase8, hLink8, hAlloc8, hPriv8, hOrig8, hPid8, hSlot8⟩ :=
    twm_prep_core (sPre := S.slots.sPre) (s16 := s16) (d0Key := AccountView.keyPtr (S.slots.slotPtr 0))
      (pidPtr := S.slots.progIdPtr) (ixPtr := (TxBuilderAuto.ixSlice S.slots).ptr)
      (d6 := S.slots.dataPtr 6) (p6 := S.slots.slotPtr 6) (next := accPtr ACC_MEM_LO S.slots.specs 7)
      rfl h16Mso h16C0 h16C8 h16C16 h16C24 h16C32 h16C40 h16NonDup6 h16Wr6 h16Own6 h16Dex6
      h17Mode h17MaxQ hNext6
  exact ⟨sP0, hPostOk, hSp8.trans h16Rt.1, hHdl8.trans h16Rt.2.1, hBase8.trans h16Rt.2.2.1,
    hLink8.trans h16Rt.2.2.2.1, hAlloc8.trans h16Rt.2.2.2.2.1, hPriv8.trans h16Rt.2.2.2.2.2.1,
    hOrig8.trans h16Rt.2.2.2.2.2.2.1, hPid8.trans h16Rt.2.2.2.2.2.2.2.1,
    hSlot8.trans h16Rt.2.2.2.2.2.2.2.2, hP0Mso, hP0Arr⟩

private theorem twm_prefix_core {s0 sClk : SvmState} {p0 p1 p2 p3 p4 p5 p6 pidPtr : Ptr}
    {ix : LeanSVM.ByteSlice}
    (hIxLen : ix.len = UInt64.ofNat 20)
    (hParseIx : Input.parseIxOnly ACC_MEM_LO s0 = .ok (UInt64.ofNat 7, p0, ix, pidPtr) s0)
    (hIxB1 : s0.readU8 (ix.ptr + 1) = 1)
    (hUnpack : TradeWithMatcherPrefixAccs.unpack ACC_MEM_LO s0 = .ok (p0, p1, p2, p3, p4, p5, ix, pidPtr) s0)
    (hNext5 : AccountView.nextCursor p5 s0 = .ok p6 s0)
    (hSig2 : (requireSigner p2) s0 = .ok () s0)
    (hWr0 : (requireWritable p0) s0 = .ok () s0)
    (hWr1 : (requireWritable p1) s0 = .ok () s0)
    (hWr3 : (requireWritable p3) s0 = .ok () s0)
    (hWr5 : (requireWritable p5) s0 = .ok () s0)
    (hNe13 : requireKeyNe (AccountView.keyPtr p1) (AccountView.keyPtr p3) PErr.aliasedAccounts s0 = .ok () s0)
    (hOwn0 : checkOwnedMagic p0 pidPtr Dex.size MAGIC_DEX PErr.invalidMagic s0 = .ok () s0)
    (hOwn1 : checkOwnedMagic p1 pidPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s0 = .ok () s0)
    (hOwn3 : checkOwnedMagic p3 pidPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s0 = .ok () s0)
    (hDex1 : PortfolioHeader.require_dex (AccountView.dataPtr p1) (AccountView.keyPtr p0) PErr.dexMismatch s0 =
      .ok () s0)
    (hDex3 : PortfolioHeader.require_dex (AccountView.dataPtr p3) (AccountView.keyPtr p0) PErr.dexMismatch s0 =
      .ok () s0)
    (hOwner1 : PortfolioHeader.require_owner (AccountView.dataPtr p1) (AccountView.keyPtr p2)
      PErr.ownerMismatch s0 = .ok () s0)
    (hPkz0 : Percolator.Core.Kernels.pubkeyIsZero (PortfolioHeader.ptr_matcherCtx (AccountView.dataPtr p3)) s0 =
      .ok false s0)
    (hCtx3 : PortfolioHeader.require_matcherCtx (AccountView.dataPtr p3) (AccountView.keyPtr p5)
      PErr.invalidMatcher s0 = .ok () s0)
    (hExec4 : AccountView.isExecutable p4 s0 = .ok true s0)
    (hNe4P : requireKeyNe (AccountView.keyPtr p4) pidPtr PErr.invalidMatcher s0 = .ok () s0)
    (hOwn54 : requireKeyEq (AccountView.ownerPtr p5) (AccountView.keyPtr p4) PErr.invalidMatcher s0 = .ok () s0)
    (hDlen5 : AccountView.dataLen p5 s0 = .ok 32 s0)
    (hSeq0 : MatcherRetHeader.get_seq (AccountView.dataPtr p5) s0 = .ok 0 s0)
    (hClkOk : Core.Kernels.getClockSlot s0 = .ok 1 sClk) :
    handleTradeWithMatcher ACC_MEM_LO s0 =
      ((stackAlloc 64).bind fun mktArr =>
        (stackAlloc 416).bind fun reqBuf =>
          (stackAlloc 56).bind fun ctxBuf =>
            (storeU8 reqBuf 0 2).bind fun _ =>
              (storeU8 reqBuf 1 1).bind fun _ =>
                (PortfolioHeader.get_capital (AccountView.dataPtr p3)).bind fun cap =>
                  (storeU64 reqBuf 8 cap).bind fun _ =>
                    (storeU64 reqBuf 16 1).bind fun _ =>
                      (storeU64 reqBuf 24 1).bind fun _ =>
                        (storeU64 ctxBuf 0 (AccountView.keyPtr p0)).bind fun _ =>
                          (storeU64 ctxBuf 8 pidPtr).bind fun _ =>
                            (storeU64 ctxBuf 16 ix.ptr).bind fun _ =>
                              (storeU64 ctxBuf 24 mktArr).bind fun _ =>
                                (storeU64 ctxBuf 32 reqBuf).bind fun _ =>
                                  (storeU64 ctxBuf 40 1).bind fun _ =>
                                    (storeU64 ctxBuf 48 1).bind fun _ =>
                                      (prepMatcherOffersLoop p6 ctxBuf 0).bind fun afterMkts =>
                                        (cpiCallMatcher p4 p5 0 0 reqBuf
                                          (((32 + 1 * 48 : UInt64) <<< 8) ||| 1)).bind fun _ =>
                                          Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
                                            (AccountView.dataPtr p0) (AccountView.dataPtr p1)
                                            (AccountView.dataPtr p3) (AccountView.dataPtr p5)
                                            1 pidPtr ix.ptr afterMkts 0 ctxBuf mktArr 1) sClk := by
  unfold handleTradeWithMatcher
  simp only [Bind.bind]
  rw [solanaM_bind_ok hParseIx]
  dsimp only
  rw [hIxLen,
    solanaM_bind_ok (require_succeeds _ _ s0 (by decide :
      (decide (UInt64.ofNat 7 ≥ 7) && decide (UInt64.ofNat 20 ≥ 20)) = true)),
    solanaM_bind_ok (loadU8_ok ix.ptr 1 s0), hIxB1,
    show (1 : UInt8).toUInt64 = 1 from rfl,
    solanaM_bind_ok (require_succeeds _ _ s0 (by decide :
      (decide ((1 : UInt64) ≥ 1) && decide ((1 : UInt64) ≤ MAX_LEGS)) = true)),
    solanaM_bind_ok (require_succeeds _ _ s0 (by decide : decide (UInt64.ofNat 7 ≥ 6 + 1) = true)),
    solanaM_bind_ok (require_succeeds _ _ s0 (by decide : decide (UInt64.ofNat 20 ≥ 2 + 1 * 18) = true)),
    solanaM_bind_ok hUnpack]
  dsimp only
  rw [solanaM_bind_ok hNext5,
    solanaM_bind_ok hSig2, solanaM_bind_ok hWr0, solanaM_bind_ok hWr1, solanaM_bind_ok hWr3,
    solanaM_bind_ok hWr5, solanaM_bind_ok hNe13, solanaM_bind_ok hOwn0, solanaM_bind_ok hOwn1,
    solanaM_bind_ok hOwn3, solanaM_bind_ok hDex1, solanaM_bind_ok hDex3, solanaM_bind_ok hOwner1,
    solanaM_bind_ok hPkz0, Bool.not_false, solanaM_bind_ok (require_succeeds _ _ s0 rfl),
    solanaM_bind_ok hCtx3, solanaM_bind_ok hExec4, solanaM_bind_ok (require_succeeds _ _ s0 rfl),
    solanaM_bind_ok hNe4P, solanaM_bind_ok hOwn54, solanaM_bind_ok hDlen5,
    solanaM_bind_ok (require_succeeds _ _ s0 (by decide : decide ((32 : UInt64) ≥ 16 + 1 * 16) = true)),
    solanaM_bind_ok hSeq0, show (0 : UInt64) + 1 = 1 from rfl, solanaM_bind_ok hClkOk]
  have hNoExtra : ¬ (UInt64.ofNat 7 ≥ 7 + 1) := by decide
  have hTrail0 : (if UInt64.ofNat 7 > 6 + 1 then UInt64.ofNat 7 - (6 + 1) else 0) = 0 := by decide
  simp only [hNoExtra, ↓reduceIte, hTrail0, ← twmTail_eq_bind]

private theorem getClockSlot_meta {s0 sClk : SvmState} {v : UInt64}
    (hSp0 : s0.stackSp = STACK_MEM_HI)
    (hRun : LeanSVM.getClockSlot s0 = .ok v sClk) :
    TwmMetaEq sClk { s0 with stackSp := STACK_MEM_HI - 40 } := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at hRun
  have hA : stackAlloc 40 s0 = .ok (STACK_MEM_HI - 40) { s0 with stackSp := STACK_MEM_HI - 40 } :=
    Percolator.Verify.PromiseCoreKernelFwd.allocAt (STACK_MEM_HI - 40) 40 40 s0 (by decide) (by
      rw [hSp0]
      decide)
  simp only [Bind.bind, SolanaM.bind, hA, sysGetClock,
    show (STACK_MEM_HI - 40 == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte,
    rawLoadU64] at hRun
  obtain ⟨_, hEq⟩ := SvmStep.ok.inj hRun
  subst hEq
  exact ((((TwmMetaEq.writeU64 ..).trans (TwmMetaEq.writeU64 ..)).trans
    (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)).trans (TwmMetaEq.writeU64 ..)

private theorem twm_acct0_eq :
    twmSetup.slots.acct ⟨0, by decide⟩ = Percolator.Verify.PromiseCoreKernelFwd.wDex := rfl

private theorem twm_acct1_eq :
    twmSetup.slots.acct ⟨1, by decide⟩ = Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2 := rfl

private theorem twm_acct3_eq :
    twmSetup.slots.acct ⟨3, by decide⟩ = twmLpPfl := rfl

private theorem twm_acct5_eq :
    twmSetup.slots.acct ⟨5, by decide⟩ = twmCtxAcct := rfl

private theorem twm_p1_fields :
    (PortfolioHeader.readBytes (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data).dex = wk 10 ∧
    (PortfolioHeader.readBytes (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data).owner = wk 13 ∧
    byteArrayReadU32 (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data 0 = MAGIC_PORTFOLIO ∧
    (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).owner = wk 1 ∧
    (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data.size = PflOff.size.toNat := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

private theorem twm_p3_fields :
    (PortfolioHeader.readBytes twmLpPfl.data).dex = wk 10 ∧
    (PortfolioHeader.readBytes twmLpPfl.data).matcherCtx = wk 21 ∧
    byteArrayReadU32 twmLpPfl.data 0 = MAGIC_PORTFOLIO ∧
    twmLpPfl.owner = wk 1 ∧
    twmLpPfl.data.size = PflOff.size.toNat := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

private theorem twm_d0_fields :
    byteArrayReadU32 Percolator.Verify.PromiseCoreKernelFwd.wDex.data 0 = MAGIC_DEX ∧
    Percolator.Verify.PromiseCoreKernelFwd.wDex.owner = wk 1 ∧
    Percolator.Verify.PromiseCoreKernelFwd.wDex.data.size = Dex.size.toNat := by
  refine ⟨by decide +kernel, rfl, by decide +kernel⟩

private theorem twm_prefix_step :
    ∃ sClk,
      handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) =
        ((stackAlloc 64).bind fun mktArr =>
          (stackAlloc 416).bind fun reqBuf =>
            (stackAlloc 56).bind fun ctxBuf =>
              (storeU8 reqBuf 0 2).bind fun _ =>
                (storeU8 reqBuf 1 1).bind fun _ =>
                  (PortfolioHeader.get_capital (twmSetup.slots.dataPtr 3)).bind fun cap =>
                    (storeU64 reqBuf 8 cap).bind fun _ =>
                      (storeU64 reqBuf 16 1).bind fun _ =>
                        (storeU64 reqBuf 24 1).bind fun _ =>
                          (storeU64 ctxBuf 0 (AccountView.keyPtr (twmSetup.slots.slotPtr 0))).bind fun _ =>
                            (storeU64 ctxBuf 8 twmSetup.slots.progIdPtr).bind fun _ =>
                              (storeU64 ctxBuf 16 (TxBuilderAuto.ixSlice twmSetup.slots).ptr).bind fun _ =>
                                (storeU64 ctxBuf 24 mktArr).bind fun _ =>
                                  (storeU64 ctxBuf 32 reqBuf).bind fun _ =>
                                    (storeU64 ctxBuf 40 1).bind fun _ =>
                                      (storeU64 ctxBuf 48 1).bind fun _ =>
                                        (prepMatcherOffersLoop (twmSetup.slots.slotPtr 6) ctxBuf 0).bind
                                          fun afterMkts =>
                                          (cpiCallMatcher (twmSetup.slots.slotPtr 4) (twmSetup.slots.slotPtr 5)
                                            0 0 reqBuf (((32 + 1 * 48 : UInt64) <<< 8) ||| 1)).bind fun _ =>
                                            Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
                                              (twmSetup.slots.dataPtr 0) (twmSetup.slots.dataPtr 1)
                                              (twmSetup.slots.dataPtr 3) (twmSetup.slots.dataPtr 5)
                                              1 twmSetup.slots.progIdPtr (TxBuilderAuto.ixSlice twmSetup.slots).ptr
                                              afterMkts 0 ctxBuf mktArr 1) sClk ∧
      sClk.stackSp = STACK_MEM_HI - 40 ∧
      sClk.cpiHandler = twmStub ∧ sClk.cpiBaselineMem = none ∧
      sClk.linkedCalleeProgs = [] ∧ sClk.txDataAllocated = 0 ∧
      sClk.callerSlotPrivileges = twmSetup.slots.sPre.callerSlotPrivileges ∧
      sClk.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens ∧
      sClk.callerProgramId = twmSetup.slots.sPre.callerProgramId ∧ sClk.slot = 1 ∧
      MemStackOr twmSetup.slots.sPre sClk (fun _ => False) := by
  let S := twmSetup
  let s0 := serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub
  have hv := validInput_with_cpi S twmStub
  have hSpecLen : S.slots.specs.length = 7 := twm_specs_len
  have hF := withCpi_fields S twmStub
  have hMem0 : s0.mem = S.slots.sPre.mem := hF.1
  have hSp0 : s0.stackSp = STACK_MEM_HI := hF.2.1
  have hHdl0 : s0.cpiHandler = twmStub := hF.2.2.1
  have hBase0 : s0.cpiBaselineMem = none := hF.2.2.2.1
  have hLink0 : s0.linkedCalleeProgs = [] := hF.2.2.2.2.1
  have hAlloc0 : s0.txDataAllocated = 0 := hF.2.2.2.2.2.1
  have hPriv0 : s0.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hF.2.2.2.2.2.2.1
  have hOrig0 : s0.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := hF.2.2.2.2.2.2.2.1
  have hPid0 : s0.callerProgramId = S.slots.sPre.callerProgramId := hF.2.2.2.2.2.2.2.2.1
  have hSlot0 : s0.slot = 1 := hF.2.2.2.2.2.2.2.2.2
  have hR8 : ∀ p, s0.readU8 p = S.slots.sPre.readU8 p := fun p => congrFun hMem0 p
  have hR32 : ∀ p, s0.readU32 p = S.slots.sPre.readU32 p := fun p => by
    unfold SvmState.readU32
    simp only [hMem0]
  have hR64 : ∀ p, s0.readU64 p = S.slots.sPre.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32
    simp only [hMem0]
  have hRPk : ∀ p, readPubkey s0 p = readPubkey S.slots.sPre p := fun p => by
    unfold readPubkey
    simp only [hR64]
  have hParseIx : Input.parseIxOnly ACC_MEM_LO s0 =
      .ok (UInt64.ofNat S.slots.specs.length, S.slots.slotPtr 0, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) s0 :=
    hv.parseIxOnly_valid
  have hUnpack : TradeWithMatcherPrefixAccs.unpack ACC_MEM_LO s0 =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
        S.slots.slotPtr 4, S.slots.slotPtr 5, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) s0 :=
    twm_unpack_ok.run
  have hNext5 : AccountView.nextCursor (S.slots.slotPtr 5) s0 = .ok (S.slots.slotPtr 6) s0 :=
    hv.nextCursor_at (k := 5) (hSpecLen ▸ (by decide : 5 < 7))
  have hIxB1 : s0.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 1 := by
    rw [hR8]
    exact (S.ixByte 1 (twmIx_size ▸ (by decide : (1 : UInt64).toNat < 20))).trans (by decide +kernel)
  have hSig2 : s0.readU8 (S.slots.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 := by
    rw [hR8]
    exact (S.facts 2 (by decide)).signer_ne (by decide)
  have hWr (i : Nat) (hi : i < 7) (hw : twmMetas[i].isWritable = true) :
      s0.readU8 (S.slots.slotPtr i + ABI.accIsWritableOffset) ≠ 0 := by
    rw [hR8]
    exact (S.facts i hi).writable_ne (S.metaWritable ⟨i, hi⟩ hw)
  have hOwn (i : Nat) (hi : i < 7) (ho : (S.slots.acct ⟨i, hi⟩).owner = wk 1) :
      readPubkey s0 (AccountView.ownerPtr (S.slots.slotPtr i)) = readPubkey s0 S.slots.progIdPtr := by
    simp only [hRPk]
    exact (S.facts i hi).owned ho
  have hLen (i : Nat) (hi : i < 7) (sz : UInt64) (hs : (S.slots.acct ⟨i, hi⟩).data.size = sz.toNat) :
      s0.readU64 (S.slots.slotPtr i + ABI.accDataLenOffset) = sz := by
    rw [hR64]
    exact ((S.facts i hi).dataLen.trans (congrArg UInt64.ofNat hs)).trans (UInt64.ofNat_toNat)
  have hMag (i : Nat) (hi : i < 7) (mg : UInt32)
      (hs : 4 ≤ (S.slots.acct ⟨i, hi⟩).data.size) (hm : byteArrayReadU32 (S.slots.acct ⟨i, hi⟩).data 0 = mg) :
      s0.readU32 (S.slots.dataPtr i) = mg := by
    rw [hR32]
    have h4 := (S.facts i hi).readU32 0 hs
    rw [u64_add_0] at h4
    exact h4.trans hm
  have hCheckOwnMag (i : Nat) (hi : i < 7) (sz : UInt64) (mg : UInt32)
      (ho : (S.slots.acct ⟨i, hi⟩).owner = wk 1)
      (hs : (S.slots.acct ⟨i, hi⟩).data.size = sz.toNat)
      (h4 : 4 ≤ sz.toNat) (hm : byteArrayReadU32 (S.slots.acct ⟨i, hi⟩).data 0 = mg) :
      checkOwnedMagic (S.slots.slotPtr i) S.slots.progIdPtr sz mg PErr.invalidMagic s0 = .ok () s0 := by
    unfold checkOwnedMagic checkOwned checkMagic AccountView.readDataU32
    have hM := hMag i hi mg (hs ▸ h4) hm
    simp only [Bind.bind, SolanaM.bind, (requireKeyEq_ok_iff ..).mpr ⟨hOwn i hi ho, rfl⟩,
      AccountView.dataLen, rawLoadU64, hLen i hi sz hs, beq_self_eq_true,
      require_succeeds _ _ s0 rfl, rawLoadU32, u64_add_0,
      show S.slots.slotPtr i + ABI.accDataOffset = S.slots.dataPtr i from rfl, hM]
  have hK0 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) = wk 10 :=
    (S.facts 0 (by decide)).key
  have hK2 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)) = wk 13 :=
    (S.facts 2 (by decide)).key
  have hK4 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 4)) = wk 20 :=
    (S.facts 4 (by decide)).key
  have hK5 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 5)) = wk 21 :=
    (S.facts 5 (by decide)).key
  have hKeyNe13 : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 1)) ≠
      readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 3)) := by
    simp only [hRPk]
    have h1 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) = wk 12 :=
      (S.facts 1 (by decide)).key
    have h3 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 3)) = wk 14 :=
      (S.facts 3 (by decide)).key
    rw [h1, h3]
    decide
  have hKeyNe4P : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 4)) ≠
      readPubkey s0 S.slots.progIdPtr := by
    simp only [hRPk]
    rw [hK4, S.slots.lift_progId]
    decide
  have hP1 := (S.facts 1 (by decide)).readStruct (svm_codec PortfolioHeader) (by
    rw [twm_acct1_eq, twm_p1_fields.2.2.2.2]
    decide)
  have hP3 := (S.facts 3 (by decide)).readStruct (svm_codec PortfolioHeader) (by
    rw [twm_acct3_eq, twm_p3_fields.2.2.2.2]
    decide)
  have hReqDex1 : readPubkey s0 (S.slots.dataPtr 1 + PortfolioHeader.dexOff) =
      readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 0)) := by
    simp only [hRPk, hK0]
    exact (congrArg PortfolioHeader.dex hP1).trans (by
      rw [twm_acct1_eq]
      exact twm_p1_fields.1)
  have hReqDex3 : readPubkey s0 (S.slots.dataPtr 3 + PortfolioHeader.dexOff) =
      readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 0)) := by
    simp only [hRPk, hK0]
    exact (congrArg PortfolioHeader.dex hP3).trans (by
      rw [twm_acct3_eq]
      exact twm_p3_fields.1)
  have hReqOwn1 : readPubkey s0 (S.slots.dataPtr 1 + PortfolioHeader.ownerOff) =
      readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 2)) := by
    simp only [hRPk, hK2]
    exact (congrArg PortfolioHeader.owner hP1).trans (by
      rw [twm_acct1_eq]
      exact twm_p1_fields.2.1)
  have hReqCtx3 : readPubkey s0 (S.slots.dataPtr 3 + PortfolioHeader.matcherCtxOff) =
      readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 5)) := by
    simp only [hRPk, hK5]
    exact (congrArg PortfolioHeader.matcherCtx hP3).trans (by
      rw [twm_acct3_eq]
      exact twm_p3_fields.2.1)
  have hCtx3Nz : readPubkey s0 (S.slots.dataPtr 3 + PortfolioHeader.matcherCtxOff) ≠ Pubkey.zero := by
    rw [hReqCtx3, hRPk, hK5]
    decide
  have hValid4 := hv.slotsValid 4 (twm_specs_len ▸ (by decide : 4 < 7))
  have hDup4 := twm_spec4_info.1
  unfold ValidAccSlot at hValid4
  simp only [hDup4, Bool.false_eq_true, ↓reduceIte] at hValid4
  have hExec4 : s0.readU8 (S.slots.slotPtr 4 + ABI.accIsExecutableOffset) ≠ 0 :=
    hValid4.2.2.2.1 ▸ twm_spec4_info.2
  have hOwn54 : readPubkey s0 (AccountView.ownerPtr (S.slots.slotPtr 5)) =
      readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 4)) := by
    simp only [hRPk, hK4]
    exact (S.facts 5 (by decide)).owner.trans (by
      rw [twm_acct5_eq]
      rfl)
  have hPreSeq : s0.readU64 (S.slots.dataPtr 5 + MatcherRetHeader.seqOff) = 0 := by
    rw [hR64]
    have hSz5 := twm_acct_size5
    exact ((S.facts 5 (by decide)).readU64 8 (hSz5.symm ▸ (by decide : (8 : UInt64).toNat + 8 ≤ 32))).trans (by
      rw [twm_acct5_eq]
      decide +kernel)
  have hPkz0 : Percolator.Core.Kernels.pubkeyIsZero (S.slots.dataPtr 3 + PortfolioHeader.matcherCtxOff) s0 =
      .ok false s0 :=
    (PeelFrameAuto.pubkeyIsZero_ok_iff ..).mpr ⟨(decide_eq_false hCtx3Nz).symm, rfl⟩
  have hExecCheck : AccountView.isExecutable (S.slots.slotPtr 4) s0 = .ok true s0 := by
    unfold AccountView.isExecutable
    have hBne : (s0.readU8 (S.slots.slotPtr 4 + ABI.accIsExecutableOffset) != 0) = true :=
      bne_iff_ne.mpr hExec4
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, pure, SolanaM.pure, hBne]
  have hDlenCheck : AccountView.dataLen (S.slots.slotPtr 5) s0 = .ok 32 s0 := by
    unfold AccountView.dataLen
    simp only [rawLoadU64, hLen 5 (by decide) 32 twm_acct_size5]
  have hSeqGet : MatcherRetHeader.get_seq (S.slots.dataPtr 5) s0 = .ok 0 s0 := by
    unfold MatcherRetHeader.get_seq
    simp only [loadU64, rawLoadU64, hPreSeq]
  have hClkBounds : MathSpecs.StackRoom s0 41 := by
    unfold MathSpecs.StackRoom
    rw [hSp0]
    decide
  have hClkAlign : s0.stackSp.toNat % 8 = 0 := by
    rw [hSp0]
    decide
  obtain ⟨_, sClk, stClk, rfl, spClk⟩ := TxForward.fwd_getClockSlot s0 hClkBounds hClkAlign
  have hClkOk : Core.Kernels.getClockSlot s0 = .ok s0.slot sClk :=
    Percolator.Verify.PromiseCoreKernelFwd.clock_eq stClk.run
  have hClkSlot0 : s0.slot = 1 := hSlot0
  have hClkMeta := getClockSlot_meta hSp0 stClk.run
  have hClkMso : MemStackOr S.slots.sPre sClk (fun _ => False) :=
    fun a ha => (stClk.mem a ha).trans (congrFun hMem0 a)
  have hClkSp : sClk.stackSp = STACK_MEM_HI - 40 := spClk.trans (congrArg (· - 40) hSp0)
  have hIxLen20 : (TxBuilderAuto.ixSlice S.slots).len = UInt64.ofNat 20 :=
    congrArg UInt64.ofNat twmIx_size
  have hParseIx7 : Input.parseIxOnly ACC_MEM_LO s0 =
      .ok (UInt64.ofNat 7, S.slots.slotPtr 0, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) s0 := by
    rw [← hSpecLen]
    exact hParseIx
  have hClkOk1 : Core.Kernels.getClockSlot s0 = .ok 1 sClk := by
    rw [← hClkSlot0]
    exact hClkOk
  have hRun := twm_prefix_core (ix := TxBuilderAuto.ixSlice S.slots) (p0 := S.slots.slotPtr 0)
    (p1 := S.slots.slotPtr 1) (p2 := S.slots.slotPtr 2) (p3 := S.slots.slotPtr 3)
    (p4 := S.slots.slotPtr 4) (p5 := S.slots.slotPtr 5) (p6 := S.slots.slotPtr 6)
    (pidPtr := S.slots.progIdPtr)
    hIxLen20 hParseIx7 hIxB1 hUnpack hNext5
    ((requireSigner_ok_iff ..).mpr ⟨hSig2, rfl⟩)
    ((requireWritable_ok_iff ..).mpr ⟨hWr 0 (by decide) rfl, rfl⟩)
    ((requireWritable_ok_iff ..).mpr ⟨hWr 1 (by decide) rfl, rfl⟩)
    ((requireWritable_ok_iff ..).mpr ⟨hWr 3 (by decide) rfl, rfl⟩)
    ((requireWritable_ok_iff ..).mpr ⟨hWr 5 (by decide) rfl, rfl⟩)
    ((requireKeyNe_ok_iff ..).mpr ⟨hKeyNe13, rfl⟩)
    (hCheckOwnMag 0 (by decide) Dex.size MAGIC_DEX
      (twm_acct0_eq.symm ▸ twm_d0_fields.2.1) (twm_acct0_eq.symm ▸ twm_d0_fields.2.2)
      (by decide) (twm_acct0_eq.symm ▸ twm_d0_fields.1))
    (hCheckOwnMag 1 (by decide) PflOff.size MAGIC_PORTFOLIO
      (twm_acct1_eq.symm ▸ twm_p1_fields.2.2.2.1) (twm_acct1_eq.symm ▸ twm_p1_fields.2.2.2.2)
      (by decide) (twm_acct1_eq.symm ▸ twm_p1_fields.2.2.1))
    (hCheckOwnMag 3 (by decide) PflOff.size MAGIC_PORTFOLIO
      (twm_acct3_eq.symm ▸ twm_p3_fields.2.2.2.1) (twm_acct3_eq.symm ▸ twm_p3_fields.2.2.2.2)
      (by decide) (twm_acct3_eq.symm ▸ twm_p3_fields.2.2.1))
    ((PortfolioHeader.require_dex_ok_iff ..).mpr ⟨hReqDex1, rfl⟩)
    ((PortfolioHeader.require_dex_ok_iff ..).mpr ⟨hReqDex3, rfl⟩)
    ((PortfolioHeader.require_owner_ok_iff ..).mpr ⟨hReqOwn1, rfl⟩)
    (by
      rw [PortfolioHeader.ptr_matcherCtx]
      exact hPkz0)
    ((PortfolioHeader.require_matcherCtx_ok_iff ..).mpr ⟨hReqCtx3, rfl⟩)
    hExecCheck
    ((requireKeyNe_ok_iff ..).mpr ⟨hKeyNe4P, rfl⟩)
    ((requireKeyEq_ok_iff ..).mpr ⟨hOwn54, rfl⟩)
    hDlenCheck hSeqGet hClkOk1
  rw [show AccountView.dataPtr (S.slots.slotPtr 0) = twmSetup.slots.dataPtr 0 from rfl,
    show AccountView.dataPtr (S.slots.slotPtr 1) = twmSetup.slots.dataPtr 1 from rfl,
    show AccountView.dataPtr (S.slots.slotPtr 3) = twmSetup.slots.dataPtr 3 from rfl,
    show AccountView.dataPtr (S.slots.slotPtr 5) = twmSetup.slots.dataPtr 5 from rfl] at hRun
  exact ⟨sClk, hRun, hClkSp, hClkMeta.2.1.trans hHdl0, hClkMeta.2.2.1.trans hBase0,
    hClkMeta.2.2.2.1.trans hLink0, hClkMeta.2.2.2.2.1.trans hAlloc0,
    hClkMeta.2.2.2.2.2.1.trans hPriv0, hClkMeta.2.2.2.2.2.2.1.trans hOrig0,
    hClkMeta.2.2.2.2.2.2.2.1.trans hPid0, hClkMeta.2.2.2.2.2.2.2.2.trans hSlot0, hClkMso⟩

private theorem twm_witness :
    ∃ t,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) = .ok () t ∧
      (Market.read t (twmSetup.slots.dataPtr 6)).oiLong = 1 ∧
      (Market.read t (twmSetup.slots.dataPtr 6)).activeLegs = 2 := by
  have hRoute : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) =
      handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) :=
    dispatch_route_op_cpi (pid := wk 1) (hCpi := twmStub) twmSetup.bounds (by decide)
  rw [hRoute]
  obtain ⟨sClk, hPref, hClkSp, hHdlC, hBaseC, hLinkC, hAllocC, hPrivC, hOrigC, hPidC, hSlotC, hClkMso⟩ :=
    twm_prefix_step
  rw [hPref]
  obtain ⟨s16, hBuildOk, h16Mso, hSp16, hHdl16, hBase16, hLink16, hAlloc16, hPriv16, hOrig16,
    hPid16, hSlot16, h16C0, h16C8, h16C16, h16C24, h16C32, h16C40⟩ :=
    twm_build_ctx_step (sPre := twmSetup.slots.sPre) (sClk := sClk)
      (d0Key := AccountView.keyPtr (twmSetup.slots.slotPtr 0))
      (pidPtr := twmSetup.slots.progIdPtr) (ixPtr := (TxBuilderAuto.ixSlice twmSetup.slots).ptr)
      (d3 := twmSetup.slots.dataPtr 3) hClkMso
  have h16Rt : s16.stackSp = STACK_MEM_HI - 576 ∧ s16.cpiHandler = twmStub ∧ s16.cpiBaselineMem = none ∧
      s16.linkedCalleeProgs = [] ∧ s16.txDataAllocated = 0 ∧
      s16.callerSlotPrivileges = twmSetup.slots.sPre.callerSlotPrivileges ∧
      s16.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens ∧
      s16.callerProgramId = twmSetup.slots.sPre.callerProgramId ∧ s16.slot = 1 :=
    ⟨hSp16, hHdl16.trans hHdlC, hBase16.trans hBaseC, hLink16.trans hLinkC,
      hAlloc16.trans hAllocC, hPriv16.trans hPrivC, hOrig16.trans hOrigC,
      hPid16.trans hPidC, hSlot16.trans hSlotC⟩
  have hA1 : stackAlloc 64 sClk = .ok (STACK_MEM_HI - 104) { sClk with stackSp := STACK_MEM_HI - 104 } :=
    Percolator.Verify.PromiseCoreKernelFwd.allocAt (STACK_MEM_HI - 104) 64 64 sClk (by decide) (by
      rw [hClkSp]
      decide)
  rw [solanaM_bind_ok hA1, hBuildOk]
  obtain ⟨sP, hPrepOk, hSpP, hHdlP, hBaseP, hLinkP, hAllocP, hPrivP, hOrigP, _, hSlotP, hMsoP, hArr0P⟩ :=
    twm_prep_step h16Mso h16Rt h16C0 h16C8 h16C16 h16C24 h16C32 h16C40
  rw [solanaM_bind_ok hPrepOk]
  obtain ⟨sC, hCpiOk, hSpC, hSlotC', hRetC, hOutC, hStkC⟩ :=
    twm_cpi_step hSpP hHdlP hBaseP hLinkP hAllocP hPrivP hOrigP hSlotP hMsoP
  rw [solanaM_bind_ok hCpiOk]
  obtain ⟨t, hTailOk, hOi, hLegs⟩ := twm_tail_step hSpC hSlotC' hRetC hOutC hStkC hArr0P
  exact ⟨t, hTailOk, hOi, hLegs⟩

theorem tradeWithMatcherAuthSolvencyAndFrameNV_proved : TradeWithMatcherAuthSolvencyAndFrameNV := by
  let dex : Pubkey := wk 10
  let takerPfl : Pubkey := wk 12
  let takerOwner : Pubkey := wk 13
  let lpPfl : Pubkey := wk 14
  let matcherProg : Pubkey := wk 20
  let matcherCtx : Pubkey := wk 21
  let mkt : Pubkey := wk 11
  let pid : Pubkey := wk 1
  have hS : LocalTxSetup twmChain twmMetas [takerOwner] twmIx pid := twmSetup
  have hFunded : ExitViewAuto.Funded twmChain twmMetas := by
    unfold ExitViewAuto.Funded
    decide +kernel
  have hLive : Live twmChain twmMetas := hFunded.existing
  obtain ⟨t, hRun, hOiT, hLegsT⟩ := twm_witness
  have hOk : coreOkWithCpi twmChain pid twmMetas [takerOwner] twmIx twmStub = true :=
    coreOkWithCpi_true_iff.mpr ⟨t, hRun⟩
  have hExec : runCoreWithCpi twmChain pid twmMetas [takerOwner] twmIx twmStub =
      commitTx twmChain twmMetas [takerOwner] t := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    dsimp only
    rw [hRun]
  obtain ⟨_, _, _, _, _, _, _, d', pT', pL', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hd', hpT', hpL', _, hSum, _, _, _, _, _, _, _, hMkts, _⟩ :=
    tradeWithMatcherAuthSolvencyAndFrame_proved twmChain pid twmMetas [takerOwner] twmIx twmStub
      hS.bounds hLive (by decide) rfl hOk
  simp only [twmMetas, tradeWithMatcherMetas, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, m', hm', hFrz⟩ := hMkts 0 (by decide) ⟨mkt, true⟩ rfl
  have hD0 : twmChain.accts dex = some Percolator.Verify.PromiseCoreKernelFwd.wDex := rfl
  have hM0 : twmChain.accts mkt = some Percolator.Verify.PromiseCoreKernelFwd.wMkt := rfl
  have hPT0 : twmChain.accts takerPfl = some (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2) := rfl
  have hPL0 : twmChain.accts lpPfl = some twmLpPfl := rfl
  have hMPost : Market.readBytes m'.data = Market.read t (twmSetup.slots.dataPtr 6) := by
    have hCommitM : (commitTx twmChain twmMetas [takerOwner] t).accts mkt = some m' := hExec ▸ hm'
    have hMktEq : m' = (commitTx twmChain twmMetas [takerOwner] t).acctOrEmpty mkt := by
      rw [Chain.acctOrEmpty, hCommitM]
    have hH : handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) = .ok () t := by
      have hR := dispatch_route_op_cpi (pid := wk 1) (hCpi := twmStub) twmSetup.bounds (by decide)
      exact hR.symm.trans hRun
    obtain ⟨_, _, _, _, _, M⟩ := twm_mid_core twmSetup.bounds hH
    obtain ⟨hMktsM, hFrM⟩ := twm_extract_of_mid M
    obtain ⟨h60, mS, _, _⟩ := hMktsM 0 (Nat.lt_of_lt_of_le (by decide) M.k1)
    have hRb := (TxCommitFrame.readback_of_header ⟨mS.nd, mS.wr⟩ (hFunded.existing.slot mS.wr mS.old)
      (hdr_keep hFrM mS.nd fun hi => (show 6 + 0 ≠ 5 by decide) (List.mem_singleton.mp hi))).1
    rw [hMktEq]
    exact hRb.readStruct (svm_codec Market) (Nat.le_of_eq mS.len.symm)
  have hD0Empty : twmChain.acctOrEmpty dex = Percolator.Verify.PromiseCoreKernelFwd.wDex := rfl
  have hM0Empty : twmChain.acctOrEmpty mkt = Percolator.Verify.PromiseCoreKernelFwd.wMkt := rfl
  rw [hD0Empty] at hSum
  rw [hM0Empty] at hFrz
  exact ⟨twmChain, pid, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, mkt, twmIx, twmStub,
    Percolator.Verify.PromiseCoreKernelFwd.wDex,
    Percolator.Verify.PromiseCoreKernelFwd.wMkt,
    Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2,
    twmLpPfl, d', m', pT', pL',
    hS, hLive, by decide, rfl, hD0, hM0, hPT0, hPL0,
    by decide +kernel, by decide +kernel,
    hOk, hd', hm', hpT', hpL',
    (congrArg Market.oiLong hMPost).trans hOiT,
    (congrArg Market.activeLegs hMPost).trans hLegsT,
    hSum, hFrz⟩

theorem tradeWithMatcherRejectsUnsignedOrBadMatcherNV_proved :
    TradeWithMatcherRejectsUnsignedOrBadMatcherNV := by
  let dex : Pubkey := wk 10
  let takerPfl : Pubkey := wk 12
  let takerOwner : Pubkey := wk 13
  let lpPfl : Pubkey := wk 14
  let matcherProg : Pubkey := wk 20
  let matcherCtx : Pubkey := wk 21
  let mkt : Pubkey := wk 11
  let pid : Pubkey := wk 1
  have hSBad : LocalTxSetup twmChain twmMetas [] twmIx pid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hNotMem : takerOwner ∉ ([] : List Pubkey) := by decide
  have hRej := tradeWithMatcherRejectsUnsignedOrBadMatcher_proved twmChain pid
    ⟨dex, true⟩ ⟨takerPfl, true⟩ ⟨takerOwner, false⟩ ⟨lpPfl, true⟩
    ⟨matcherProg, false⟩ ⟨matcherCtx, true⟩ [⟨mkt, true⟩] [] twmIx twmStub
    hSBad.bounds (by decide) rfl (.inl hNotMem)
  obtain ⟨t, hRun, _, _⟩ := twm_witness
  have hGood : coreOkWithCpi twmChain pid twmMetas [takerOwner] twmIx twmStub = true :=
    coreOkWithCpi_true_iff.mpr ⟨t, hRun⟩
  exact ⟨twmChain, pid, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, mkt, twmIx, twmStub,
    hSBad, by decide, rfl, hNotMem, hRej.1, hRej.2, hGood⟩


end Percolator.Core.Proofs
