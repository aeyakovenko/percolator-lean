import Percolator.Verify.TypedOp23LpGrowWitnessStep

/-!
`OracleAmmMatcher.entrypoint` connection helper for Issue #157 concrete witnesses A, B, and C:
marshals the live CPI invocation from `gStateMOf s0`, checks `OracleAmmMatcher.entrypoint` +
32-byte `MatcherReturn` agreement + header in one `decide +kernel` prop, and instantiates the
headline generic composition theorem `dispatch_oracleAmm_lpGrow_mode4_entry_exists`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessAmm

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowDispatch
open Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep

/-- Exact marshaled `OracleAmmMatcher` input state decoded from `gStateMOf s0`'s CPI wire. -/
def gAmmState0Of (s0 : SvmState) : SvmState :=
  let f := gFrontOf s0
  let sM := gStateMOf s0
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  match inv.infos with
  | ctxInfo :: _ :: lpInfo :: _ =>
    gAmmState0 sM.mem ctxInfo.dataPtr lpInfo.dataPtr inv.dataPtr inv.dataLen
  | _ => SvmState.empty

def gAmmState1Of (s0 : SvmState) : SvmState :=
  (OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0)).2
def gAmmCtxV : Ptr := ACC_MEM_LO + 96
def gAmmLpV : Ptr := ACC_MEM_LO + 22656
def gAmmReqV : Ptr := ACC_MEM_LO + 33888

/-- Decidable check that `gStateMOf s0`'s CPI wire decodes to `f.mcData` / `f.lpData` at `slot = 100`. -/
def gAmmMarshalCheck (s0 : SvmState) : Bool :=
  let f := gFrontOf s0
  let sM := gStateMOf s0
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  match inv.infos with
  | ctxInfo :: _ :: lpInfo :: _ =>
    (ctxInfo.dataPtr == f.mcData) && (lpInfo.dataPtr == f.lpData) &&
    (inv.dataLen.toNat ≤ 1024) && (sM.slot == 100)
  | _ => false

theorem gAmmState0Of_marshaled {s0 : SvmState} (h : gAmmMarshalCheck s0 = true) :
    TypedOp23LpGrowTwoTxLink.MatcherCpiInputMarshaled (gStateMOf s0) (gAmmState0Of s0)
      (gFrontOf s0) gAmmCtxV gAmmLpV gAmmReqV := by
  unfold gAmmMarshalCheck at h
  unfold TypedOp23LpGrowTwoTxLink.MatcherCpiInputMarshaled gAmmState0Of
  dsimp only at h ⊢
  generalize hInv : decodeCpiInvocation (gStateMOf s0).mem (gFrontOf s0).wire.1
    (gFrontOf s0).wire.2.1 (gFrontOf s0).wire.2.2 0 0 (gStateMOf s0).callerProgramId
    (gStateMOf s0).txDataAllocated (gStateMOf s0).callerSlotPrivileges
      (gStateMOf s0).slot (gStateMOf s0).epochStartTimestamp (gStateMOf s0).epoch (gStateMOf s0).leaderScheduleEpoch
      (gStateMOf s0).unixTimestamp (gStateMOf s0).rent (gStateMOf s0).callerSlotOrigDataLens = inv at h ⊢
  rcases hInfos : inv.infos with _ | ⟨ctxInfo, _ | ⟨feedInfo, _ | ⟨lpInfo, rest⟩⟩⟩
  · rw [hInfos] at h
    exact Bool.noConfusion h
  · rw [hInfos] at h
    exact Bool.noConfusion h
  · rw [hInfos] at h
    exact Bool.noConfusion h
  · rw [hInfos] at h
    dsimp only at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hCtx, hLp⟩, hLen⟩, hSlot⟩
    have hBase : ACC_MEM_LO.toNat = 17179869184 := by decide
    have hS64 : UInt64.size = 2 ^ 64 := rfl
    have hAddOff (p : Ptr) (k o : Nat) (hp : p.toNat = ACC_MEM_LO.toNat + k) (hk : k + o < 65536) :
        (p + UInt64.ofNat o).toNat = ACC_MEM_LO.toNat + k + o := by
      have hO : (UInt64.ofNat o).toNat = o := UInt64.toNat_ofNat_of_lt (by omega)
      rw [u64_add_toNat_noWrap (by omega), hp, hO]
    refine ⟨⟨ctxInfo, feedInfo, lpInfo, rest, rfl, hCtx, hLp⟩, hSlot.symm, ?_, ?_, ?_⟩
    · intro o ho
      have hSz : AmmOff.size.toNat = 1856 := by decide
      have hAdd := hAddOff gAmmCtxV 96 o (by decide) (by omega)
      unfold gAmmState0
      dsimp only
      simp only [show ¬ ((gAmmCtxV + UInt64.ofNat o).toNat < ACC_MEM_LO.toNat) by omega,
        show (gAmmCtxV + UInt64.ofNat o).toNat - ACC_MEM_LO.toNat = 96 + o by omega,
        show ¬ (96 + o < 8) by omega, show 96 + o < 12200 by omega,
        show 96 + o - 8 = 88 + o by omega, ite_false, ite_true]
      rw [gAcctByte_data _ _ _ _ _ _ _ o (by exact ho), hCtx]
    · intro o ho
      have hSz : PflOff.size.toNat = 976 := by decide
      have hAdd := hAddOff gAmmLpV 22656 o (by decide) (by omega)
      unfold gAmmState0
      dsimp only
      simp only [show ¬ ((gAmmLpV + UInt64.ofNat o).toNat < ACC_MEM_LO.toNat) by omega,
        show (gAmmLpV + UInt64.ofNat o).toNat - ACC_MEM_LO.toNat = 22656 + o by omega,
        show ¬ (22656 + o < 8) by omega, show ¬ (22656 + o < 12200) by omega,
        show ¬ (22656 + o < 22568) by omega, show 22656 + o < 33880 by omega,
        show 22656 + o - 22568 = 88 + o by omega, ite_false, ite_true]
      rw [gAcctByte_data _ _ _ _ _ _ _ o (by exact ho), hLp]
    · intro o ho
      have hAdd := hAddOff gAmmReqV 33888 o (by decide) (by omega)
      unfold gAmmState0
      dsimp only
      simp only [show ¬ ((gAmmReqV + UInt64.ofNat o).toNat < ACC_MEM_LO.toNat) by omega,
        show (gAmmReqV + UInt64.ofNat o).toNat - ACC_MEM_LO.toNat = 33888 + o by omega,
        show ¬ (33888 + o < 8) by omega, show ¬ (33888 + o < 12200) by omega,
        show ¬ (33888 + o < 22568) by omega, show ¬ (33888 + o < 33880) by omega,
        show ¬ (33888 + o < 33888) by omega, show 33888 + o < 33888 + inv.dataLen.toNat by omega,
        ite_false, ite_true, show 33888 + o - 33888 = o by omega]

/-- Decidable check that `OracleAmmMatcher.entrypoint` returns `0` and agrees with `gStateCOf s0`. -/
def gAmmEntryProp (s0 : SvmState) (px fq : UInt64) : Prop :=
  let f := gFrontOf s0
  let sC := gStateCOf s0
  let tAmm := gAmmState1Of s0
  (OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0)).1 = 0 ∧
  sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (gAmmCtxV + AmmOff.magic) ∧
  sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (gAmmCtxV + AmmOff.status) ∧
  sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (gAmmCtxV + AmmOff.seq) ∧
  sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
  sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq ∧
  tAmm.readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
  tAmm.readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
  tAmm.readU64 (gAmmCtxV + AmmOff.seq) = f.reqSeq ∧
  tAmm.readU64 (gAmmCtxV + AmmOff.quotesBase) = px ∧
  tAmm.readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = fq

/-- Symbolic `matcherBackSetup` executor for any `sC` with `stackSp = 12884901056` and concrete `f`. -/
theorem gBackSetup_exec {f : MatcherFront} {sC : SvmState}
    (hf : f.n = 9 ∧ f.progId = gPidV ∧ f.mktArr = gMktArrV ∧ f.k = 1 ∧
      f.afterMkts = gFeedAccV ∧ f.ctxBuf = gCtxBufV ∧ f.ixPtr = gIxPtrV ∧ f.mcData = gMcDataV)
    (hSp : sC.stackSp = 12884901056) :
    ∃ sL, matcherBackSetup f sC = .ok () sL ∧ sL.stackSp = gArgsBufV ∧ sL.slot = sC.slot ∧
      sL.readU64 (gCtxBufV + 0) = gIxPtrV ∧ sL.readU64 (gCtxBufV + 8) = gMktArrV ∧
      sL.readU64 (gCtxBufV + 16) = gMcDataV ∧ sL.readU64 (gCtxBufV + 24) = 1 ∧
      sL.readU64 (gCtxBufV + 32) = gArgsBufV ∧
      sL.readU64 (gFreshCtxV + 0) = gPidV ∧ sL.readU64 (gFreshCtxV + 8) = gMktArrV ∧
      sL.readU64 (gFreshCtxV + 16) = 1 ∧ sL.readU64 (gFreshCtxV + 24) = gFeedAccV ∧
      sL.readU64 (gFreshCtxV + 32) = 2 ∧
      sL.readU64 (gArgsBufV + TradeArgs.freshCtxOff) = gFreshCtxV ∧
      (∀ a : Ptr, gMktArrV.toNat ≤ a.toNat → sL.mem a = sC.mem a) := by
  rcases hf with ⟨hn, hpid, hmkt, hk, haft, hctx, hix, hmc⟩
  have hRun : ∃ sL, matcherBackSetup f sC = .ok () sL := by
    unfold matcherBackSetup stackAlloc storeU64 rawStoreU64
    rw [hn, hpid, hmkt, hk, haft, hctx, hix, hmc]
    simp only [Bind.bind, SolanaM.bind]
    exact ⟨_, rfl⟩
  obtain ⟨sL, hL⟩ := hRun
  have hL0 := hL
  unfold matcherBackSetup at hL
  rw [hn, hpid, hmkt, hk, haft, hctx, hix, hmc] at hL
  svm_symexec hL
  case side =>
    have hSpWr (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl
    have hSpSt (s : SvmState) (v : UInt64) : (SymExec.withStackSp s v).stackSp = v := rfl
    subst_vars
    simp only [hSpWr, hSpSt, hSp]
    decide
  case side =>
    rw [hSp]
    decide
  subst_vars
  have h1 : sC.stackSp - 40 = gFreshCtxV := by
    rw [hSp]
    decide
  have h2 : gFreshCtxV - 40 = gArgsBufV := by decide
  have h3 : (if (9 : UInt64) > 6 + 1 then (9 : UInt64) - (6 + 1) else 0) = 2 := by decide
  have hSpWr (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl
  have hSpSt (s : SvmState) (v : UInt64) : (SymExec.withStackSp s v).stackSp = v := rfl
  have hRdSp (s : SvmState) (v b : UInt64) : (SymExec.withStackSp s v).readU64 b = s.readU64 b := rfl
  have hMemSp (s : SvmState) (v a : UInt64) : (SymExec.withStackSp s v).mem a = s.mem a := rfl
  have rdDisj (s : SvmState) (a b v : UInt64) (h : a + 8 ≤ b ∨ b + 8 ≤ a)
      (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
      (s.writeU64 a v).readU64 b = s.readU64 b :=
    SvmState.readU64_writeU64_disjoint s a b v h ha hb
  refine ⟨_, hL0, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hSpWr, hSpSt, h1, h2]
  case refine_13 =>
    intro a ha
    simp only [hSpWr, hSpSt, h1, h2, h3]
    repeat (first | rw [hMemSp] | rw [gMem_writeU64_ge _ _ _ _ (Nat.le_trans (by decide) ha)])
  all_goals
    simp only [hSpWr, hSpSt, h1, h2, h3]
    try (rw [show TradeArgs.freshCtxOff = 32 from rfl])
    repeat (first | rw [hRdSp] | rw [rdDisj _ _ _ _ (by decide) (by decide) (by decide)])
    exact SvmState.readU64_writeU64_same _ _ _

/-- Symbolic `matcherOfferWrite` executor preserving all memory at `≥ gFreshCtxV`. -/
theorem gOfferWrite_exec {o : MatcherOffer} {px fq : UInt64} {sL : SvmState}
    (hArgs : o.argsBuf = gArgsBufV) :
    ∃ sK, matcherOfferWrite o px fq sL = .ok () sK ∧
      sK.stackSp = sL.stackSp ∧ sK.slot = sL.slot ∧
      sK.readU64 (gArgsBufV + TradeArgs.mktKeyOff) = AccountView.keyPtr o.mkt ∧
      sK.readU8 (gArgsBufV + TradeArgs.allowWideCloseOff) = (if o.limitPrice != 0 then 1 else 0) ∧
      sK.readU64 (gArgsBufV + TradeArgs.qtyOff) = fq ∧
      sK.readU64 (gArgsBufV + TradeArgs.execPriceOff) = px ∧
      sK.readU64 (gArgsBufV + TradeArgs.freshCtxOff) = sL.readU64 (gArgsBufV + TradeArgs.freshCtxOff) ∧
      (∀ a : Ptr, gFreshCtxV.toNat ≤ a.toNat → sK.mem a = sL.mem a) := by
  have hRun : ∃ sK, matcherOfferWrite o px fq sL = .ok () sK := by
    unfold matcherOfferWrite storeU64 storeU8 rawStoreU64 rawStoreU8
    simp only [Bind.bind, SolanaM.bind]
    exact ⟨_, rfl⟩
  obtain ⟨sK, hK⟩ := hRun
  have hF := matcherOfferWrite_facts_general (bound := gFreshCtxV.toNat)
    (hArgs.symm ▸ by decide) (by decide) hK
  rw [hArgs] at hF
  exact ⟨sK, hK, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
    hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2,
    fun a ha => hF.1 a (fun h => h.elim (fun hlt => by omega) False.elim)⟩

theorem gAmmEntry_ok {s0 : SvmState} {px fq : UInt64} (h : gAmmEntryProp s0 px fq) :
    OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) = (0, gAmmState1Of s0) := by
  have h1 : (OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0)).1 = 0 := h.1
  unfold gAmmState1Of
  cases he : OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) with
  | mk rc t =>
    rw [he] at h1
    dsimp only at h1 ⊢
    rw [h1]

abbrev gMode4Off (takerIsLong : UInt8) (maxQty limitPrice : UInt64) : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩

/-- Instantiate the headline `dispatch_oracleAmm_lpGrow_mode4_entry_exists` theorem on any concrete
    `mode = 4` witness state `s0`. -/
theorem gRunMode4Entry {kind : LpStartKind} {takerIsLong : UInt8}
    {s0 : SvmState} {maxQty limitPrice px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (B : gPrefixBundle s0 (gMode4Off takerIsLong maxQty limitPrice) px fq M0 HT HL LT LL)
    (hAmm : gAmmEntryProp s0 px fq)
    (hQOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ maxQty.toNat ∧ offerLimitOk px limitPrice 4 takerIsLong)
    (H : LpGrowCoreHyps 1040 kind (lpGrowHoMode takerIsLong)
      gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf s0 (gMode4Off takerIsLong maxQty limitPrice) px fq)) :
    ∃ sPost : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) = (0, gAmmState1Of s0) ∧
      handleTradeWithMatcher ACC_MEM_LO s0 = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO s0 = (0, sPost) ∧
      LpGrowTradeOutcome kind gDDataV gMkt1DataV gTakerDataV gLpDataV
        (readPubkey (gStateCoreOf s0 (gMode4Off takerIsLong maxQty limitPrice) px fq) H.mktKey)
        (lpGrowHoMode takerIsLong) H.qty H.execPrice
        (gStateCoreOf s0 (gMode4Off takerIsLong maxQty limitPrice) px fq).slot
        H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
        Leg.read sPost (legPtrAt gTakerDataV j) =
          Leg.read (gStateCoreOf s0 (gMode4Off takerIsLong maxQty limitPrice) px fq)
            (legPtrAt gTakerDataV j)) := by
  let off := gMode4Off takerIsLong maxQty limitPrice
  let hTail := gBuildTail (needRoom := 1040) B rfl rfl rfl rfl rfl (by decide)
  have hOffEq : hTail.offer = off := rfl
  have hCoreEq : hTail.sCore = gStateCoreOf s0 off px fq := rfl
  clear_value hTail
  have hCtxSpan : SpanValid (gFrontOf s0).mcData AmmOff.size := by
    rw [B.fEq.2.2.2.1]
    exact sv_of_lt (by decide)
  obtain ⟨n, acc, ix, pid, hParse, hLen, hOp⟩ := B.parse
  have ⟨hFront, hCpi, hFd, hFt, hFl⟩ := (⟨B.front, B.cpi, B.fEq.1, B.fEq.2.1, B.fEq.2.2.1⟩ :
    matcherFront ACC_MEM_LO s0 = .ok (gFrontOf s0) (gStateMOf s0) ∧
    sysInvokeSignedC (gFrontOf s0).wire.1 (gFrontOf s0).wire.2.1 (gFrontOf s0).wire.2.2 0 0
      (gStateMOf s0) = .ok 0 (gStateCOf s0) ∧
    (gFrontOf s0).dData = gDDataV ∧ (gFrontOf s0).takerData = gTakerDataV ∧ (gFrontOf s0).lpData = gLpDataV)
  have hRet := (⟨hAmm.2.1, hAmm.2.2.1, hAmm.2.2.2.1, hAmm.2.2.2.2.1, hAmm.2.2.2.2.2.1⟩ :
    (gStateCOf s0).readU32 ((gFrontOf s0).mcData + AmmOff.magic) =
      (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.magic) ∧
    (gStateCOf s0).readU32 ((gFrontOf s0).mcData + AmmOff.status) =
      (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.status) ∧
    (gStateCOf s0).readU64 ((gFrontOf s0).mcData + AmmOff.seq) =
      (gAmmState1Of s0).readU64 (gAmmCtxV + AmmOff.seq) ∧
    (gStateCOf s0).readU64 ((gFrontOf s0).mcData + AmmOff.quotesBase) = px ∧
    (gStateCOf s0).readU64 ((gFrontOf s0).mcData + (AmmOff.quotesBase + 8)) = fq)
  have hHdr := (⟨hAmm.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.2.2.2.1,
    hAmm.2.2.2.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.2.2.2.2.2⟩ :
    (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
    (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
    (gAmmState1Of s0).readU64 (gAmmCtxV + AmmOff.seq) = (gFrontOf s0).reqSeq ∧
    (gAmmState1Of s0).readU64 (gAmmCtxV + AmmOff.quotesBase) = px ∧
    (gAmmState1Of s0).readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = fq)
  generalize hFG : gFrontOf s0 = f at hTail hOffEq hCoreEq hCtxSpan hFront hCpi hFd hFt hFl hRet hHdr
  cases f
  dsimp only at hFd hFt hFl
  subst hFd hFt hFl
  rcases hTail with ⟨sLoop, sCore, offer, setup, frame, read, count, modeEq, context,
    write, quad, stackLe, room, align, slot, argsBound, argsBase, ctxAbove, ctxHi⟩
  dsimp only at hOffEq hCoreEq
  subst hOffEq hCoreEq
  obtain ⟨sPost, hE, _, hHnd, hDisp, hEnt, _, hOut, hTk, _⟩ :=
    dispatch_oracleAmm_lpGrow_mode4_entry_exists hFront (gAmmEntry_ok hAmm) hCpi hRet hHdr
      ⟨sLoop, gStateCoreOf s0 off px fq, off, setup, frame, read, count, modeEq, context,
        write, quad, stackLe, room, align, slot, argsBound, argsBase, ctxAbove, ctxHi⟩
      hCtxSpan rfl rfl hQOk H hParse hLen hOp
  exact ⟨sPost, hE, hHnd, hDisp, hEnt, hOut, hTk⟩

end Percolator.Verify.TypedOp23LpGrowWitnessAmm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessAmm."
