import Percolator.Verify.TypedOp23LpGrowWitnessAmm

/-!
Concrete Tx 1 & Tx 2 fixtures, `SettledMatcherTailReady` builder, and Tx 2 prefix extractor for
Issue #157 Witness C (genuinely linked 2-transaction compiled LP Flip Short → Long using REAL
`OracleAmmMatcher.entrypoint` on BOTH Tx 1 and Tx 2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessCSteps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledOracleAmmHyps Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessLock Percolator.Verify.TypedOp23LpGrowWitnessStep
open Percolator.Verify.TypedOp23LpGrowWitnessAmm

def zeroLeg : Leg := ⟨0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0⟩

def gC1M0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 50000, 0, 500, 0,
   800000, 800000, 1000000, 1000000, 800000, 800000, Percolator.K_ZERO + 10000000, Percolator.K_ZERO,
   0, 0, 2, 500, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def gC1HT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 30000, gDexKey, gTakerOwnerKey, 500000, 30000, 60000, ⟨0, 0, 0, 0⟩⟩

def gC1HL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 12500, gDexKey, gLpOwnerKey, 10000000, 12500, 25000, gMatcherCtxKey⟩

def gC1LT : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, gMktKey, 500000, Percolator.K_ZERO, 500, 25000, 50000, 100, 25000⟩

def gC1LL : Leg :=
  ⟨1, SIDE_SHORT, 0, 0, 1, gMktKey, 250000, Percolator.K_ZERO, 0, 12500, 25000, 100, 12500⟩

def gC1Offer : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 1, 1, 200000, 0⟩

-- Post-Tx-1 literal account structs (proved equal to `postTrade*` and to `sMid` via `SameAccounts`).
def gC2D0 : Dex :=
  { gD0Val with totalCapital := 19001000, totalResidual := 49000 }

def gC2M0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 49000, 0, 0, 0,
   600000, 600000, 750000, 750000, 800000000, 800000000, Percolator.K_ZERO + 10000000,
   Percolator.K_ZERO, 0, 0, 1, 500, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def gC2HT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 15001, gDexKey, gTakerOwnerKey, 515799, 15001, 30001, ⟨0, 0, 0, 0⟩⟩

def gC2HL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 0, gDexKey, gLpOwnerKey, 10012700, 0, 0, gMatcherCtxKey⟩

def gC2LT : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, gMktKey, 250000, Percolator.K_ZERO + 10000000, 0, 10001, 20001, 100, 10001⟩

def gC2LL : Leg := zeroLeg

theorem gC2_eq_postTrade :
    gC2D0 = postTradeDex gD0Val gC1M0 gC1HT gC1HL gC1LT gC1LL ∧
    gC2M0 = postTradeMkt gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 ∧
    gC2HT = postTradeHdrL gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 999000 100 ∧
    gC2HL = postTradeHdrS gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 999000 100 ∧
    gC2LT = postTradeLegL gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 100 ∧
    gC2LL = postTradeLegS gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 100 := by
  decide

def gC2Offer : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, 0, 200000, 0⟩

def gC2DexByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) r
  else if off < 40 then gPubByte gMintKey (off - 8)
  else if off < 72 then gPubByte gVaultKey (off - 40)
  else if q == 9 then u64Byte 2 r
  else if q == 10 then u64Byte 3 r
  else if q == 11 then u64Byte 20000000 r
  else if q == 12 then u64Byte 19001000 r
  else if q == 14 then u64Byte 49000 r
  else 0

def gC2MktByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte MAGIC_MARKET.toUInt64 r
  else if q == 1 then u64Byte 1 r
  else if off < 48 then gPubByte gDexKey (off - 16)
  else if off < 80 then gPubByte gOracleKey (off - 48)
  else if q == 10 then u64Byte 1000000 r
  else if q == 11 || q == 13 then u64Byte 99 r
  else if q == 14 || q == 16 || q == 20 then u64Byte 1000 r
  else if q == 17 || q == 37 then u64Byte 500 r
  else if q == 18 then u64Byte 10 r
  else if q == 21 then u64Byte 10000000 r
  else if q == 22 then u64Byte 49000 r
  else if q == 26 || q == 27 then u64Byte 600000 r
  else if q == 28 || q == 29 then u64Byte 750000 r
  else if q == 30 || q == 31 then u64Byte 800000000 r
  else if q == 32 then u64Byte (Percolator.K_ZERO + 10000000) r
  else if q == 33 then u64Byte Percolator.K_ZERO r
  else if q == 36 then u64Byte 1 r
  else 0

def gC2TakerByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte 1 r
  else if q == 2 then u64Byte 15001 r
  else if off < 56 then gPubByte gDexKey (off - 24)
  else if off < 88 then gPubByte gTakerOwnerKey (off - 56)
  else if q == 11 then u64Byte 515799 r
  else if q == 12 then u64Byte 15001 r
  else if q == 13 then u64Byte 30001 r
  else if off < 144 then 0
  else if off < 248 then
    let o := off - 144
    let ql := o / 8
    if ql == 7 then u64Byte (Percolator.K_ZERO + 10000000) (o % 8)
    else gLegByte 1 gMktKey SIDE_LONG 250000 0 10001 20001 10001 o
  else if off < 352 then gLegByte 2 gMkt2Key SIDE_LONG 100000 0 5000 10000 5000 (off - 248)
  else 0

def gC2LpByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte 2 r
  else if q == 2 then 0
  else if off < 56 then gPubByte gDexKey (off - 24)
  else if off < 88 then gPubByte gLpOwnerKey (off - 56)
  else if q == 11 then u64Byte 10012700 r
  else if off >= 112 && off < 144 then gPubByte gMatcherCtxKey (off - 112)
  else 0

/-- Serialized Tx 2 transaction state with the exact post-Tx-1 accounts (`Dex`, `Market 1`,
    `Taker`, `LP`, all 8 legs of both portfolios, AND all 1,856 bytes of Tx 1's mutated
    matcher context account at `gMcDataV`, with `seq = 1`) and Op 23 `mode = 4, takerIsLong = 0,
    maxQty = 200_000`. -/
def gStateCaseC2Canon : SvmState :=
  let s0 := gBuildFastTx gC2MktByte gC2TakerByte gC2LpByte 4 0 200000
  let mcMem := (gStateCOf gStateCaseC1).mem
  { s0 with mem := fun a =>
      if ACC_MEM_LO.toNat + 8 ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat + 10480 then
        gAcctByte gDexKey gProgId false true false 136 gC2DexByte (a.toNat - (ACC_MEM_LO.toNat + 8))
      else if gMcDataV.toNat ≤ a.toNat ∧ a.toNat < gMcDataV.toNat + AmmOff.size.toNat then
        mcMem a
      else s0.mem a }

def gBuildSettledTail {s0 : SvmState} {off : MatcherOffer} {px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (B : gPrefixBundle s0 off px fq M0 HT HL LT LL)
    (hCnt : off.k = 1) (hMode : off.mode = 1) (hSide : off.takerIsLong = 1)
    (hMc : off.mcData = gMcDataV) (hMkt : off.mkt = gMkt1AccV) (hArgs : off.argsBuf = gArgsBufV) :
    SettledMatcherTailReady (gFrontOf s0) (gStateCOf s0) px fq :=
  { sLoop := gStateLOf s0, sCore := gStateCoreOf s0 off px fq, offer := off, setup := B.setup
    frame := fun x hx =>
      (TypedVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem
        (B.spC.symm ▸ by decide) (B.spC.symm ▸ by decide)
        (B.fEq.2.2.2.2.1.symm ▸ by decide) B.setup).1 x
        (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
    read := B.read, count := hCnt, modeOk := Or.inl hMode, context := hMc.trans B.fEq.2.2.2.1.symm
    write := B.write
    quad := by
      rw [hMode, hSide, B.fEq.1, B.fEq.2.1, B.fEq.2.2.1, hMkt]
      exact gQuadFrame_tkLp
    stackLe := B.spL.symm ▸ B.spC.symm ▸ by decide
    room := ⟨B.spL.symm ▸ by decide, B.spL.symm ▸ by decide⟩
    align := B.spL.symm ▸ by decide
    slot := B.slotL.trans B.slotC.symm
    argsBound := hArgs.symm ▸ B.spC.symm ▸ by decide
    argsBase := hArgs.symm ▸ B.spC.symm ▸ by decide
    ctxAbove := B.spC.symm ▸ B.fEq.2.2.2.2.1.symm ▸ by decide
    ctxHi := B.fEq.2.2.2.2.1.symm ▸ by decide }

/-- Pre-CPI (`s0`, `f`, `sM`) decidable checks for Tx 2 (zero Tx-2 AMM CPI evaluations). -/
def gC2PreMProp : Prop :=
  let s0 := gStateCaseC2Canon
  let f := gFrontOf s0
  let sM := gStateMOf s0
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  ((match parseIxOnly ACC_MEM_LO s0 with
    | .ok (_, _, ix, _) _ => decide (1 ≤ ix.len.toNat) && (s0.readU8 ix.ptr == 23) | _ => false) = true) ∧
  ((match matcherFront ACC_MEM_LO s0 with | .ok _ _ => true | _ => false) = true) ∧
  (f.dData = gDDataV ∧ f.takerData = gTakerDataV ∧ f.lpData = gLpDataV ∧
    f.mcData = gMcDataV ∧ f.ctxBuf = gCtxBufV ∧ f.mktArr = gMktArrV ∧ f.k = 1 ∧
    f.n = 9 ∧ f.progId = gPidV ∧ f.afterMkts = gFeedAccV ∧ f.ixPtr = gIxPtrV) ∧
  (sM.stackSp = 12884901056 ∧ sM.slot = 100) ∧
  ((match inv.infos with
    | [c, fd, lp] =>
      !cpiMetaAllowsWrite sM.mem inv fd && !cpiMetaAllowsWrite sM.mem inv lp &&
      (c.ownerPtr == 17179923000) && (c.lamportsPtr == 17179923032) &&
      (c.dataPtr == gMcDataV) && (c.dataLen == AmmOff.size) &&
      decide (c.infoPtr.toNat + 24 ≤ gMktArrV.toNat)
    | _ => false) = true) ∧
  (sM.readU64 (gMktArrV + 0) = gMkt1AccV ∧
    sM.readU8 (gIxPtrV + 2) = 4 ∧ sM.readU8 (gIxPtrV + 3) = 0 ∧
    sM.readU64 (gIxPtrV + 4) = 200000 ∧ sM.readU64 (gIxPtrV + 12) = 0) ∧
  (Dex.read sM gDDataV = gC2D0 ∧ Market.read sM gMkt1DataV = gC2M0 ∧
    PortfolioHeader.read sM gTakerDataV = gC2HT ∧ PortfolioHeader.read sM gLpDataV = gC2HL ∧
    Leg.read sM (legPtrAt gTakerDataV 0) = gC2LT ∧ Leg.read sM (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read sM (legPtrAt gLpDataV 0) = gC2LL) ∧
  (Leg.read sM (legPtrAt gTakerDataV 2) = zeroLeg ∧ Leg.read sM (legPtrAt gTakerDataV 3) = zeroLeg ∧
    Leg.read sM (legPtrAt gTakerDataV 4) = zeroLeg ∧ Leg.read sM (legPtrAt gTakerDataV 5) = zeroLeg ∧
    Leg.read sM (legPtrAt gTakerDataV 6) = zeroLeg ∧ Leg.read sM (legPtrAt gTakerDataV 7) = zeroLeg) ∧
  ((Leg.read sM (legPtrAt gLpDataV 1)).active = 0 ∧ (Leg.read sM (legPtrAt gLpDataV 2)).active = 0 ∧
    (Leg.read sM (legPtrAt gLpDataV 3)).active = 0 ∧ (Leg.read sM (legPtrAt gLpDataV 4)).active = 0 ∧
    (Leg.read sM (legPtrAt gLpDataV 5)).active = 0 ∧ (Leg.read sM (legPtrAt gLpDataV 6)).active = 0 ∧
    (Leg.read sM (legPtrAt gLpDataV 7)).active = 0) ∧
  (readPubkey sM gPidV = gProgId ∧ readPubkey sM gMkt1KeyV = gMktKey ∧
    readPubkey sM (AccountView.ownerPtr gMkt1AccV) = gProgId ∧
    sM.readU64 (gMkt1AccV + ABI.accDataLenOffset) = Market.size ∧
    sM.readU8 gFeedAccV = ABI.nonDupMarker ∧ readPubkey sM (AccountView.keyPtr gFeedAccV) = gFeedKey ∧
    sM.readU64 (gFeedAccV + ABI.accDataLenOffset) = 32 ∧
    sM.readU8 gMkt2AccV = ABI.nonDupMarker ∧ readPubkey sM (AccountView.keyPtr gMkt2AccV) = gMkt2Key ∧
    readPubkey sM (AccountView.ownerPtr gMkt2AccV) = gProgId ∧
    sM.readU64 (gMkt2AccV + ABI.accDataLenOffset) = Market.size ∧
    Market.read sM gMkt2DataV = gMkt2Val)

/-- Every account (`Dex`, `Market 1`, `Taker`, `LP`, all 8 legs of both) of `gStateCaseC2Canon`
    matches the exact post-Tx-1 values (`gC2D0`, `gC2M0`, `gC2HT`, `gC2HL`, `gC2LT`, `gC2LL`). -/
theorem gC2Canon_accounts :
    Dex.read gStateCaseC2Canon gDDataV = gC2D0 ∧
    Market.read gStateCaseC2Canon gMkt1DataV = gC2M0 ∧
    PortfolioHeader.read gStateCaseC2Canon gTakerDataV = gC2HT ∧
    PortfolioHeader.read gStateCaseC2Canon gLpDataV = gC2HL ∧
    Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 0) = gC2LT ∧
    Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read gStateCaseC2Canon (legPtrAt gLpDataV 0) = gC2LL ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j) = zeroLeg) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read gStateCaseC2Canon (legPtrAt gLpDataV j) = zeroLeg) := by
  have h0 : Dex.read gStateCaseC2Canon gDDataV = gC2D0 ∧
      Market.read gStateCaseC2Canon gMkt1DataV = gC2M0 ∧
      PortfolioHeader.read gStateCaseC2Canon gTakerDataV = gC2HT ∧
      PortfolioHeader.read gStateCaseC2Canon gLpDataV = gC2HL ∧
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 0) = gC2LT ∧
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 1) = gSibVal ∧
      Leg.read gStateCaseC2Canon (legPtrAt gLpDataV 0) = gC2LL := by
    decide +kernel
  have hTk : ∀ j : Fin 8, j.val ≠ 0 → j.val ≠ 1 →
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV (UInt64.ofNat j.val)) = zeroLeg := by
    decide +kernel
  have hLp : ∀ j : Fin 8, j.val ≠ 0 →
      Leg.read gStateCaseC2Canon (legPtrAt gLpDataV (UInt64.ofNat j.val)) = zeroLeg := by
    decide +kernel
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
    fun j hj h0' h1' => ?_, fun j hj h0' => ?_⟩
  · have hEq : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [← hEq]
    exact hTk ⟨j.toNat, hj⟩ (fun h => h0' (UInt64.toNat_inj.mp h)) (fun h => h1' (UInt64.toNat_inj.mp h))
  · have hEq : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [← hEq]
    exact hLp ⟨j.toNat, hj⟩ (fun h => h0' (UInt64.toNat_inj.mp h))

/-- Every byte of the 1,856-byte matcher context account in `gStateCaseC2Canon` equals Tx 1's
    post-CPI live matcher context `(gStateCOf gStateCaseC1).mem` (`seq = 1`). -/
theorem gC2Canon_mcMem (o : Nat) (ho : o < AmmOff.size.toNat) :
    gStateCaseC2Canon.mem (gMcDataV + UInt64.ofNat o) =
      (gStateCOf gStateCaseC1).mem (gMcDataV + UInt64.ofNat o) := by
  have hSz : AmmOff.size.toNat = 1856 := by decide
  have hBase : ACC_MEM_LO.toNat = 17179869184 := by decide
  have hMc : gMcDataV.toNat = 17179923048 := by decide
  have hO : (UInt64.ofNat o).toNat = o :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_trans ho (by decide))
  have hAdd : (gMcDataV + UInt64.ofNat o).toNat = gMcDataV.toNat + o := by
    rw [u64_add_toNat_noWrap (by omega), hO]
  unfold gStateCaseC2Canon
  dsimp only
  simp only [show ¬ (ACC_MEM_LO.toNat + 8 ≤ (gMcDataV + UInt64.ofNat o).toNat ∧
    (gMcDataV + UInt64.ofNat o).toNat < ACC_MEM_LO.toNat + 10480) by omega,
    show gMcDataV.toNat ≤ (gMcDataV + UInt64.ofNat o).toNat ∧
    (gMcDataV + UInt64.ofNat o).toNat < gMcDataV.toNat + AmmOff.size.toNat by omega,
    and_self, ite_false, ite_true]

end Percolator.Verify.TypedOp23LpGrowWitnessCSteps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessCSteps."
