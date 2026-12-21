import Percolator.Core.Impl.Withdraw

/-!
# Percolator.Core.Impl.LiquidateDsl

Declarative `#128` DSL specification and zero-allocation certified lowering of Op 12
(`IxOp.liquidate`), exercising:
- `DslGenericEntry` (`withPrefixFlat 7` + `unroll_entry_flat`),
- `DslLoop` (`SlotTable` 8-leg portfolio table `liqPflLegsTable`),
- `DslArith` (`Scalar` checked arith, `mulDivFloor`, `mulDivCeil`, `bpsFloor`, `pubkeyEq4`),
- `DslBranch` (`condScalar`, `whenWrites`, `appendWrites`),
- `DslMultiWrite` (`LeanSVM.Writes` batches `feeDexWrites`, `feePflWrites`, `mode0MarketWrites`),
- `DslCpiEffect` (`SplTransferCall` PDA-signed SPL `TransferChecked` fee CPI `liqFeeSplCall`),
- `DslTrailAndMatcher` (`TrailCursor` trailing market cursor),
- `DslLedger` (`dexLiabilityLedger` 5-bucket DEX solvency footprint spec).
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Svm.Decl
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.Core.Kernels

/-! ### 1. Wire-Order Account Slots & 8-Leg `SlotTable` (`DslLoop`) -/

/-- Canonical 7-account base prefix for Op 12 (`IxOp.liquidate`). -/
abbrev LiqSlot := Fin 7

abbrev LIQ_DEX     : LiqSlot := ⟨0, by decide⟩
abbrev LIQ_MKT     : LiqSlot := ⟨1, by decide⟩
abbrev LIQ_PFL     : LiqSlot := ⟨2, by decide⟩
abbrev LIQ_TOK     : LiqSlot := ⟨3, by decide⟩
abbrev LIQ_MINT    : LiqSlot := ⟨4, by decide⟩
abbrev LIQ_VAULT   : LiqSlot := ⟨5, by decide⟩
abbrev LIQ_TOKPROG : LiqSlot := ⟨6, by decide⟩

/-- Fixed-stride 8-leg sub-record table inside victim `Portfolio` (`LIQ_PFL`). -/
@[inline] def liqPflLegsTable : SlotTable LiqSlot :=
  ⟨LIQ_PFL, ⟨PortfolioHeader.size.toNat, Leg.size.toNat, 8, by decide, by decide⟩⟩

/-! ### 2. Pure `DslArith` (`Scalar`) & `DslBranch` Economic Specifications -/

/-- Pure `Scalar` `effQtyCeil`: ADL-adjusted effective quantity (ceil). -/
@[inline] def effQtyCeilScalar (rawB oi raw : UInt64) : Scalar UInt64 :=
  condScalar (raw == 0) (Pure.pure 0)
    (condScalar (oi >= raw) (Pure.pure rawB) (mulDivCeil rawB oi raw))

/-- Pure `Scalar` `legCloseCap`: floor closeable effective quantity. -/
@[inline] def legCloseCapScalar (rawB oi raw : UInt64) : Scalar UInt64 :=
  condScalar (raw == 0) (Pure.pure 0)
    (condScalar (oi >= raw) (Pure.pure rawB) (mulDivFloor rawB oi raw))

/-- Pure `Scalar` `computeMarginWithAdlFloor`: ceil margin + ADL dust cushion + `minMm` floor. -/
@[inline] def marginWithAdlFloorScalar (effQty oi raw markPrice bps floor : UInt64) :
    Scalar UInt64 :=
  condScalar (effQty == 0) (Pure.pure 0)
    (do
      let notl ← mulDivCeil effQty markPrice POS_SCALE
      let r0 ← mulDivCeil notl bps BPS_DEN
      let r ← checkedAdd r0 (adlDustMargin effQty oi raw)
      return if r < floor then floor else r)

/-- Pure `Scalar` `deriveAdlU64`: derived ADL ratio `floor(ADL_ONE * oi / rawBasis)`. -/
@[inline] def deriveAdlScalar (oi rawBasis : UInt64) : Scalar UInt64 :=
  condScalar (rawBasis == 0 || oi >= rawBasis) (Pure.pure ADL_ONE)
    (mulDivFloor ADL_ONE oi rawBasis)

/-- Pure `Scalar` `proportionalOiForRawU64`: proportional OI reduction for `rawClose`. -/
@[inline] def proportionalOiScalar (rawClose oiSide rawSide : UInt64) : Scalar UInt64 :=
  condScalar (oiSide == 0 || rawSide == 0) (Pure.pure 0)
    (condScalar (oiSide == rawSide)
      (Pure.pure (if rawClose < oiSide then rawClose else oiSide))
      (do
        let c ← mulDivCeil rawClose oiSide rawSide
        let c1 := if c == 0 then 1 else c
        return if c1 < oiSide then c1 else oiSide))

/-- Outputs of the pure liquidation sizing, health, fee, and Fix #107 partial-liq check. -/
structure LiqPlan where
  rawClose : UInt64
  remRaw   : UInt64
  liqFee   : UInt64
  feeFree  : UInt64
  feeLock  : UInt64

/-- Pure `DslArith` + `DslBranch` liquidation plan:
    - Bug 1C: bankrupt or zero-equity victim forces full close (`rawClose := rawB`),
    - Health gate: `shortfall > 0 || freeCap + legLock + posPnl < legMm`,
    - Mode gate: `mode == 1 || shortfall > 0`,
    - Capped fee: `liqFee := min (bpsFloor (ceil(closeEff * markP / POS_SCALE)) liqFeeBps) availCap`,
    - Fix #107 partial remainder gate when `remRaw > 0`. -/
@[inline] def computeLiqPlan
    (mode : UInt8) (reqQty rawB freeCap legLock legMm posPnl shortfall : UInt64)
    (oiSide rawSide markP liqFeeBps mmBps minMm : UInt64) : Scalar LiqPlan := do
  let rawClose :=
    if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB
    else reqQty
  let remRaw := rawB - rawClose
  let availCap ← checkedAdd freeCap legLock
  let eq ← checkedAdd availCap posPnl
  Scalar.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  Scalar.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let closeEff ← effQtyCeilScalar rawClose oiSide rawSide
  let notional ← mulDivCeil closeEff markP POS_SCALE
  let maxFee ← bpsFloor notional liqFeeBps
  let liqFee := if maxFee < availCap then maxFee else availCap
  condScalar (remRaw > 0)
    (do
      let remEff ← effQtyCeilScalar remRaw oiSide rawSide
      let remCap ← legCloseCapScalar remRaw oiSide rawSide
      let remMm ← marginWithAdlFloorScalar remEff oiSide rawSide markP mmBps minMm
      let postAvail := availCap - liqFee
      let postEq ← checkedAdd postAvail posPnl
      Scalar.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
        PErr.invalidParams)
    (Pure.pure ())
  let feeFree := if liqFee < freeCap then liqFee else freeCap
  let feeLock := liqFee - feeFree
  return ⟨rawClose, remRaw, liqFee, feeFree, feeLock⟩

/-- Pure outputs of a Mode 0 market transition (wind-down or active proportional ADL). -/
structure Mode0MarketOut where
  setWindDown : Bool
  w0WindDown  : UInt64
  oiL'        : UInt64
  oiS'        : UInt64
  rL'         : UInt64
  rS'         : UInt64
  adlL'       : UInt64
  adlS'       : UInt64

/-- Pure `Scalar` single-leg wind-down update matching `Kernels.closeSingleLegSide(..., true)`. -/
@[inline] def closeSideWindDownScalar (oi r rawClose : UInt64) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  let r' ← checkedSub r rawClose
  let oiRed ← condScalar (oi == 0 || r == 0) (Pure.pure 0)
    (condScalar (rawClose == r) (Pure.pure oi) (mulDivFloor rawClose oi r))
  let oi' ← checkedSub oi oiRed
  let adl' ← deriveAdlScalar oi' r'
  return (oi', r', adl')

/-- Pure `DslArith` + `DslBranch` Mode 0 market update:
    1. Post-buffer `STATUS_WINDDOWN`: single-leg wind-down reduction on `isLong` side.
    2. `STATUS_ACTIVE` + F-04 `belowFloor`: transition to `STATUS_WINDDOWN` + single-leg reduction.
    3. `STATUS_ACTIVE` + healthy ADL floor: proportional OI reduction + derived ADL on both sides. -/
@[inline] def computeMode0Market
    (status : UInt8) (w0 oiL oiS rL rS adlL adlS rawClose : UInt64) (isLong : Bool) :
    Scalar Mode0MarketOut := do
  let shift : UInt64 := Market.statusOff * 8
  let mask : UInt64 := ~~~((0xFF : UInt64) <<< shift)
  let w0Wd : UInt64 := (w0 &&& mask) ||| (STATUS_WINDDOWN.toUInt64 <<< shift)
  condScalar (status == STATUS_WINDDOWN)
    (condScalar isLong
      (do
        let (oiL', rL', adlL') ← closeSideWindDownScalar oiL rL rawClose
        return ⟨false, w0Wd, oiL', oiS, rL', rS, adlL', adlS⟩)
      (do
        let (oiS', rS', adlS') ← closeSideWindDownScalar oiS rS rawClose
        return ⟨false, w0Wd, oiL, oiS', rL, rS', adlL, adlS'⟩))
    (do
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if isLong then oiL else oiS
      let rawSide := if isLong then rL else rS
      let effProp ← proportionalOiScalar rawClose oiSide rawSide
      let eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub rL (if isLong then rawClose else 0)
      let rS' ← checkedSub rS (if isLong then 0 else rawClose)
      let remOi := minOi - eff
      let sameSideRem := if isLong then rL' else rS'
      let adlLChk ← condScalar (eff < minOi && rL' > 0) (deriveAdlScalar remOi rL') (Pure.pure ADL_ONE)
      let adlSChk ← condScalar (eff < minOi && rS' > 0) (deriveAdlScalar remOi rS') (Pure.pure ADL_ONE)
      let belowFloor :=
        (eff == minOi && sameSideRem > 0) ||
        (eff < minOi && ((rL' > 0 && adlLChk < ADL_MIN) || (rS' > 0 && adlSChk < ADL_MIN)))
      condScalar belowFloor
        (condScalar isLong
          (do
            let (oiL', rL', adlL') ← closeSideWindDownScalar oiL rL rawClose
            return ⟨true, w0Wd, oiL', oiS, rL', rS, adlL', adlS⟩)
          (do
            let (oiS', rS', adlS') ← closeSideWindDownScalar oiS rS rawClose
            return ⟨true, w0Wd, oiL, oiS', rL, rS', adlL, adlS'⟩))
        (do
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          Scalar.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          let adlL' ← deriveAdlScalar oiL' rL'
          let adlS' ← deriveAdlScalar oiS' rS'
          return ⟨false, w0Wd, oiL', oiS', rL', rS', adlL', adlS'⟩))

/-- Declarative `DslBranch` + `DslMultiWrite` market word writes for Mode 0. -/
@[inline] def mode0MarketWrites (o : Mode0MarketOut) : LeanSVM.Writes :=
  appendWrites
    (whenWrites o.setWindDown (LeanSVM.Writes.nil.put Market.magicOff o.w0WindDown))
    (LeanSVM.Writes.nil
      |>.put Market.adlShortOff o.adlS'
      |>.put Market.adlLongOff o.adlL'
      |>.put Market.rawBasisShortOff o.rS'
      |>.put Market.rawBasisLongOff o.rL'
      |>.put Market.oiShortOff o.oiS'
      |>.put Market.oiLongOff o.oiL')

/-! ### 3. Declarative Base `Query`, Fee `Writes`, & `DslCpiEffect` SPL Call -/

/-- Decoded DEX custody metadata for the declarative SPL fee transfer CPI. -/
structure LiqFeeCtx where
  decimals : UInt8
  bump     : UInt8

/-- Declarative PDA-signed SPL `TransferChecked` CPI for Op 12 liquidation fee payout
    (`vaultPda` → `liqTok`, signed by `dex` vault PDA). -/
@[inline] def liqFeeSplCall : SplTransferCall LiqSlot LiqFeeCtx UInt64 where
  tokProg  := LIQ_TOKPROG
  src      := LIQ_VAULT
  mint     := LIQ_MINT
  dst      := LIQ_TOK
  auth     := .pda LIQ_VAULT TAG_DEX_VAULT LIQ_DEX LiqFeeCtx.bump
  amount   := fun _ fee => fee
  decimals := LiqFeeCtx.decimals

/-- Declarative fee-debit `Writes` for `dex` (`totalCapital`, `vaultBalance`). -/
@[inline] def feeDexWrites (totCap' vaultBal' : UInt64) : LeanSVM.Writes :=
  LeanSVM.Writes.nil
    |>.put Dex.vaultBalanceOff vaultBal'
    |>.put Dex.totalCapitalOff totCap'

/-- Declarative fee-debit `Writes` for victim `pfl` header + leg slot (`DslLoop.writeSlotAt`). -/
@[inline] def feePflWrites (slotIdx freeCap legLock totLocked feeFree feeLock : UInt64) :
    LeanSVM.Writes :=
  appendWrites
    (whenWrites (feeFree > 0) (LeanSVM.Writes.nil.put PortfolioHeader.capitalOff (freeCap - feeFree)))
    (whenWrites (feeLock > 0)
      (appendWrites
        (liqPflLegsTable.writeSlotAt slotIdx [(Leg.lockedMmOff.toNat, legLock - feeLock)])
        (LeanSVM.Writes.nil.put PortfolioHeader.totalLockedMmOff (totLocked - feeLock))))

/-- Declarative `(dex, mkt, pfl)` state & linkage `Query` for Op 12 (`IxOp.liquidate`). -/
@[inline] def liqStateQuery : Query (Fin 3) 0 UInt64 := do
  Query.check (← Query.writable ⟨0, by decide⟩) Err.invalidAccountData
  Query.check (← Query.writable ⟨1, by decide⟩) Err.invalidAccountData
  Query.check (← Query.writable ⟨2, by decide⟩) Err.invalidAccountData
  Query.check (← Query.same (.owner ⟨0, by decide⟩) .program) Err.illegalOwner
  Query.check ((← Query.size ⟨0, by decide⟩) == Dex.size) Err.invalidAccountData
  Query.check ((← Query.tag ⟨0, by decide⟩ Dex.magicOff) == MAGIC_DEX) PErr.invalidMagic
  Query.check (← Query.same (.owner ⟨1, by decide⟩) .program) Err.illegalOwner
  Query.check ((← Query.size ⟨1, by decide⟩) == Market.size) Err.invalidAccountData
  Query.check ((← Query.tag ⟨1, by decide⟩ Market.magicOff) == MAGIC_MARKET) PErr.invalidMagic
  Query.check (← Query.same (.owner ⟨2, by decide⟩) .program) Err.illegalOwner
  Query.check ((← Query.size ⟨2, by decide⟩) == PflOff.size) Err.invalidAccountData
  Query.check ((← Query.tag ⟨2, by decide⟩ PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) PErr.invalidMagic
  Query.check (!(← Query.same (.account ⟨0, by decide⟩) (.account ⟨1, by decide⟩))) PErr.aliasedAccounts
  Query.check (!(← Query.same (.account ⟨0, by decide⟩) (.account ⟨2, by decide⟩))) PErr.aliasedAccounts
  Query.check (!(← Query.same (.account ⟨1, by decide⟩) (.account ⟨2, by decide⟩))) PErr.aliasedAccounts
  Query.check (← Query.same (.field ⟨1, by decide⟩ Market.dexOff) (.account ⟨0, by decide⟩)) PErr.dexMismatch
  Query.check (← Query.same (.field ⟨2, by decide⟩ PortfolioHeader.dexOff) (.account ⟨0, by decide⟩)) PErr.dexMismatch
  Query.check ((← Query.byte ⟨1, by decide⟩ Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
  Query.word ⟨1, by decide⟩ Market.marketIdOff

/-- Declarative `(dex, liqTok, mint, vault, tokProg)` custody `Query` for Op 12 (`IxOp.liquidate`). -/
@[inline] def liqCustodyQuery : Query (Fin 5) 0 Unit := do
  checkTokenProgQuery ⟨4, by decide⟩
  Query.check (← Query.same (.field ⟨0, by decide⟩ Dex.quoteMintOff) (.account ⟨2, by decide⟩)) PErr.mintMismatch
  Query.check (← Query.same (.field ⟨0, by decide⟩ Dex.vaultPdaOff) (.account ⟨3, by decide⟩)) PErr.vaultMismatch
  Query.check (← Query.same (.owner ⟨2, by decide⟩) (.account ⟨4, by decide⟩)) PErr.invalidTokenProg
  Query.check (← Query.same (.owner ⟨3, by decide⟩) (.account ⟨4, by decide⟩)) PErr.invalidTokenProg
  Query.check (!(← Query.same (.account ⟨1, by decide⟩) (.account ⟨3, by decide⟩))) PErr.aliasedAccounts

/-! ### 4. Strictly-Certifiable Zero-Allocation Lowering (`DslGenericEntry` + `DslCpiEffect`) -/

/-- 4-arg (`<= 5` sBPF regs) unrolled state & linkage validator (`verifiedBody_eq`). -/
@[noinline] def checkLiqStateDsl (dex mkt pfl : AccountView) (pid : Ptr) : SolanaM UInt64 :=
  unroll_entry_flat [liqStateQuery, slot3]
    (liqStateQuery.run ⟨slot3 dex mkt pfl, ⟨0, 0⟩, pid⟩ : SolanaM UInt64)

/-- 5-arg (`<= 5` sBPF regs) unrolled vault & mint custody validator (`verifiedBody_eq`). -/
@[noinline] def checkLiqCustodyDsl (dex liqTok mint vault tokProg : AccountView) : SolanaM Unit :=
  unroll_entry_flat [liqCustodyQuery, checkTokenProgQuery, slot5]
    (liqCustodyQuery.run ⟨slot5 dex liqTok mint vault tokProg, ⟨0, 0⟩, 0⟩ : SolanaM Unit)

/-- Zero-allocation SPL `TransferChecked` payout (`rfl`-equal to `liqFeeSplCall.run`). -/
@[inline] def runLiqFeeCpi (dex liqTok mint vault tokProg : AccountView)
    (dec bump : UInt8) (fee : UInt64) : SolanaM Unit :=
  tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

theorem runLiqFeeCpi_eq_splCall (cur : Query.Cursor LiqSlot) (dec bump : UInt8) (fee : UInt64) :
    runLiqFeeCpi (cur.slot LIQ_DEX) (cur.slot LIQ_TOK) (cur.slot LIQ_MINT)
      (cur.slot LIQ_VAULT) (cur.slot LIQ_TOKPROG) dec bump fee =
    liqFeeSplCall.run ⟨dec, bump⟩ fee cur := rfl

abbrev Liq7Tuple :=
  AccountView × AccountView × AccountView × AccountView ×
    AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr

/-- Zero-allocation unrolled `DslGenericEntry.withPrefixFlat 7` prefix unpacker (`verifiedBody_eq`). -/
@[inline] def unpackLiq7Flat (input : Ptr) : SolanaM Liq7Tuple :=
  unroll_entry_flat
    (withPrefixFlat 7 input PErr.aliasedAccounts (fun cur =>
      Pure.pure (cur.slot LIQ_DEX, cur.slot LIQ_MKT, cur.slot LIQ_PFL,
        cur.slot LIQ_TOK, cur.slot LIQ_MINT, cur.slot LIQ_VAULT,
        cur.slot LIQ_TOKPROG, cur.ix, cur.pid)) : SolanaM Liq7Tuple)

/-- Compiled Op 12 (`IxOp.liquidate`) handler using `DslGenericEntry.withPrefixFlat 7`,
    declarative `Query` validators (`checkLiqStateDsl`, `checkLiqCustodyDsl`), and
    `DslCpiEffect` (`runLiqFeeCpi` = `liqFeeSplCall.run`). -/
def handleLiquidateDsl (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) ← unpackLiq7Flat input
  let n ← Input.numAccounts input
  let mode ← loadOptU8 ix.ptr ix.len 1
  SolanaM.require (mode <= 1) PErr.invalidParams
  let reqQty ← loadOptU64 ix.ptr ix.len 2
  let mid ← checkLiqStateDsl dex mkt pfl pid
  checkLiqCustodyDsl dex liqTok mint vault tokProg
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  let curSlot ← Kernels.getClockSlot
  checkOracleFresh mData curSlot
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt fData slotIdx
  Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
  let oiSide0 ← loadU64 mData (if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
  SolanaM.require (oiSide0 > 0) PErr.adlHaircutActive
  let shortfall ← settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
  let freeCap ← PortfolioHeader.get_capital fData
  let legLock ← Leg.get_lockedMm lp
  let legMm ← Leg.get_cachedMm lp
  let posPnl ← Leg.get_posPnl lp
  let rawClose :=
    if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB
    else reqQty
  let remRaw := rawB - rawClose
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor tokProg
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else Pure.pure 0
      Pure.pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor tokProg else Pure.pure 0
      Pure.pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 trailCnt
  checkAllLegsFreshLoop fData freshCtx curSlot 0 false
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let markP ← Market.get_markPrice mData
  let closeEff ← sideEffQty mData side rawClose
  let notional ← mulDiv64Ceil closeEff markP POS_SCALE
  let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps mData) BPS_DEN
  let liqFee := if maxFee < availCap then maxFee else availCap
  if remRaw > 0 then
    let minMm ← Market.get_minMm mData
    let mmBps ← Market.get_mmBps mData
    let isLong := side == SIDE_LONG
    let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let remEff ← effQtyCeil remRaw oiSide rawSide
    let remCap ← legCloseCap remRaw oiSide rawSide
    let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
      PErr.invalidParams
  if liqFee > 0 then
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then PortfolioHeader.set_capital fData (freeCap - feeFree)
    if feeLock > 0 then
      Leg.set_lockedMm lp (legLock - feeLock)
      let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
    let _ ← Dex.sub_totalCapital dData liqFee
    let _ ← Dex.sub_vaultBalance dData liqFee
    let dec ← Dex.get_decimals dData
    let bump ← Dex.get_vaultBump dData
    runLiqFeeCpi dex liqTok mint vault tokProg dec bump liqFee
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    AccountView.requireNonDup liqPfl PErr.aliasedAccounts
    AccountView.requireNonDup liqOwner PErr.aliasedAccounts
    AccountView.requireSigner liqOwner
    AccountView.requireWritable liqPfl
    requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
    let lData := AccountView.dataPtr liqPfl
    PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
    let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
    let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
    creditLegRaw mData lData liqSlot side rawClose curSlot
    requirePortfolioIm lData freshCtx curSlot
  else
    if (← Market.get_status mData) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
      else
        closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
    else
      let oiL ← Market.get_oiLong mData
      let oiS ← Market.get_oiShort mData
      let rL ← Market.get_rawBasisLong mData
      let rS ← Market.get_rawBasisShort mData
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
      let eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      let remOi := minOi - eff
      let sameSideRem := if side == SIDE_LONG then rL' else rS'
      let belowFloor :=
        (eff == minOi && sameSideRem > 0) ||
        (eff < minOi &&
         ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
          (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
      if belowFloor then
        Market.set_status mData STATUS_WINDDOWN
        if side == SIDE_LONG then
          closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        Market.set_oiLong mData oiL'
        Market.set_oiShort mData oiS'
        Market.set_rawBasisLong mData rL'
        Market.set_rawBasisShort mData rS'
        Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
        Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- Standalone certified entrypoint for Op 12 (`IxOp.liquidate`) isolation testing. -/
def liquidateDslEntry (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (handleLiquidateDsl input) s

/-! ### 5. Canonical Transaction Builders & `DslLedger` Footprint Spec -/

/-- Canonical account list for Op 12 (`IxOp.liquidate`) in Mode 0 or Mode 1. -/
def liquidateMetas (dex mkt pfl liqTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId)
    (mode1 : Option (Pubkey × Pubkey) := none)
    (trail : List Pubkey := []) : List TxAccMeta :=
  let base :=
    [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩, ⟨liqTok, true⟩
    , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]
  let extra := match mode1 with
    | some (liqPfl, liqOwner) => [⟨liqPfl, true⟩, ⟨liqOwner, false⟩]
    | none => []
  base ++ extra ++ trail.map fun k => ⟨k, false⟩

/-- Canonical 10-byte instruction data `[12, mode:u8, reqQty:u64 LE]`. -/
def liquidateIx (mode : UInt8) (reqQty : UInt64 := 0) : ByteArray :=
  ⟨⟨[IxOp.liquidate, mode] ++ u64ToLeBytes reqQty⟩⟩

/-- `DslLedger.LedgerSpec` tracking a DEX's 5-bucket liabilities (`C + I + R + F + B`). -/
def dexLiabilityLedger (dexKey : Pubkey) : LedgerSpec where
  keys := [dexKey]
  nodup := by simp
  contrib := fun _ oa => match oa with
    | some a =>
      let d := Dex.readBytes a.data
      d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
        d.totalRewards.toNat + d.totalBuffer.toNat
    | none => 0

end Percolator.Core.Impl
