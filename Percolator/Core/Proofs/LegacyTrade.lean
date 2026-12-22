import Percolator.Core.TradeAndLiqOps

/-!
# Percolator.Core.Proofs.LegacyTrade

NOT DEPLOYED. `Percolator.Core.entrypoint` does not reach any definition of this file, and no
`Audit/` statement mentions one. It keeps the old imperative text of Op 10 (`handleRefreshLeg`) and
Op 11 (`handleTrade`) and three old guard helpers, only as a reference for proofs.

The deployed handlers are `Impl.handleRefreshLegDsl` and `Impl.handleTradeDsl` in
`Percolator/Core/Impl/TradeDsl.lean`. `TypedRefreshDslBridge.handleRefreshLegDsl_iff_old` and
`TypedTradeDslBridge.handleTradeDsl_iff_old` prove that they succeed with the same final state as
this text; the proofs about Op 10 and Op 11 step through this text and transfer through these theorems.
`LiquidateBaseAccs` and `checkDexMarketPortfolio` serve the proofs of Op 12, Op 10 and Op 13.
-/
namespace Percolator.Core.TradeAndLiqOps

open LeanSVM hiding getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify (checkOwnedMagic isNonDupAcc)
open Percolator
open Kernels

svm_accounts TradePrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex    : readOnly
  | mkt    : readOnly
  | pflL   : readOnly
  | ownerL : readOnly
  | pflS   : readOnly
  | ownerS : readOnly, dup_of 3

svm_accounts LiquidateBaseAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : readOnly
  | mkt      : readOnly
  | pfl      : readOnly
  | liqTok   : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly

@[inline] private def checkDexMarketPortfolio (dex mkt pfl : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

/-! ### Op 10 (`RefreshLeg`): Permissionless Single-Leg Refresh & Bankrupt Probe -/

def handleRefreshLeg (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
  checkDexMarketPortfolio dex mkt pfl progId
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch

  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let curSlot ← getClockSlot
  -- NOTE: Do NOT call `checkOracleFresh` in `handleRefreshLeg`!
  -- A stale/abandoned market has frozen `markPrice` (`dK = 0`), so refreshing it settles 0 new PnL
  -- while keeping its full `cachedMm`/`cachedIm` locked — preventing an adversarial permissionless
  -- market from stalling its oracle to DoS-freeze `Liquidate` or `Withdraw` on other legs!

  let mid ← Market.get_marketId mData
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt fData slotIdx
  Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch

  -- Permissionless `optFlag == 2` (`probeBankrupt`): verifies this leg is genuinely bankrupt
  -- (`loss > posPnl + freeCap + lockedMm`) WITHOUT mutating balances/`entryK`, stamping
  -- `(bankruptMark = 1, lastRefreshSlot = curSlot)` so 2-bankrupt-leg portfolios NEVER deadlock
  -- `handleLiquidate` while healthy/winning cross-margin legs can NEVER be bypassed!
  let optFlag ← if ix.len >= 2 then loadU8 ix.ptr 1 else pure 0
  if optFlag == 2 then
    let side ← Leg.get_side lp
    let rawB ← Leg.get_rawBasis lp
    SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
    let kSide  ← if side == SIDE_LONG then Market.get_kLong mData else Market.get_kShort mData
    let entryK ← Leg.get_entryK lp
    SolanaM.require (entryK > kSide) PErr.positionHealthy
    let loss     ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
    let avail1   ← checkedAdd64 (← Leg.get_posPnl lp) (← PortfolioHeader.get_capital fData)
    let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
    SolanaM.require (loss > availTot) PErr.positionHealthy
    Leg.set_bankruptMark lp 1
    Leg.set_lastRefreshSlot lp curSlot
  else
    SolanaM.require (optFlag == 0) PErr.invalidParams
    let _ ← settleAndRefreshLeg dData mData fData slotIdx curSlot false
    freeLegIfEmpty fData slotIdx

/-! ### Op 11 (`Trade`): Bilateral Signed Trade & Auto-Netted Flip -/

def handleTrade (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pflL, ownerL, pflS, ownerS, ix, progId) ← TradePrefixAccs.unpack input
  SolanaM.require (ix.len >= 10) Err.invalidInstructionData
  requireSigner ownerL
  requireSigner ownerS
  requireWritable dex
  requireWritable mkt
  requireWritable pflL
  requireWritable pflS
  requireKeyNe (AccountView.keyPtr pflL) (AccountView.keyPtr pflS) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pflL progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic pflS progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

  let dData  := AccountView.dataPtr dex
  let mData  := AccountView.dataPtr mkt
  let fLData := AccountView.dataPtr pflL
  let fSData := AccountView.dataPtr pflS
  Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fLData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fSData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner fLData (AccountView.keyPtr ownerL) PErr.ownerMismatch
  PortfolioHeader.require_owner fSData (AccountView.keyPtr ownerS) PErr.ownerMismatch

  let mode      ← loadU8  ix.ptr 1
  let qty       ← loadU64 ix.ptr 2
  let execPrice ← if ix.len >= 18 then loadU64 ix.ptr 10 else pure 0
  SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
  let nAccs ← numAccounts input
  let trailCnt := if nAccs > 6 then nAccs - 6 else 0
  let trailStart ← if trailCnt > 0 then do
      -- Slot 5 (`ownerS`) may be a duplicate stub; advance from non-dup slot 4 (`pflS`).
      let ownerSRaw ← AccountView.nextCursor pflS
      AccountView.nextCursor ownerSRaw
    else pure 0
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0  progId
  storeU64 freshCtx 8  mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 trailCnt
  let args ← stackAlloc 40
  storeU64 args 0  (AccountView.keyPtr mkt)
  storeU64 args 8  mode.toUInt64
  storeU8  args 9  1
  storeU64 args 16 qty
  storeU64 args 24 execPrice
  storeU64 args 32 freshCtx
  if mode == 4 then
    tradeNettedCore dData mData fLData fSData args
  else
    tradeCore dData mData fLData fSData args

end Percolator.Core.TradeAndLiqOps
