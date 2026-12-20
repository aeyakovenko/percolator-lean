import Percolator.Core.Kernels
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.TypedAccounts
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedTrail
import LeanSVM.Verify.QueryByte

namespace Percolator.Core.SimpleOps

open LeanSVM LeanSVM.Math
open LeanSVM.CPI (systemTransfer systemAllocateSigned systemAssignSigned tokenInitializeAccount3)
open LeanSVM.Verify (checkOwned checkOwnedMagic checkUninitErr isNonDupAcc zeroWordsRun)
open Kernels (checkAllLegsFlatLoop checkFundingCfg checkSysProg checkTokenProg pubkeyIsZero sweepResolvedDust)
open Percolator.TypedAccounts
open Percolator.Core.Impl.SimpleOpsDsl

@[inline] private def checkFreshAccount (acc : AccountView) (progId : Ptr)
    (size : UInt64) : SolanaM Unit := do
  AccountView.requireWritable acc
  checkOwned acc progId size
  checkUninitErr acc

/-- Initialize the DEX and create its SPL Token vault (op 0). -/
def handleInitDex (input : Ptr) : SolanaM Unit := do
  let (dex, admin, mint, vaultPda, tokProg, sysProg, ix, progId) ← Lifecycle.InitDexAccs.unpack input
  SolanaM.require (ix.len >= 12) Err.invalidInstructionData
  AccountView.requireSigner admin
  AccountView.requireWritable vaultPda
  SolanaM.require (!(← AccountView.isSigner vaultPda)) PErr.invalidParams
  checkFreshAccount dex progId Dex.size
  checkTokenProg tokProg
  checkSysProg sysProg
  let vaultBump    ← loadU8  ix.ptr 1
  let decimals     ← loadU8  ix.ptr 2
  let allowFreeze  ← loadU8  ix.ptr 3
  let rentLamports ← loadU64 ix.ptr 4
  SolanaM.require (allowFreeze <= 1 && rentLamports >= 2_039_280) PErr.invalidParams

  -- Validate SPL / Token-2022 `quoteMint`: owned by `tokProg`, valid 82B base Mint or
  -- KYC-safe extended Token-2022 Mint (when `allowFreeze == 1`), matching `decimals` (byte 44),
  -- and by default (`allowFreeze == 0`) requiring `freeze_authority == COption::None`.
  -- Opt-in `allowFreeze == 1` enables KYC/issuer stablecoins (including `DefaultAccountState`,
  -- `PermanentDelegate`, metadata) while rejecting accounting/ABI-breaking extensions.
  LeanSVM.Token2022.requireCollateralMint mint tokProg decimals (allowFreeze == 1)
    Err.illegalOwner
    Err.invalidAccountData
    Err.uninitializedAccount
    PErr.invalidParams

  -- Create & initialize the `DexVault` PDA token account on-chain (works on real clusters &
  -- immune to 1-lamport pre-funding griefing; runtime enforces PDA seeds ["dvlt", dex, bump]!).
  let curLam ← AccountView.lamports vaultPda
  if curLam < rentLamports then
    systemTransfer sysProg admin vaultPda (rentLamports - curLam)
  systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
  systemAssignSigned   sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
  tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)

  let dData := AccountView.dataPtr dex
  zeroWordsRun dData (Dex.size >>> 3)
  Dex.set_magic dData MAGIC_DEX
  Dex.set_vaultBump dData vaultBump
  Dex.set_decimals dData decimals
  Dex.set_allowFreeze dData allowFreeze
  Dex.copy_quoteMint dData (AccountView.keyPtr mint)
  Dex.copy_vaultPda dData (AccountView.keyPtr vaultPda)
  Dex.set_nextMarketId dData 1

/-- Create an isolated market and set its immutable risk parameters (op 2). -/
def handleCreateMarket (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, mint, oracleAuth, ix, progId) ← Lifecycle.CreateMarketAccs.unpack input
  SolanaM.require (ix.len >= 81) Err.invalidInstructionData
  AccountView.requireWritable dex
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkFreshAccount mkt progId Market.size

  let dData := AccountView.dataPtr dex
  Dex.require_quoteMint dData (AccountView.keyPtr mint) PErr.mintMismatch

  let initPrice    ← loadU64 ix.ptr 1
  let imBps        ← loadU64 ix.ptr 9
  let mmBps        ← loadU64 ix.ptr 17
  let liqFeeBps    ← loadU64 ix.ptr 25
  let tradeFeeBps  ← loadU64 ix.ptr 33
  let maxMoveBps   ← loadU64 ix.ptr 41
  let maxOi        ← loadU64 ix.ptr 49
  let maxStaleness ← loadU64 ix.ptr 65
  let minMm        ← loadU64 ix.ptr 73
  let fundingCfg   ← if ix.len >= 121 then loadU64 ix.ptr 113 else pure 0
  let maxFrontBps  ← if ix.len >= 123 then loadU16 ix.ptr 121 else pure 0

  SolanaM.require (minMm > 0) PErr.invalidParams
  SolanaM.require (maxFrontBps.toUInt64 <= BPS_DEN) PErr.invalidParams
  if tradeFeeBps > 0 then
    SolanaM.require (ix.len >= 113) PErr.invalidParams
    SolanaM.require (!(← pubkeyIsZero (ix.ptr + 81))) PErr.invalidParams
  SolanaM.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
  SolanaM.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
  SolanaM.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
  -- Gap #1 + #7 Fix (Solana K+1 = 5-slot triggering + 4-slot leader window + liqFee at p5!):
  -- `k5MoveBps = 5*m + ceil(12*m^2 / 10000)` strictly bounds `((10000+m)^5 - 10000^5) / 10000^4`
  -- for all `m <= 1500`, `liqAtP5 = liqFeeBps + ceil(liqFeeBps * k5MoveBps / 10000)` bounds
  -- `liqFee` computed at post-jump `p5`, AND Gap B (`mmBps + maxMoveBps <= imBps`) blocks same-slot sandwich!
  SolanaM.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
  let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
  let liqAtP5   := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
  SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mmBps &&
                   (← checkedAdd64 mmBps maxMoveBps) <= imBps) PErr.invalidParams
  SolanaM.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
  checkFundingCfg fundingCfg
  let initNot ← mulDiv64Ceil maxOi initPrice POS_SCALE
  SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams

  let mid ← Dex.get_nextMarketId dData
  Dex.set_nextMarketId dData (← checkedAdd64 mid 1)

  let mData := AccountView.dataPtr mkt
  zeroWordsRun mData (Market.size >>> 3)
  Market.set_magic mData MAGIC_MARKET
  Market.set_status mData STATUS_ACTIVE
  Market.set_maxFrontBps mData maxFrontBps
  Market.set_marketId mData mid
  Market.copy_dex mData (AccountView.keyPtr dex)
  Market.copy_oracleAuth mData (AccountView.keyPtr oracleAuth)
  Market.set_markPrice mData initPrice
  Market.set_lastOracleSlot mData (← Kernels.getClockSlot)
  Market.set_maxStaleness mData maxStaleness
  Market.set_imBps mData imBps
  Market.set_mmBps mData mmBps
  Market.set_liqFeeBps mData liqFeeBps
  Market.set_tradeFeeBps mData tradeFeeBps
  Market.set_maxMoveBps mData maxMoveBps
  Market.set_maxOi mData maxOi
  Market.set_adlLong mData ADL_ONE
  Market.set_adlShort mData ADL_ONE
  Market.set_kLong mData K_ZERO
  Market.set_kShort mData K_ZERO
  Market.set_minMm mData minMm
  if ix.len >= 113 then
    Market.copy_rewardRecipient mData (ix.ptr + 81)
  Market.set_fundingCfg mData fundingCfg
  Market.set_premiumEwma mData PREM_ZERO
  if ix.len >= 155 then
    Market.copy_insuranceAuth mData (ix.ptr + 123)
  if ix.len >= 187 then
    Market.copy_bufferAuth mData (ix.ptr + 155)

/-- Exact winner-side credit per `deltaK`: `⌊oiW · deltaK / rW⌋` (`rW == 0 ∨ oiW ≥ rW` ⇒ `deltaK`).
    Mirrors the loser's `⌈oiL · deltaK / rL⌉` debit, so with `oiW = oiL` the pair never creates money
    and a flat round trip bleeds at most 1 k-unit per raw (no `adl`-floor 50% bleed). -/
@[inline] def winnerGainK (oiW rW deltaK : UInt64) : SolanaM UInt64 := do
  if rW == 0 || oiW >= rW then return deltaK else mulDiv64 oiW deltaK rW

def applySidePay (mData : Ptr) (winLong : Bool) (delta : UInt64) : SolanaM Unit := do
  if delta == 0 then return ()
  let oiW ← if winLong then Market.get_oiLong mData else Market.get_oiShort mData
  let rW ← if winLong then Market.get_rawBasisLong mData else Market.get_rawBasisShort mData
  let oiL ← if winLong then Market.get_oiShort mData else Market.get_oiLong mData
  let rL ← if winLong then Market.get_rawBasisShort mData else Market.get_rawBasisLong mData
  let deltaK ← checkedMul64 delta K_SCALE
  let gain ← winnerGainK oiW rW deltaK
  if winLong then
    let _ ← Market.add_kLong mData gain
  else
    let _ ← Market.add_kShort mData gain
  let loss ← if rL == 0 then pure deltaK else mulDiv64Ceil oiL deltaK rL
  if winLong then
    let _ ← Market.sub_kShort mData loss
  else
    let _ ← Market.sub_kLong mData loss

/-- Historical per-update linear decay. A legacy zero word denotes a neutral premium. -/
@[inline] def oraclePremium (empty : Bool) (cfg dt stored : UInt64) : UInt64 :=
  let slots := (cfg >>> 48) &&& 0xFFFF
  if empty then PREM_ZERO
  else if slots == 0 || dt == 0 then stored
  else if dt >= slots || stored == 0 then PREM_ZERO
  else if stored >= PREM_ZERO then PREM_ZERO + (stored - PREM_ZERO) * (slots - dt) / slots
  else PREM_ZERO - (PREM_ZERO - stored) * (slots - dt) / slots

/-- Apply a price and funding update from the market oracle (op 4). -/
def handleUpdateOracle (input : Ptr) : SolanaM Unit := do
  let (mkt, oracleAuth, ix, progId) ← Lifecycle.UpdateOracleAccs.unpack input
  SolanaM.require (ix.len >= 18) Err.invalidInstructionData
  AccountView.requireSigner oracleAuth
  AccountView.requireWritable mkt
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← Market.get_status mData) == STATUS_ACTIVE) PErr.invalidStatus
  Market.require_oracleAuth mData (AccountView.keyPtr oracleAuth) PErr.unauthorized

  -- Per-slot rate limit: strictly 1 oracle step per slot (enforces `oracle_clamp_zero_bad_debt`!)
  let curSlot ← Kernels.getClockSlot
  let lastSlot ← Market.get_lastOracleSlot mData
  SolanaM.require (curSlot > lastSlot) PErr.oracleSameSlot

  let newPrice ← loadU64 ix.ptr 1
  let fundSign ← loadU8  ix.ptr 9
  let fundE6   ← loadU64 ix.ptr 10
  SolanaM.require (newPrice > 0 && newPrice <= MAX_PRICE) PErr.invalidParams

  let oldPrice ← Market.get_markPrice mData
  let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rL  ← Market.get_rawBasisLong mData
  let rS  ← Market.get_rawBasisShort mData
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  if isEmpty then
    -- Empty market fast-snap: once all positions have closed out (`OI == 0 ∧ rawBasis == 0`),
    -- snap `markPrice` directly to live spot in 1 slot (requiring `fundSign == 0 && fundE6 == 0`).
    SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
  else
    let rawMaxMove ← Market.get_maxMoveBps mData
    let effMaxMove :=
      if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
    let maxAllowed ← mulDiv64 oldPrice effMaxMove BPS_DEN
    SolanaM.require (diff <= maxAllowed) PErr.oracleClamp

    let fundingCfg ← Market.get_fundingCfg mData
    if fundingCfg == 0 then
      SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
    else
      let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
      let remBudget := maxAllowed - diff
      let dt := curSlot - lastSlot
      let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
      let maxFundDelta ←
        if dtCap == 0 || remBudget == 0 then pure 0
        else mulDiv64 oldPrice (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)
      let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
      SolanaM.require (fundSign <= 1 && fundE6 <= fundCap) PErr.oracleClamp

  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  -- Combine price move & funding into ONE single net `applySidePay` call:
  -- cuts post-ADL loser ceil dust in half (≤ 1 k-unit/step instead of 2) AND eliminates
  -- opposing-direction round-trip bleed while saving CU!
  let (netLong, netDelta) : Bool × UInt64 :=
    if newPrice > oldPrice then
      if fundE6 == 0 then (true, diff)
      else if fundSign != 0 then (true, diff + fundE6)
      else if diff >= fundE6 then (true, diff - fundE6)
      else (false, fundE6 - diff)
    else if oldPrice > newPrice then
      if fundE6 == 0 then (false, diff)
      else if fundSign == 0 then (false, diff + fundE6)
      else if diff >= fundE6 then (false, diff - fundE6)
      else (true, fundE6 - diff)
    else
      (fundSign != 0, fundE6)
  if netDelta > 0 then
    applySidePay mData netLong netDelta

  let cfg ← Market.get_fundingCfg mData
  let premium ← Market.get_premiumEwma mData
  Market.set_premiumEwma mData (oraclePremium isEmpty cfg (curSlot - lastSlot) premium)
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot

/-- Initialize a portfolio with all leg slots empty (op 5). -/
def handleInitPortfolio (input : Ptr) : SolanaM Unit :=
  runStrict3 initPortfolioHandler (Pure.pure 0) PErr.aliasedAccounts input

open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query in
/-- Only a stale oracle permits the transition from active to wind-down. -/
@[inline] def windDownAction : Query.ByteUpdate Unit Unit where
  target := ()
  offset := Market.statusOff
  read := do
    check (← writable ()) Err.invalidAccountData
    check (← same (.owner ()) .program) Err.illegalOwner
    check ((← size ()) == Market.size) Err.invalidAccountData
    check ((← tag () 0) == MAGIC_MARKET) PErr.invalidMagic
    check ((← byte () Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
  value := fun _ slot => do
    let last ← word () Market.lastOracleSlotOff
    let limit ← word () Market.maxStalenessOff
    let age := if slot >= last then slot - last else 0
    check (age > limit) PErr.oracleNotStale
    return STATUS_WINDDOWN

/-- Start a permissionless wind-down when the market oracle is stale (op 14). -/
def handleStartWindDown (input : Ptr) : SolanaM Unit := do
  let (mkt, ix, pid) ← LeanSVM.Verify.unpack1 input PErr.aliasedAccounts
  windDownAction.run Kernels.getClockSlot ⟨fun _ => mkt, ix, pid⟩

/-- Resolve a wind-down market once all open interest and active legs are cleared (op 16). -/
def handleResolveMarket (input : Ptr) : SolanaM Unit :=
  runStrict2 resolveMarketHandler (Pure.pure 0) PErr.aliasedAccounts input

svm_accounts CloseAccountAccs (dupErr := PErr.aliasedAccounts) where
  | acc       : readOnly
  | authority : readOnly
  | dest      : readOnly, dup_of 1

@[noinline] def runCloseAccount (acc authority dest ixPtr ixLen : UInt64) : SolanaM Unit :=
  runDirectClose closeAccountHandler (Pure.pure 0)
    ⟨fun | .a0 => acc | .a1 => authority | .a2 => dest, ⟨ixPtr, ixLen⟩, ixPtr + ixLen⟩

/-- Tombstone an empty portfolio or drained resolved market and reclaim its rent (op 19). -/
def handleCloseAccount (input : Ptr) : SolanaM Unit := do
  let (acc, authority, dest, ix, _) ← CloseAccountAccs.unpack input
  runCloseAccount acc authority dest ix.ptr ix.len

/-- Bind or clear the portfolio matcher context (op 22). -/
def handleSetPortfolioMatcher (input : Ptr) : SolanaM Unit := do
  let (pfl, owner, _, progId) ← Lifecycle.SetPortfolioMatcherBaseAccs.unpack input
  AccountView.requireWritable pfl
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  let fData := AccountView.dataPtr pfl
  PortfolioHeader.require_owner fData (AccountView.keyPtr owner) PErr.ownerMismatch
  if (← Input.numAccounts input) >= 3 then
    let matcherCtx ← AccountView.nextCursor owner
    SolanaM.require (← isNonDupAcc matcherCtx) PErr.aliasedAccounts
    PortfolioHeader.copy_matcherCtx fData (AccountView.keyPtr matcherCtx)
  else
    zeroWordsRun (PortfolioHeader.ptr_matcherCtx fData) 4

end Percolator.Core.SimpleOps
