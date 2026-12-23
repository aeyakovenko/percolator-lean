import LeanSVM.Verify.TypedRecord
import Percolator.Core.Records

/-!
# Percolator.Core.Proofs.Records

The statements about Core's records (`svm_record_theorems`: a read is a field of `readBytes`, a `set` list changes
the named fields only, ...) and their match to the `Layout` structs: `layout_readBytes` says that every field of the
old struct is read at the same byte by the record.
-/
set_option autoImplicit false

namespace Percolator.Core.Rec

open LeanSVM LeanSVM.Verify

svm_record_theorems Dex
svm_record_theorems Market
svm_record_theorems Portfolio
svm_record_theorems Leg

/-- The new DEX is the `Layout` DEX without its last 48 bytes: every field that is left stands at the same byte. -/
theorem Dex.layout_readBytes (data : ByteArray) :
    let old := Percolator.Dex.readBytes data
    Dex.readBytes data = {
      version := old.version, vaultBump := old.vaultBump, decimals := old.decimals,
      allowFreeze := old.allowFreeze, quoteMint := old.quoteMint, vaultPda := old.vaultPda,
      nextMarketId := old.nextMarketId, nextPortfolioId := old.nextPortfolioId } := rfl

theorem Dex.layout_size : Dex.size + 48 = Percolator.Dex.size := rfl

theorem Dex.layout_marker : Dex.marker = Percolator.MAGIC_DEX := rfl

/-- The `Layout` struct that holds the same bytes. -/
def Market.toLayout (marker : UInt32) (r : Market) : Percolator.Market :=
  { magic := marker,
    status := r.status,
    maxFrontBps := r.maxFrontBps,
    marketId := r.marketId,
    dex := r.dex,
    oracleAuth := r.oracleAuth,
    markPrice := r.markPrice,
    lastOracleSlot := r.lastOracleSlot,
    windDownSlot := r.windDownSlot,
    exitWindow := r.exitWindow,
    maxStaleness := r.maxStaleness,
    imBps := r.imBps,
    mmBps := r.mmBps,
    liqFeeBps := r.liqFeeBps,
    tradeFeeBps := r.tradeFeeBps,
    maxMoveBps := r.maxMoveBps,
    maxOi := r.maxOi,
    realizedPool := r.realizedPool,
    insurance := r.insurance,
    totalPosPnl := r.totalPosPnl,
    totalInsShares := r.totalInsShares,
    oiLong := r.oiLong,
    oiShort := r.oiShort,
    rawBasisLong := r.rawBasisLong,
    rawBasisShort := r.rawBasisShort,
    adlLong := r.adlLong,
    adlShort := r.adlShort,
    kLong := r.kLong,
    kShort := r.kShort,
    resolvedNum := r.resolvedNum,
    resolvedDen := r.resolvedDen,
    activeLegs := r.activeLegs,
    minMm := r.minMm,
    rewardAccrued := r.rewardAccrued,
    rewardRecipient := r.rewardRecipient,
    fundingCfg := r.fundingCfg,
    premiumEwma := r.premiumEwma,
    insFronted := r.insFronted,
    insuranceAuth := r.insuranceAuth,
    buffer := r.buffer,
    bufferAuth := r.bufferAuth,
    cumFronted := r.cumFronted,
    cumRepaid := r.cumRepaid,
    cumBadDebtPaid := r.cumBadDebtPaid }

/-- Every field of `Percolator.Market` is read at the same byte by the record. -/
theorem Market.layout_readBytes (data : ByteArray) :
    Percolator.Market.readBytes data = Market.toLayout (byteArrayReadU32 data 0) (Market.readBytes data) := rfl

theorem Market.layout_size : Market.size = Percolator.Market.size := rfl

theorem Market.layout_marker : Market.marker = Percolator.MAGIC_MARKET := rfl

/-- The `Layout` struct that holds the same bytes. -/
def Portfolio.toLayout (marker : UInt32) (r : Portfolio) : Percolator.PortfolioHeader :=
  { magic := marker,
    legCount := r.legCount,
    portfolioId := r.portfolioId,
    totalLockedMm := r.totalLockedMm,
    dex := r.dex,
    owner := r.owner,
    capital := r.capital,
    totalMm := r.totalMm,
    totalIm := r.totalIm,
    matcherCtx := r.matcherCtx }

/-- Every field of `Percolator.PortfolioHeader` is read at the same byte by the record. -/
theorem Portfolio.layout_readBytes (data : ByteArray) :
    Percolator.PortfolioHeader.readBytes data = Portfolio.toLayout (byteArrayReadU32 data 0) (Portfolio.readBytes data) := rfl

theorem Portfolio.layout_size : Portfolio.size = Percolator.PortfolioHeader.size := rfl

theorem Portfolio.layout_marker : Portfolio.marker = Percolator.MAGIC_PORTFOLIO := rfl

/-- The `Layout` struct that holds the same bytes. -/
def Leg.toLayout (r : Leg) : Percolator.Leg :=
  { active := r.active,
    side := r.side,
    bankruptMark := r.bankruptMark,
    postOracle := r.postOracle,
    marketId := r.marketId,
    market := r.market,
    rawBasis := r.rawBasis,
    entryK := r.entryK,
    posPnl := r.posPnl,
    cachedMm := r.cachedMm,
    cachedIm := r.cachedIm,
    lastRefreshSlot := r.lastRefreshSlot,
    lockedMm := r.lockedMm }

/-- Every field of `Percolator.Leg` is read at the same byte by the record. -/
theorem Leg.layout_readBytes (data : ByteArray) :
    Percolator.Leg.readBytes data = Leg.toLayout (Leg.readBytes data) := rfl

theorem Leg.layout_size : Leg.size = Percolator.Leg.size := rfl

end Percolator.Core.Rec
