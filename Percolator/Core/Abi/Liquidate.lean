import Percolator.Core.Audit.Liquidate
import Percolator.Core.Abi.Fixtures
import LeanSVM.Svm.WitnessKit

/-!
# Percolator.Core.Abi.Liquidate

Executable `#guard` ABI tests directly exercising REAL compiled `Percolator.Core.entrypoint`
(and `serializeTx` / `commitTx`) on Op 12 (`IxOp.liquidate`, `TradeAndLiqOps.handleLiquidate`):
- Healthy victim rejected (`PErr.positionHealthy`),
- Invalid mode (`mode = 2`) rejected (`PErr.invalidParams`),
- Mode-0 solvent liquidation (`shortfall = 0`) rejected (`PErr.invalidParams`),
- Unsigned Mode-1 takeover rejected (`Err.missingRequiredSignature`),
- Mode-1 takeover of under-margin victim succeeding with positive SPL fee (`50_000`),
  victim leg flattened, liquidator leg credited, and `buffer`/`cumBadDebtPaid` untouched,
- Mode-0 bankruptcy close of insolvent victim succeeding with `fee = 0`, victim leg flattened,
  and market OI/rawBasis reduced.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core Percolator.Core.Audit

abbrev abiLiqPflKey : Pubkey := ⟨11, 11, 11, 11⟩
abbrev abiLiqOwnerKey : Pubkey := ⟨12, 12, 12, 12⟩

/-- Build a 136-byte `Dex` account with 5-bucket balances `(vBal, totCap, totBuf)`. -/
def mkLiqDexAcct (vBal totCap totBuf : UInt64) : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1,
    patchFieldList Dex.size.toNat
      [ (Dex.magicOff.toNat, u32ToLeBytes MAGIC_DEX)
      , (Dex.vaultBumpOff.toNat, [255])
      , (Dex.decimalsOff.toNat, [6])
      , (Dex.quoteMintOff.toNat, pubkeyToBytes abiWMintKey)
      , (Dex.vaultPdaOff.toNat, pubkeyToBytes abiVaultKey)
      , (Dex.vaultBalanceOff.toNat, u64ToLeBytes vBal)
      , (Dex.totalCapitalOff.toNat, u64ToLeBytes totCap)
      , (Dex.totalBufferOff.toNat, u64ToLeBytes totBuf) ], false⟩

/-- Build a 464-byte active `Market` account at `markPrice = 1_000_000`, `imBps = 5000`,
    `mmBps = 2800`, `liqFeeBps = 500`, `oi = rawBasis = 2_000_000`, `adl = ADL_ONE`. -/
def mkLiqMktAcct (kLong buf : UInt64) : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1,
    patchFieldList Market.size.toNat
      [ (Market.magicOff.toNat, u32ToLeBytes MAGIC_MARKET)
      , (Market.statusOff.toNat, [STATUS_ACTIVE])
      , (Market.dexOff.toNat, pubkeyToBytes abiDexKey)
      , (Market.markPriceOff.toNat, u64ToLeBytes 1_000_000)
      , (Market.lastOracleSlotOff.toNat, u64ToLeBytes 1)
      , (Market.maxStalenessOff.toNat, u64ToLeBytes 10)
      , (Market.imBpsOff.toNat, u64ToLeBytes 5000)
      , (Market.mmBpsOff.toNat, u64ToLeBytes 2800)
      , (Market.liqFeeBpsOff.toNat, u64ToLeBytes 500)
      , (Market.oiLongOff.toNat, u64ToLeBytes 2_000_000)
      , (Market.oiShortOff.toNat, u64ToLeBytes 2_000_000)
      , (Market.rawBasisLongOff.toNat, u64ToLeBytes 2_000_000)
      , (Market.rawBasisShortOff.toNat, u64ToLeBytes 2_000_000)
      , (Market.adlLongOff.toNat, u64ToLeBytes ADL_ONE)
      , (Market.adlShortOff.toNat, u64ToLeBytes ADL_ONE)
      , (Market.kLongOff.toNat, u64ToLeBytes kLong)
      , (Market.kShortOff.toNat, u64ToLeBytes 1_000_000)
      , (Market.activeLegsOff.toNat, u64ToLeBytes 2)
      , (Market.minMmOff.toNat, u64ToLeBytes 100)
      , (Market.bufferOff.toNat, u64ToLeBytes buf) ], false⟩

/-- Build a 976-byte victim `Portfolio` with 1 active long leg (`rawBasis = 1_000_000`). -/
def mkLiqVictimPflAcct (cap lockedMm entryK : UInt64) : ChainAcct :=
  let leg0Off := PortfolioHeader.size.toNat
  ⟨abiWPflKey, abiVaultPid, 1,
    patchFieldList PflOff.size.toNat
      [ (PortfolioHeader.magicOff.toNat, u32ToLeBytes MAGIC_PORTFOLIO)
      , (PortfolioHeader.legCountOff.toNat, [1])
      , (PortfolioHeader.totalLockedMmOff.toNat, u64ToLeBytes lockedMm)
      , (PortfolioHeader.dexOff.toNat, pubkeyToBytes abiDexKey)
      , (PortfolioHeader.ownerOff.toNat, pubkeyToBytes abiWOwnerKey)
      , (PortfolioHeader.capitalOff.toNat, u64ToLeBytes cap)
      , (PortfolioHeader.totalMmOff.toNat, u64ToLeBytes 280_000)
      , (PortfolioHeader.totalImOff.toNat, u64ToLeBytes 500_000)
      , (leg0Off + Leg.activeOff.toNat, [1])
      , (leg0Off + Leg.sideOff.toNat, [SIDE_LONG])
      , (leg0Off + Leg.postOracleOff.toNat, [1])
      , (leg0Off + Leg.marketOff.toNat, pubkeyToBytes abiWMktKey)
      , (leg0Off + Leg.rawBasisOff.toNat, u64ToLeBytes 1_000_000)
      , (leg0Off + Leg.entryKOff.toNat, u64ToLeBytes entryK)
      , (leg0Off + Leg.cachedMmOff.toNat, u64ToLeBytes 280_000)
      , (leg0Off + Leg.cachedImOff.toNat, u64ToLeBytes 500_000)
      , (leg0Off + Leg.lastRefreshSlotOff.toNat, u64ToLeBytes 1)
      , (leg0Off + Leg.lockedMmOff.toNat, u64ToLeBytes lockedMm) ], false⟩

/-- Build a 976-byte flat liquidator `Portfolio` owned by `abiLiqOwnerKey`. -/
def mkLiqTakerPflAcct (cap : UInt64) : ChainAcct :=
  ⟨abiLiqPflKey, abiVaultPid, 1,
    patchFieldList PflOff.size.toNat
      [ (PortfolioHeader.magicOff.toNat, u32ToLeBytes MAGIC_PORTFOLIO)
      , (PortfolioHeader.dexOff.toNat, pubkeyToBytes abiDexKey)
      , (PortfolioHeader.ownerOff.toNat, pubkeyToBytes abiLiqOwnerKey)
      , (PortfolioHeader.capitalOff.toNat, u64ToLeBytes cap) ], false⟩

/-- Mode-1 under-margin solvent takeover fixture (`fee = 50_000`, `vaultBalance = 1_000_000`). -/
def liqMode1Accts : List ChainAcct :=
  [ mkLiqDexAcct 1_000_000 800_000 200_000
  , mkLiqMktAcct 1_000_000 200_000
  , mkLiqVictimPflAcct 0 200_000 1_000_000
  , mkTokAcct abiWDestKey abiLiqOwnerKey 0
  , abiMintAcct
  , mkTokAcct abiVaultKey abiVaultKey 1_000_000
  , mkLiqTakerPflAcct 600_000 ]

/-- Healthy victim fixture on the same market (`capital = 100_000, lockedMm = 280_000 >= 280_000`). -/
def liqHealthyAccts : List ChainAcct :=
  [ mkLiqDexAcct 1_180_000 980_000 200_000
  , mkLiqMktAcct 1_000_000 200_000
  , mkLiqVictimPflAcct 100_000 280_000 1_000_000
  , mkTokAcct abiWDestKey abiLiqOwnerKey 0
  , abiMintAcct
  , mkTokAcct abiVaultKey abiVaultKey 1_180_000
  , mkLiqTakerPflAcct 600_000 ]

/-- Mode-0 bankruptcy fixture (`kLong = 0, entryK = 10^10` → loss `1_000_000`, `shortfall = 800_000`). -/
def liqMode0Accts : List ChainAcct :=
  [ mkLiqDexAcct 1_200_000 200_000 1_000_000
  , mkLiqMktAcct 0 1_000_000
  , mkLiqVictimPflAcct 0 200_000 10_000_000_000
  , mkTokAcct abiWDestKey abiLiqOwnerKey 0
  , abiMintAcct
  , mkTokAcct abiVaultKey abiVaultKey 1_200_000 ]

private def runLiqMode0 (c : Chain) (mode : UInt8) (reqQty : UInt64 := 0) : UInt64 × Chain :=
  let ms := liquidateMode0Metas abiDexKey abiWMktKey abiWPflKey abiWDestKey abiWMintKey abiVaultKey
  let ix := liquidateIx mode reqQty
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms [] ix abiVaultPid)
  (rc, if rc == 0 then commitTx c ms [] post else c)

private def runLiqMode1 (c : Chain) (sg : List Pubkey) (mode : UInt8 := 1) (reqQty : UInt64 := 0) :
    UInt64 × Chain :=
  let ms := liquidateMode1Metas abiDexKey abiWMktKey abiWPflKey abiWDestKey abiWMintKey abiVaultKey
    abiLiqPflKey abiLiqOwnerKey
  let ix := liquidateIx mode reqQty
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- 1. Healthy victim rejected with `PErr.positionHealthy`
#guard (runLiqMode1 (WitnessAuto.mkChain 1 liqHealthyAccts) [abiLiqOwnerKey]).1 == PErr.positionHealthy

-- 2. Invalid mode (`mode = 2`) rejected with `PErr.invalidParams`
#guard (runLiqMode1 (WitnessAuto.mkChain 1 liqMode1Accts) [abiLiqOwnerKey] 2).1 == PErr.invalidParams

-- 3. Mode-0 on solvent victim (`shortfall = 0`) rejected with `PErr.invalidParams`
#guard (runLiqMode0 (WitnessAuto.mkChain 1 liqMode1Accts) 0).1 == PErr.invalidParams

-- 4. Unsigned Mode-1 takeover rejected with `Err.missingRequiredSignature`
#guard (runLiqMode1 (WitnessAuto.mkChain 1 liqMode1Accts) []).1 == Err.missingRequiredSignature

-- 5. Mode-1 takeover succeeds with positive SPL fee (`50_000`), victim flat, taker credited, buffer untouched
#guard
  let (rc, c') := runLiqMode1 (WitnessAuto.mkChain 1 liqMode1Accts) [abiLiqOwnerKey]
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiWPflKey,
        c'.accts abiLiqPflKey, c'.accts abiVaultKey, c'.accts abiWDestKey with
  | some d, some m, some p, some lp, some v, some lt =>
    rc == 0 &&
    (Dex.readBytes d.data).vaultBalance == 950_000 &&
    (Dex.readBytes d.data).totalCapital == 750_000 &&
    (Dex.readBytes d.data).totalBuffer == 200_000 &&
    (Market.readBytes m.data).buffer == 200_000 &&
    (Market.readBytes m.data).cumBadDebtPaid == 0 &&
    (Market.readBytes m.data).status == STATUS_ACTIVE &&
    (Percolator.Core.Impl.legAt p.data 0).active == 0 &&
    (Percolator.Core.Impl.legAt lp.data 0).rawBasis == 1_000_000 &&
    v.splAmount == 950_000 &&
    lt.splAmount == 50_000
  | _, _, _, _, _, _ => false

-- 6. Mode-0 bankruptcy close succeeds with `fee = 0`, victim flat, OI/rawBasis reduced, vault untouched
#guard
  let (rc, c') := runLiqMode0 (WitnessAuto.mkChain 1 liqMode0Accts) 0
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiWPflKey, c'.accts abiVaultKey with
  | some d, some m, some p, some v =>
    rc == 0 &&
    (Dex.readBytes d.data).vaultBalance == 1_200_000 &&
    (Market.readBytes m.data).rawBasisLong == 1_000_000 &&
    (Market.readBytes m.data).oiLong == 1_000_000 &&
    (Market.readBytes m.data).buffer == 200_000 &&
    (Market.readBytes m.data).cumBadDebtPaid == 800_000 &&
    (Market.readBytes m.data).status == STATUS_ACTIVE &&
    (Market.readBytes m.data).adlLong == ADL_ONE &&
    (Market.readBytes m.data).adlShort == 500_000_000 &&
    (Percolator.Core.Impl.legAt p.data 0).active == 0 &&
    v.splAmount == 1_200_000
  | _, _, _, _ => false

end Percolator.Core.Abi
