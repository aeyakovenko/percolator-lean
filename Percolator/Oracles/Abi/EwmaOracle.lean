import Percolator.Oracles.Audit.EwmaOracle

/-!
# Percolator.Oracles.Abi.EwmaOracle

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL
compiled `Percolator.EwmaOracle.entrypoint` (and `serializeTx` / `commitTx`):
- Op 1 (`handleCrank`): live custom feed -> `0`, settling step toward `settledPrice`
  latching `STATE_TERMINATED` -> `0`, `STATE_TERMINATED` -> `EErr.terminated`,
  spoofed market -> `PErr.marketMismatch`.
- Op 2 (`handleTriggerSettle`): terminal post-expiry latch -> `0` + `STATE_SETTLING`,
  `MODE_AFTER_HOURS` -> `EErr.notTerminalMode`, premature slot -> `EErr.notExpired`,
  already settling -> `EErr.alreadySettling`.
- Dispatch surface: unknown op `3` -> `PErr.invalidInstruction`, empty ix -> `Err.invalidInstructionData`.
-/
namespace Percolator.Oracles.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.Decl
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

/-! ### Canonical Keys & Account Fixtures -/

abbrev ewoPid        : Pubkey := ⟨220, 0, 0, 0⟩
abbrev ewoCfgKey     : Pubkey := ⟨221, 0, 0, 0⟩
abbrev ewoPercKey    : Pubkey := ⟨222, 0, 0, 0⟩
abbrev ewoMktKey     : Pubkey := ⟨223, 0, 0, 0⟩
abbrev ewoLiveKey    : Pubkey := ⟨224, 0, 0, 0⟩
abbrev ewoFeedOwn    : Pubkey := ⟨225, 0, 0, 0⟩
abbrev ewoPdaKey     : Pubkey :=
  ⟨11260776701547425702, 5172820775298344148, 6379587075870127688, 10539671763274398584⟩
abbrev ewoPdaBump    : UInt8 := 255
abbrev ewoOtherKey   : Pubkey := ⟨227, 0, 0, 0⟩

/-- Minimal accepting CPI handler for Op 1 `UpdateOracle` ABI guards & NV witnesses. -/
def acceptOracleCpi : VerifyCpiHandler :=
  fun mem _ => (0, mem)

/-- Little-endian `UInt16` to 2 bytes. -/
def u16ToLeBytes (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

/-- Build an initialized 376-byte `EwmaOracleCfg` account (`EwoOff`). -/
def mkInitEwmaAcct (state mode : UInt8) (expirySlot settledPrice : UInt64)
    (maxAge maxConf settleMaxAge settleMaxConf : UInt64 := 100)
    (minSettle maxSettle : UInt64 := 50_000) (ewmaPrice : UInt64 := 100_000) : ChainAcct :=
  let data := patchFieldList EwoOff.size.toNat
    [ (EwoOff.magic.toNat,            u32ToLeBytes MAGIC_EWMA_ORACLE)
    , (EwoOff.state.toNat,            [state])
    , (EwoOff.pdaBump.toNat,          [ewoPdaBump])
    , (EwoOff.feedKind.toNat,         [FEED_CUSTOM])
    , (EwoOff.settleFeedKind.toNat,   [FEED_CUSTOM])
    , (EwoOff.flags.toNat,            [0])
    , (EwoOff.mode.toNat,             [mode])
    , (EwoOff.ahBandBps.toNat,        u16ToLeBytes 500)
    , (EwoOff.percProg.toNat,         pubkeyToBytes ewoPercKey)
    , (EwoOff.market.toNat,           pubkeyToBytes ewoMktKey)
    , (EwoOff.liveFeed.toNat,         pubkeyToBytes ewoLiveKey)
    , (EwoOff.liveFeedOwner.toNat,    pubkeyToBytes ewoFeedOwn)
    , (EwoOff.settleFeed.toNat,       pubkeyToBytes ewoLiveKey)
    , (EwoOff.settleFeedOwner.toNat,  pubkeyToBytes ewoFeedOwn)
    , (EwoOff.maxFeedAge.toNat,       u64ToLeBytes maxAge)
    , (EwoOff.maxConfBps.toNat,       u64ToLeBytes maxConf)
    , (EwoOff.markHorizonSlots.toNat, u64ToLeBytes 100_000)
    , (EwoOff.expirySlot.toNat,       u64ToLeBytes expirySlot)
    , (EwoOff.minSettlePrice.toNat,   u64ToLeBytes minSettle)
    , (EwoOff.maxSettlePrice.toNat,   u64ToLeBytes maxSettle)
    , (EwoOff.settleMaxAge.toNat,     u64ToLeBytes settleMaxAge)
    , (EwoOff.settleMaxConfBps.toNat, u64ToLeBytes settleMaxConf)
    , (EwoOff.ewmaPrice.toNat,        u64ToLeBytes ewmaPrice)
    , (EwoOff.settledPrice.toNat,     u64ToLeBytes settledPrice)
    , (EwoOff.lastCrankSlot.toNat,    u64ToLeBytes 100)
    , (EwoOff.decaySlots.toNat,       u64ToLeBytes 200)
    , (EwoOff.lastLivePrice.toNat,    u64ToLeBytes ewmaPrice) ]
  ⟨ewoCfgKey, ewoPid, 1, data, false⟩

/-- Canonical `fundingCfg` (`decaySlots = 200`, `maxFundBps = 50`, nonzero). -/
def ewoFundingCfg : UInt64 := ((200 : UInt64) <<< 48) ||| ((50 : UInt64) <<< 32) ||| 1

/-- Build an active Percolator `Market` bound to `ewoPdaKey`. -/
def mkEwoMarketAcct (markPrice lastSlot : UInt64) : ChainAcct :=
  let data := patchFieldList Percolator.Rec.Market.size.toNat
    [ (0,          u32ToLeBytes MAGIC_MARKET)
    , (Percolator.Rec.Market.statusOff.toNat,         [STATUS_ACTIVE])
    , (Percolator.Rec.Market.oracleAuthOff.toNat,     pubkeyToBytes ewoPdaKey)
    , (Percolator.Rec.Market.markPriceOff.toNat,      u64ToLeBytes markPrice)
    , (Percolator.Rec.Market.lastOracleSlotOff.toNat, u64ToLeBytes lastSlot)
    , (Percolator.Rec.Market.tradeFeeBpsOff.toNat,    u64ToLeBytes 50)
    , (Percolator.Rec.Market.maxMoveBpsOff.toNat,     u64ToLeBytes 100)
    , (Percolator.Rec.Market.maxStalenessOff.toNat,   u64ToLeBytes 500)
    , (Percolator.Rec.Market.fundingCfgOff.toNat,     u64ToLeBytes ewoFundingCfg)
    , (Percolator.Rec.Market.imBpsOff.toNat,          u64ToLeBytes 2000)
    , (Percolator.Rec.Market.mmBpsOff.toNat,          u64ToLeBytes 500) ]
  ⟨ewoMktKey, ewoPercKey, 1, data, false⟩

/-- Build a 32-byte `FEED` custom oracle account for `EwmaOracle`. -/
def mkEwoFeedAcct (price conf pubSlot : UInt64) : ChainAcct :=
  let data := patchFieldList FeedOff.size.toNat
    [ (FeedOff.magic.toNat,       u32ToLeBytes MAGIC_FEED)
    , (FeedOff.price.toNat,       u64ToLeBytes price)
    , (FeedOff.conf.toNat,        u64ToLeBytes conf)
    , (FeedOff.publishSlot.toNat, u64ToLeBytes pubSlot) ]
  ⟨ewoLiveKey, ewoFeedOwn, 1, data, false⟩

def ewoCrankIx : ByteArray := ⟨#[1, 0]⟩
def ewoSettleIx : ByteArray := ⟨#[2, 0]⟩

abbrev crankEwmaMetas (cfg mkt liveFeed ewoPda percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, true⟩, ⟨liveFeed, false⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩ ]

abbrev triggerSettleMetas (cfg mkt settleFeed percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, false⟩, ⟨settleFeed, false⟩, ⟨percProg, false⟩ ]

def ewoCrankMetas : List TxAccMeta :=
  crankEwmaMetas ewoCfgKey ewoMktKey ewoLiveKey ewoPdaKey ewoPercKey

def ewoSettleMetas : List TxAccMeta :=
  triggerSettleMetas ewoCfgKey ewoMktKey ewoLiveKey ewoPercKey

def ewoCrankChain (slot state : UInt64) (mode : UInt8) (expiry settledPrice markPrice feedPrice : UInt64) :
    Chain :=
  mkChain
    [ (ewoCfgKey,   mkInitEwmaAcct state.toUInt8 mode expiry settledPrice 100 500 100 500 10_000 500_000 markPrice)
    , (ewoMktKey,   mkEwoMarketAcct markPrice 100)
    , (ewoLiveKey,  mkEwoFeedAcct feedPrice 10 (slot - 10))
    , (ewoPdaKey,   ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩)
    , (ewoPercKey,  ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩)
    , (ewoOtherKey, ⟨ewoOtherKey, Pubkey.zero, 77, ByteArray.empty, false⟩) ]
    slot

def ewoSettleChain (slot state mode : UInt8) (expiry feedPrice pubSlot : UInt64) : Chain :=
  mkChain
    [ (ewoCfgKey,   mkInitEwmaAcct state mode expiry 0 100 500 100 500 10_000 500_000 100_000)
    , (ewoMktKey,   mkEwoMarketAcct 100_000 100)
    , (ewoLiveKey,  mkEwoFeedAcct feedPrice 10 pubSlot)
    , (ewoPercKey,  ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩)
    , (ewoOtherKey, ⟨ewoOtherKey, Pubkey.zero, 55, ByteArray.empty, false⟩) ]
    slot.toUInt64

/-! ### Executable `#guard` ABI Suite on REAL `Percolator.EwmaOracle.entrypoint` -/

-- 5. Op 1 live crank with fresh custom feed -> 0
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  { serializeTx (ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500)
      ewoCrankMetas [] ewoCrankIx ewoPid with cpiHandler := acceptOracleCpi }).1 == 0

-- 6. Op 1 settling crank snaps empty market to `settledPrice` and succeeds -> 0
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  { serializeTx (ewoCrankChain 600 1 MODE_TERMINAL 500 105_000 100_000 100_000)
      ewoCrankMetas [] ⟨#[1, 4]⟩ ewoPid with cpiHandler := acceptOracleCpi }).1 == 0

-- 7. Op 1 in STATE_TERMINATED -> EErr.terminated (pre-CPI)
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  { serializeTx (ewoCrankChain 600 2 MODE_TERMINAL 500 105_000 105_000 105_000)
      ewoCrankMetas [] ewoCrankIx ewoPid with cpiHandler := acceptOracleCpi }).1 == EErr.terminated

-- 8. Op 1 with spoofed market (not owned by the Percolator program) -> Err.illegalOwner
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  { serializeTx (ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500)
      (crankEwmaMetas ewoCfgKey ewoOtherKey ewoLiveKey ewoPdaKey ewoPercKey) [] ewoCrankIx ewoPid
    with cpiHandler := acceptOracleCpi }).1 == Err.illegalOwner

-- 9. Op 2 happy terminal settle -> 0 + STATE_SETTLING + settledPrice = 110_000 + frame
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  (serializeTx (ewoSettleChain 220 STATE_LIVE MODE_TERMINAL 200 110_000 210)
    ewoSettleMetas [] ewoSettleIx ewoPid)).1 == 0
#guard
  let c0 := ewoSettleChain 220 STATE_LIVE MODE_TERMINAL 200 110_000 210
  let post := runEwma c0 ewoPid ewoSettleMetas [] ewoSettleIx
  match post.accts ewoCfgKey with
  | some a =>
    byteArrayRead a.data EwoOff.state.toNat == STATE_SETTLING &&
    byteArrayReadU64 a.data EwoOff.settledPrice.toNat == 110_000 &&
    (post.accts ewoOtherKey).map (·.lamports) == some 55
  | none => false

-- 10. Op 2 in MODE_AFTER_HOURS -> EErr.notTerminalMode
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  (serializeTx (ewoSettleChain 220 STATE_LIVE MODE_AFTER_HOURS 200 110_000 210)
    ewoSettleMetas [] ewoSettleIx ewoPid)).1 == EErr.notTerminalMode

-- 11. Op 2 premature slot (`slot = 190 < expiry = 200`) -> EErr.notExpired
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  (serializeTx (ewoSettleChain 190 STATE_LIVE MODE_TERMINAL 200 110_000 185)
    ewoSettleMetas [] ewoSettleIx ewoPid)).1 == EErr.notExpired

-- 12. Op 2 already settling -> EErr.alreadySettling
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  (serializeTx (ewoSettleChain 220 STATE_SETTLING MODE_TERMINAL 200 110_000 210)
    ewoSettleMetas [] ewoSettleIx ewoPid)).1 == EErr.alreadySettling

-- 13. Dispatch rejects unknown op 3 and empty ix
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  (serializeTx (ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500) ewoCrankMetas [] ⟨#[3]⟩ ewoPid)).1 == PErr.invalidInstruction
#guard (Percolator.EwmaOracle.entrypoint ACC_MEM_LO
  (serializeTx (ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500) ewoCrankMetas [] ByteArray.empty ewoPid)).1 == Err.invalidInstructionData

end Percolator.Oracles.Abi
