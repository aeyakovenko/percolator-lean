# Reads of Core records outside Core (keeper: w185; core-landing 06bff382)

'Every hit' below is that snapshot: main has since changed (LimitBook).

A program that reads the OLD offsets (Layout MktOff/DexOff/PflOff/LegOff, or the Layout structs Market/Dex/
PortfolioHeader/Leg) compiles and certifies and is wrong. Condition of the switch (wfull): every row done, and
the old Core record declarations deleted from Percolator/Layout.lean so that a leftover name does not compile.
Literal numeric offsets are NOT caught by that or by this list: each owner checks their own.

| file (Percolator/) | in program | owner | state |
|---|---|---|---|
| Oracle/Impl/AdapterInitDsl | next adapter | w185 | done, w185-five-records |
| Reward/Impl/StartEpochDsl | next reward | w185 | done, w185-five-records |
| Oracle/Impl/{AdapterCrankDsl}, EwmaDsl crank+settle, EwmaInitDsl | next adapter, EwmaOracle | wrepro (on top of w185-five-records) | open |
| OracleAdapter (root), Oracle/Impl/AdapterDsl, Oracles/Abi/OracleAdapter, old proofs | old adapter | - | not ported: removed by the adapter swap, which waits for the user |
| Oracles/Abi/EwmaOracle (statements) | - | wrepro | open |
| Insurance/Impl/{Deposit,Forfeit,Request}Dsl, Helpers, InsuranceDsl | InsuranceModule | w272 | open (w272-wire) |
| Insurance/Abi/{Insurance,InsuranceCpi} (statements) | - | w272 | open |
| Reward/Impl/InitRewardDsl | next reward (Reward/Impl/Module) | w185 | done, w185-five-records 323ccfd2 |
| Reward/Impl/RewardDsl, RewardModule, Reward/CrossAudit | old RewardModule | - | replaced by Reward/Impl/Module: not ported, delete at the switch; scripts/build-and-test.sh still builds RewardModule |
| PercolatorVault, Vault/** | PercolatorVault | - | do not port: user has not said whether the Vault leaves main for now |
| Matchers/**/OracleAmm* | OracleAmmMatcher, Vault | - | do not port: user has not said whether OracleAmm goes |
| Matchers/Impl/Common | OracleAmm matchers | - | with OracleAmm (check what else imports it) |
| LimitBook.lean, Matchers/Audit/LimitBook (old LimitMatcher files deleted by 48694c17) | LimitBook | wrecord | done, propamm d3ca447e |
| TypedAccounts | not in a program | wrip (with the 303 users) | goes with the old Core: only SimpleOps and TradeAndLiqOps import it; nothing to port |

Also: svm-runner/src/core_tests.rs names Percolator/Core/Records.lean; offsets in svm-runner tests and scripts
are not listed here.

## Every hit
```
Percolator/LimitMatcher.lean
    DexOff.size 271; MAGIC_MARKET 315
Percolator/OracleAdapter.lean
    MktOff.size 645,768; MktOff.maxStaleness 646; MktOff.magic 770; MAGIC_MARKET 770; MktOff.markPrice 771; MktOff.lastOracleSlot 772; MktOff.oiLong 773; MktOff.oiShort 774; MktOff.rawBasisLong 775; MktOff.rawBasisShort 776; MktOff.maxMoveBps 781; MktOff.fundingCfg 782
Percolator/PercolatorVault.lean
    PflOff.headerSize 434,636; PflOff.legStride 434,636; LegOff.active 435,637; LegOff.marketId 435; LegOff.rawBasis 436,600; MktOff.lastOracleSlot 453,587,727; MktOff.markPrice 471,603,746; MktOff.liqFeeBps 472; LegOff.market 579; MktOff.size 581,717; MktOff.magic 583,719; MAGIC_MARKET 583,719; LegOff.side 584,639; MktOff.kLong 585; MktOff.kShort 585; LegOff.entryK 586; MktOff.status 588,722; LegOff.postOracle 594,598; MktOff.oiLong 601; MktOff.oiShort 601; MktOff.rawBasisLong 602; MktOff.rawBasisShort 602; MktOff.mmBps 604; MktOff.minMm 605; LegOff.cachedMm 612; LegOff.lastRefreshSlot 641; LegOff.bankruptMark 642; LegOff.posPnl 647; PflOff.size 673,702,1417,1640; PflOff.magic 675; MAGIC_PORTFOLIO 675; PflOff.capital 677,1229,1456; PflOff.totalLockedMm 678,1229,1457; PflOff.totalIm 703,772,1228,1295,1458,1641; MktOff.dex 720; MktOff.marketId 728,1405; PflOff.matcherCtx 778,1094
Percolator/RewardModule.lean
    DexOff.allowFreeze 619; MktOff.rewardRecipient 622,780; MktOff.marketId 623,778; MktOff.size 775; MktOff.magic 776; MktOff.dex 777; MAGIC_MARKET 781; MktOff.rewardAccrued 784; MktOff.status 787
Percolator/TypedAccounts.lean
    MktOff.size 38; MAGIC_MARKET 39
Percolator/Insurance/Abi/Insurance.lean
    DexOff.size 57; DexOff.magic 58; MAGIC_DEX 58; DexOff.quoteMint 59; MktOff.size 63; MktOff.magic 64; MAGIC_MARKET 64; MktOff.dex 65; MktOff.marketId 66; MktOff.insurance 67; MktOff.insFronted 68; MktOff.insuranceAuth 69
Percolator/Insurance/Abi/InsuranceCpi.lean
    DexOff.size 46; DexOff.magic 47; MAGIC_DEX 47; DexOff.quoteMint 48; DexOff.vaultPda 49; DexOff.vaultBump 50; DexOff.decimals 51; DexOff.totalInsurance 52; DexOff.vaultBalance 53; MktOff.size 65,182; MktOff.magic 66,183; MAGIC_MARKET 66,183; MktOff.dex 67,185; MktOff.marketId 68,186; MktOff.insurance 69,187; MktOff.insFronted 70,188; MktOff.insuranceAuth 71,189; MktOff.maxFrontBps 184
Percolator/Insurance/Impl/DepositDsl.lean
    Core.Rec 21; Market.size 124
Percolator/Insurance/Impl/ForfeitDsl.lean
    Core.Rec 21; Market.size 41
Percolator/Insurance/Impl/Helpers.lean
    MktOff.insurance 42; MktOff.buffer 42; MktOff.insuranceAuth 44; MktOff.bufferAuth 44
Percolator/Insurance/Impl/InsuranceDsl.lean
    MktOff.size 161,280; MktOff.magic 163,281; MAGIC_MARKET 163,281; MktOff.marketId 164,283; MktOff.dex 284; DexOff.size 287; DexOff.magic 288; MAGIC_DEX 288; DexOff.quoteMint 289
Percolator/Insurance/Impl/RequestDsl.lean
    Core.Rec 21; Market.size 78
Percolator/Matchers/Abi/LimitMatcher.lean
    DexOff.size 54; DexOff.magic 55; MAGIC_DEX 55; PflOff.size 59; PflOff.magic 60; MAGIC_PORTFOLIO 60; PflOff.dex 61; PflOff.owner 62; PflOff.matcherCtx 63; MktOff.size 68; MktOff.magic 69; MAGIC_MARKET 69; MktOff.status 70; MktOff.dex 71; MktOff.marketId 72; MktOff.lastOracleSlot 73; MktOff.markPrice 74; MktOff.maxStaleness 75
Percolator/Matchers/Abi/OracleAmmMatcher.lean
    PflOff.size 79; PflOff.magic 80; MAGIC_PORTFOLIO 80; PflOff.dex 81; PflOff.owner 82; PflOff.capital 83; PflOff.matcherCtx 84; PflOff.headerSize 90; LegOff.active 91; LegOff.side 92; LegOff.bankruptMark 93; LegOff.postOracle 94; LegOff.marketId 95; LegOff.rawBasis 96; LegOff.lastRefreshSlot 97; MktOff.size 112; MktOff.magic 113; MAGIC_MARKET 113; MktOff.status 114; MktOff.dex 115; MktOff.oracleAuth 116; MktOff.marketId 117; MktOff.markPrice 118; MktOff.imBps 119; MktOff.minMm 120; MktOff.tradeFeeBps 121
Percolator/Matchers/Impl/Common.lean
    PflOff.headerSize 242; PflOff.legStride 242; LegOff.active 243; LegOff.side 244; LegOff.bankruptMark 245; LegOff.postOracle 246; LegOff.marketId 247; LegOff.rawBasis 248; LegOff.lastRefreshSlot 249
Percolator/Matchers/Impl/LimitMatcherDsl.lean
    DexOff.size 134; DexOff.magic 135; MAGIC_DEX 135; MktOff.size 291; MktOff.magic 293; MAGIC_MARKET 293; MktOff.dex 294; MktOff.status 295; MktOff.lastOracleSlot 296; MktOff.maxStaleness 297; MktOff.marketId 313; MktOff.markPrice 317; PflOff.size 341; PflOff.magic 343; MAGIC_PORTFOLIO 343; PflOff.dex 344; PflOff.owner 345; PflOff.matcherCtx 346
Percolator/Matchers/Impl/OracleAmmBase.lean
    MktOff.oracleAuth 150; PflOff.headerSize 155,199; PflOff.legStride 155,199; LegOff.active 156; LegOff.marketId 156; LegOff.lockedMm 188,201; LegOff.side 200; MktOff.size 283; MktOff.magic 285; MAGIC_MARKET 285; MktOff.marketId 286; MktOff.dex 288,290; MktOff.tradeFeeBps 291; MktOff.imBps 294; MktOff.minMm 295; MktOff.markPrice 332; PflOff.size 358; PflOff.magic 360; MAGIC_PORTFOLIO 360; PflOff.capital 361; PflOff.totalLockedMm 361
Percolator/Matchers/Impl/OracleAmmCreate.lean
    PflOff.dex 87; PflOff.capital 88; PflOff.totalLockedMm 89; PflOff.size 128,128; PflOff.magic 129; MAGIC_PORTFOLIO 129
Percolator/Matchers/Impl/OracleAmmDsl.lean
    PflOff.size 42,443; PflOff.magic 43,445; MAGIC_PORTFOLIO 43,445; PflOff.owner 45; PflOff.headerSize 105,109,154; PflOff.legStride 105,109,154; LegOff.side 105; LegOff.rawBasis 109; PflOff.totalIm 112; PflOff.capital 115; PflOff.totalLockedMm 115; LegOff.lastRefreshSlot 155; LegOff.bankruptMark 156; LegOff.postOracle 158; PflOff.dex 446; PflOff.matcherCtx 447
Percolator/Oracle/Impl/AdapterCrankDsl.lean
    MktOff.maxStaleness 88; MktOff.markPrice 89; MktOff.lastOracleSlot 90; MktOff.maxMoveBps 91; MktOff.fundingCfg 92; MktOff.oiLong 93; MktOff.oiShort 94; MktOff.rawBasisLong 95; MktOff.rawBasisShort 96; MktOff.size 136,137; MktOff.magic 137; MAGIC_MARKET 137
Percolator/Oracle/Impl/AdapterDsl.lean
    MktOff.size 139; MktOff.magic 140; MAGIC_MARKET 140; MktOff.status 141; MktOff.oracleAuth 142,143,144,145
Percolator/Oracle/Impl/AdapterInitDsl.lean
    MktOff.oracleAuth 73; MktOff.size 128,128; MktOff.magic 129; MAGIC_MARKET 129
Percolator/Oracle/Impl/EwmaDsl.lean
    MktOff.size 194,592,592,736,736; MktOff.magic 195,593,737; MAGIC_MARKET 195,593,737; MktOff.status 196,656; MktOff.oracleAuth 197; MktOff.imBps 261; MktOff.mmBps 262; MktOff.markPrice 279,508,681; MktOff.maxMoveBps 280,510; MktOff.tradeFeeBps 281; MktOff.fundingCfg 282; MktOff.lastOracleSlot 509; MktOff.oiLong 511; MktOff.oiShort 512; MktOff.rawBasisLong 513; MktOff.rawBasisShort 514; MktOff.premiumEwma 515
Percolator/Oracles/Abi/EwmaOracle.lean
    MktOff.size 85; MktOff.magic 86; MAGIC_MARKET 86; MktOff.status 87; MktOff.oracleAuth 88; MktOff.markPrice 89; MktOff.lastOracleSlot 90; MktOff.tradeFeeBps 91; MktOff.maxMoveBps 92; MktOff.maxStaleness 93; MktOff.fundingCfg 94; MktOff.imBps 95; MktOff.mmBps 96
Percolator/Oracles/Abi/OracleAdapter.lean
    MktOff.size 76; MktOff.magic 77; MAGIC_MARKET 77; MktOff.status 78; MktOff.oracleAuth 79; MktOff.markPrice 80; MktOff.lastOracleSlot 81; MktOff.tradeFeeBps 82; MktOff.maxMoveBps 83; MktOff.maxStaleness 84; MktOff.fundingCfg 85
Percolator/Reward/CrossAudit.lean
    DexOff.size 121,123,140,145,195; MktOff.size 121,125,141,153,196; DexOff.vaultBalance 146,149,150; DexOff.totalRewards 147,151,152; MktOff.rewardAccrued 154,156,157; MAGIC_MARKET 197
Percolator/Reward/Impl/InitRewardDsl.lean
    MktOff.dex 58; DexOff.quoteMint 59; MktOff.rewardRecipient 60; DexOff.allowFreeze 70; MktOff.marketId 71; DexOff.size 131,131; DexOff.magic 132; MAGIC_DEX 132; MktOff.size 133,133; MktOff.magic 134; MAGIC_MARKET 134
Percolator/Reward/Impl/RewardDsl.lean
    DexOff.size 71; DexOff.magic 72; MAGIC_DEX 72; MktOff.size 74; MktOff.magic 75; MAGIC_MARKET 75; MktOff.dex 76; DexOff.quoteMint 77
Percolator/Reward/Impl/StartEpochDsl.lean
    MktOff.size 55; MktOff.magic 58; MktOff.dex 59; MktOff.marketId 60; MktOff.rewardRecipient 62; MAGIC_MARKET 63; MktOff.rewardAccrued 65; MktOff.status 66
Percolator/Vault/CrossAudit.lean
    Market.size 163; MAGIC_MARKET 164,180; MktOff.size 179; Dex.size 269; MAGIC_DEX 270; PflOff.size 313; MAGIC_PORTFOLIO 314; DexOff.size 410
Percolator/Vault/Abi/Vault.lean
    Dex.size 385; Dex.magicOff 386; MAGIC_DEX 386; Dex.vaultBumpOff 387; Dex.decimalsOff 388; Dex.quoteMintOff 389; Dex.vaultPdaOff 390; Dex.vaultBalanceOff 391; Dex.totalCapitalOff 392; PflOff.size 412,422; PortfolioHeader.magicOff 413,423; MAGIC_PORTFOLIO 413,423; PortfolioHeader.dexOff 414,425; PortfolioHeader.ownerOff 415,426; PortfolioHeader.capitalOff 416,427; PflOff.headerSize 420,588; PortfolioHeader.totalLockedMmOff 424; PortfolioHeader.totalImOff 428; PortfolioHeader.matcherCtxOff 429; Leg.activeOff 430; Leg.sideOff 431; Leg.postOracleOff 432; Leg.marketIdOff 433; Leg.marketOff 434; Leg.rawBasisOff 435; Leg.entryKOff 436; Leg.lastRefreshSlotOff 437,588; Leg.cachedMmOff 438; Leg.cachedImOff 439; Leg.lockedMmOff 440; Market.size 445; Market.magicOff 446; MAGIC_MARKET 446; Market.statusOff 447; Market.dexOff 448; Market.marketIdOff 449; Market.lastOracleSlotOff 450; Market.markPriceOff 451; Market.kLongOff 452; Market.oiLongOff 453; Market.rawBasisLongOff 454; Market.mmBpsOff 455; Market.imBpsOff 456; Market.minMmOff 457
Percolator/Vault/Impl/VaultDsl.lean
    PflOff.size 187,319,442; PflOff.magic 188,320,443; MAGIC_PORTFOLIO 188,320,443; PflOff.totalIm 204,460; PflOff.capital 205,325,458; PflOff.totalLockedMm 206,326,459; PflOff.owner 444; PflOff.matcherCtx 445
Percolator/Vault/Impl/VaultGuardsDsl.lean
    DexOff.size 67,190; DexOff.magic 68; MAGIC_DEX 68; DexOff.quoteMint 74,191; DexOff.vaultPda 79; PflOff.size 96,149; PflOff.magic 97,150; MAGIC_PORTFOLIO 97,150; PflOff.matcherCtx 151; MktOff.size 161; MktOff.magic 162; MAGIC_MARKET 162; MktOff.dex 163
Percolator/Vault/Impl/VaultPause.lean
    PflOff.size 36,46; PflOff.magic 36; MAGIC_PORTFOLIO 36; PflOff.owner 47; PflOff.matcherCtx 49; Market.size 54,70; MktOff.magic 54; MAGIC_MARKET 54; LegOff.active 63; LegOff.side 64; LegOff.market 66; MktOff.kLong 71; MktOff.kShort 71; LegOff.entryK 72; MktOff.status 73; PflOff.capital 85,160; PflOff.totalLockedMm 86,161; PflOff.totalIm 87,162
Percolator/Vault/Impl/VaultQueue.lean
    Market.size 35,55; MktOff.magic 35; MAGIC_MARKET 35; PflOff.headerSize 40; PflOff.legStride 40; LegOff.active 47; LegOff.side 48; LegOff.lastRefreshSlot 50; LegOff.bankruptMark 51; LegOff.market 52; MktOff.kLong 57; MktOff.kShort 57; LegOff.entryK 58; MktOff.lastOracleSlot 59; MktOff.status 60; LegOff.postOracle 61; PflOff.size 88,96; PflOff.magic 88; MAGIC_PORTFOLIO 88; PflOff.capital 110; PflOff.totalLockedMm 111
Percolator/Vault/Impl/VaultSetMatcher.lean
    PflOff.size 90,114; PflOff.matcherCtx 91,92,93,94; PflOff.magic 115; MAGIC_PORTFOLIO 115
```
