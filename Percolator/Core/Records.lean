import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# Percolator.Core.Records

The DEX here is the new one of #386: it no longer records the money in its vault, nor the five sums over markets and
portfolios. Those are the last 48 bytes of `Layout`'s DEX, which the handlers still use until all of them have changed.

Core's market, portfolio header and position as records (`lean-svm#213`): the fields of the `Layout` structs, at the
same bytes (proved in `Percolator.Core.Proofs.Records`). `reserved` names bytes with no meaning that share a stored
word with a narrow field, so a store of that word has to say what they become.
-/
set_option autoImplicit false

namespace Percolator.Core.Rec

open LeanSVM

/-- One DEX. No trade and no refresh changes it, so markets can run in parallel (#386). -/
svm_struct Dex marker "PDEX" error Percolator.PErr.invalidMagic where
  | version         : u8     @ 4
  | vaultBump       : u8     @ 5
  | decimals        : u8     @ 6
  | allowFreeze     : u8     @ 7
  | quoteMint       : pubkey @ 8
  | vaultPda        : pubkey @ 40
  | nextMarketId    : u64    @ 72
  | nextPortfolioId : u64    @ 80

/-- One market. `unused` has no meaning and `Percolator.Market` has no field there; it is named so that a new
market has every byte written by name. -/
svm_struct Market marker "MKTP" error Percolator.PErr.invalidMagic where
  | status          : u8     @ 4
  | reserved        : u8     @ 5
  | maxFrontBps     : u16    @ 6
  | marketId        : u64    @ 8
  | dex             : pubkey @ 16
  | oracleAuth      : pubkey @ 48
  | markPrice       : u64    @ 80
  | lastOracleSlot  : u64    @ 88
  | windDownSlot    : u64    @ 96
  | exitWindow      : u64    @ 104
  | maxStaleness    : u64    @ 112
  | unused          : u64    @ 120
  | imBps           : u64    @ 128
  | mmBps           : u64    @ 136
  | liqFeeBps       : u64    @ 144
  | tradeFeeBps     : u64    @ 152
  | maxMoveBps      : u64    @ 160
  | maxOi           : u64    @ 168
  | realizedPool    : u64    @ 176
  | insurance       : u64    @ 184
  | totalPosPnl     : u64    @ 192
  | totalInsShares  : u64    @ 200
  | oiLong          : u64    @ 208
  | oiShort         : u64    @ 216
  | rawBasisLong    : u64    @ 224
  | rawBasisShort   : u64    @ 232
  | adlLong         : u64    @ 240
  | adlShort        : u64    @ 248
  | kLong           : u64    @ 256
  | kShort          : u64    @ 264
  | resolvedNum     : u64    @ 272
  | resolvedDen     : u64    @ 280
  | activeLegs      : u64    @ 288
  | minMm           : u64    @ 296
  | rewardAccrued   : u64    @ 304
  | rewardRecipient : pubkey @ 312
  | fundingCfg      : u64    @ 344
  | premiumEwma     : u64    @ 352
  | insFronted      : u64    @ 360
  | insuranceAuth   : pubkey @ 368
  | buffer          : u64    @ 400
  | bufferAuth      : pubkey @ 408
  | cumFronted      : u64    @ 440
  | cumRepaid       : u64    @ 448
  | cumBadDebtPaid  : u64    @ 456

/-- The header of a portfolio. The positions follow it: position `i` starts at byte `size + Leg.size * i`. -/
svm_struct Portfolio marker "PFLO" error Percolator.PErr.invalidMagic where
  | legCount        : u8     @ 4
  | reserved        : u8     @ 5
  | reserved2       : u16    @ 6
  | portfolioId     : u64    @ 8
  | totalLockedMm   : u64    @ 16
  | dex             : pubkey @ 24
  | owner           : pubkey @ 56
  | capital         : u64    @ 88
  | totalMm         : u64    @ 96
  | totalIm         : u64    @ 104
  | matcherCtx      : pubkey @ 112

/-- One position. -/
svm_struct Leg unmarked where
  | active          : u8     @ 0
  | side            : u8     @ 1
  | bankruptMark    : u8     @ 2
  | postOracle      : u8     @ 3
  | reserved        : u32    @ 4
  | marketId        : u64    @ 8
  | market          : pubkey @ 16
  | rawBasis        : u64    @ 48
  | entryK          : u64    @ 56
  | posPnl          : u64    @ 64
  | cachedMm        : u64    @ 72
  | cachedIm        : u64    @ 80
  | lastRefreshSlot : u64    @ 88
  | lockedMm        : u64    @ 96

end Percolator.Core.Rec
