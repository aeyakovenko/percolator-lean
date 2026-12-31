import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# Percolator.Oracle.Records

The account of an adapter, as a record of 464 bytes, which Init writes whole.

The adapter's oracle authority is the canonical program address of `["orac", this account's key]` under the adapter
program. Init checks it and writes its bump, `pdaBump`. A market is served by this adapter when its `oracleAuth` equals
it.

Each side (`base`, and `quote` when the flags say so) holds the newest publication seen, the last
usable one and the slot of the last look; see `Percolator.Oracle.Side`.
-/
set_option autoImplicit false

namespace Percolator.Oracle.Rec

open LeanSVM

svm_struct Adapter marker "OADP" error Percolator.PErr.invalidMagic where
  | pdaBump        : u8     @ 4
  | feedType       : u8     @ 5
  | quoteFeedType  : u8     @ 6
  | flags          : u8     @ 7
  | percProg       : pubkey @ 8
  | market         : pubkey @ 40
  | feedAccount    : pubkey @ 72
  | maxFeedAge     : u64    @ 104
  | maxConfBps     : u64    @ 112
  | feedOwner      : pubkey @ 120
  | feedId         : pubkey @ 152
  | quoteFeed      : pubkey @ 184
  | quoteFeedOwner : pubkey @ 216
  | quoteFeedId    : pubkey @ 248
  | ewmaAlphaBps   : u64    @ 280
  | average        : u64    @ 288
  | ewmaMaxDevBps  : u64    @ 296
  | movedAt        : u64    @ 304
  | baseSeen       : u64    @ 312
  | baseLive       : u64    @ 320
  | baseId         : u64    @ 328
  | basePrice      : u64    @ 336
  | baseConf       : u64    @ 344
  | baseTime       : u64    @ 352
  | baseLookedAt   : u64    @ 360
  | quoteSeen      : u64    @ 368
  | quoteLive      : u64    @ 376
  | quoteId        : u64    @ 384
  | quotePrice     : u64    @ 392
  | quoteConf      : u64    @ 400
  | quoteTime      : u64    @ 408
  | quoteLookedAt  : u64    @ 416
  | dex              : pubkey @ 424
  | marketId         : u64    @ 456

example : Adapter.size = 464 := by decide

end Percolator.Oracle.Rec

namespace Percolator.EwmaOracle.Rec

open LeanSVM

/-! The account of an EWMA oracle: one market and its live feed. `pdaBump` is the canonical bump of
`["ewma", this account's key]`, the market's oracle authority. `lastLiveSlot`, `lastLivePrice` and
`driftRemainder` change; the rest
is chosen at Init. -/
svm_struct Oracle marker "EWAO" error Percolator.PErr.invalidMagic where
  | pdaBump          : u8     @ 4
  | feedKind         : u8     @ 5
  | ahBandBps        : u16    @ 6
  | percProg         : pubkey @ 8
  | market           : pubkey @ 40
  | liveFeed         : pubkey @ 72
  | liveFeedOwner    : pubkey @ 104
  | liveFeedId       : pubkey @ 136
  | maxFeedAge       : u64    @ 168
  | maxConfBps       : u64    @ 176
  | markHorizonSlots : u64    @ 184
  | maxDriftSlots    : u64    @ 192
  | lastLiveSlot     : u64    @ 200
  | driftRemainder   : u64    @ 208
  | lastLivePrice    : u64    @ 216
  | dex              : pubkey @ 224
  | marketId         : u64    @ 256

example : Oracle.size = 264 := by decide

end Percolator.EwmaOracle.Rec
