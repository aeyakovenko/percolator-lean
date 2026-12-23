import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# Percolator.Oracle.Records

The account of the adapter program's next version, as a record. It is not deployed: today's adapter
account is 312 or 328 bytes (`AdpOff`).

`authority` is the canonical program address of `["orac", this account's key]` under the adapter
program. `InitAdapter` (not written yet) checks it and writes it once, with `pdaBump`. A market is
served by this adapter when its `oracleAuth` equals it.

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
  | fundingBps     : u64    @ 120
  | feedOwner      : pubkey @ 128
  | feedId         : pubkey @ 160
  | quoteFeed      : pubkey @ 192
  | quoteFeedOwner : pubkey @ 224
  | quoteFeedId    : pubkey @ 256
  | ewmaAlphaBps   : u64    @ 288
  | average        : u64    @ 296
  | ewmaMaxDevBps  : u64    @ 304
  | movedAt        : u64    @ 312
  | baseSeen       : u64    @ 320
  | baseLive       : u64    @ 328
  | baseId         : u64    @ 336
  | basePrice      : u64    @ 344
  | baseConf       : u64    @ 352
  | baseTime       : u64    @ 360
  | baseLookedAt   : u64    @ 368
  | quoteSeen      : u64    @ 376
  | quoteLive      : u64    @ 384
  | quoteId        : u64    @ 392
  | quotePrice     : u64    @ 400
  | quoteConf      : u64    @ 408
  | quoteTime      : u64    @ 416
  | quoteLookedAt  : u64    @ 424
  | authority      : pubkey @ 432

example : Adapter.size = 464 := by decide

end Percolator.Oracle.Rec
