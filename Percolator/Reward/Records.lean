import LeanSVM.Verify.TypedRecordForm
import Percolator.Reward.Impl.Layout

/-!
# Percolator.Reward.Records

The records of the Reward program. `reserved` names bytes with no meaning that share a stored word with a narrow field.
-/
set_option autoImplicit false

namespace Percolator.Reward.Rec

open LeanSVM

/-- The config of one reward. -/
svm_struct Reward marker "REWM" error Percolator.PErr.invalidMagic where
  | pdaBump           : u8     @ 4
  | burnMode          : u8     @ 5
  | quoteDecimals     : u8     @ 6
  | targetDecimals    : u8     @ 7
  | percProg          : pubkey @ 8
  | dex               : pubkey @ 40
  | market            : pubkey @ 72
  | quoteMint         : pubkey @ 104
  | quoteVault        : pubkey @ 136
  | targetMint        : pubkey @ 168
  | targetEscrow      : pubkey @ 200
  | targetTokProg     : pubkey @ 232
  | burnSinkTok       : pubkey @ 264
  | activeEpochAcc    : pubkey @ 296
  | epochSlots        : u64    @ 328
  | minBatch          : u64    @ 336
  | rate              : u64    @ 344
  | activeEpochId     : u64    @ 352
  | activeQuote       : u64    @ 360
  | rollover          : u64    @ 368
  | pendingClaims     : u64    @ 376
  | totalQuoteSpent   : u64    @ 384
  | totalTargetBurned : u64    @ 392
  | marketId          : u64    @ 400

/-- One auction epoch. -/
svm_struct Epoch marker "EPCH" error Percolator.PErr.invalidMagic where
  | settled      : u8     @ 4
  | reserved     : u8     @ 5
  | reserved2    : u16    @ 6
  | cfg          : pubkey @ 8
  | epochId      : u64    @ 40
  | pot          : u64    @ 48
  | virtBids     : u64    @ 56
  | totalBids    : u64    @ 64
  | quotePaid    : u64    @ 72
  | startSlot    : u64    @ 80
  | endSlot      : u64    @ 88
  | claimedQuote : u64    @ 96
  | claimedBids  : u64    @ 104

/-- The receipt of one bidder's bids in one epoch. Bytes 4..8 are free: they have no meaning, nobody reads them. -/
svm_struct Bid marker "BIDR" error Percolator.PErr.invalidMagic where
  | cfg      : pubkey @ 8
  | epochAcc : pubkey @ 40
  | bidder   : pubkey @ 72
  | epochId  : u64    @ 104
  | amount   : u64    @ 112

example : Reward.marker = Percolator.RewardModule.MAGIC_REWARD := rfl
example : Epoch.marker = Percolator.RewardModule.MAGIC_EPOCH := rfl
example : Bid.marker = Percolator.RewardModule.MAGIC_BID := rfl

end Percolator.Reward.Rec
