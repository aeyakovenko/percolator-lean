import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.DslArithU128
import Percolator.Layout
import Percolator.OracleAdapter

/-!
# Percolator.Oracle.Impl.Feed

The four oracle account formats as `Query` programs. Each one refuses a malformed account and
otherwise says whether the quote is fresh and, if so, what price and confidence it carries in E6.
The caller checks the account's key and owner.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.OracleAdapter

/-- A feed reading. `price` and `conf` mean something only when `fresh`. -/
structure Quote where
  fresh : Bool
  price : UInt64
  conf  : UInt64

variable {ι : Type} {l : Nat}

/-- Fresh by slot: published no later than now and at most `maxAge` slots ago. -/
@[inline] def freshBySlot (now pub maxAge : UInt64) : Bool := now >= pub && now - pub <= maxAge

/-- A fresh scaled price must be positive and at most `MAX_PRICE`. No format branches: a stale
quote is carried through with `fresh = false`, and its price is never used. -/
@[inline] def priced (fresh : Bool) (price conf : UInt64) : Query ι l Quote := do
  Query.check (!fresh || (price > 0 && price <= MAX_PRICE)) PErr.invalidParams
  return ⟨fresh, price, conf⟩

@[inline] def customQuote (i : ι) (slot maxAge : UInt64) : Query ι l Quote := do
  Query.check ((← Query.size i) >= FeedOff.size) Err.accountDataTooSmall
  Query.check ((← Query.tag i FeedOff.magic) == MAGIC_FEED) PErr.invalidMagic
  let price ← Query.word i FeedOff.price
  let conf ← Query.word i FeedOff.conf
  let pub ← Query.word i FeedOff.publishSlot
  priced (freshBySlot slot pub maxAge) price conf

/-- Pyth freshness: publish time at most `maxAge` seconds old (or at most 30 s ahead) and posted
no later than now. -/
@[inline] def pythFresh (slot ts pubTime posted maxAge : UInt64) : Bool :=
  (pubTime >>> 63) == 0 && (ts >>> 63) == 0 &&
  ((ts >= pubTime && ts - pubTime <= maxAge) || (pubTime > ts && pubTime - ts <= 30)) &&
  posted <= slot

/-- `pin` requires the account's feed id to equal the 32 bytes at `fid`. -/
@[inline] def pythQuote (i : ι) (pin : Bool) (fid : Query.Key ι) (slot ts maxAge : UInt64) :
    Query ι l Quote := do
  Query.check ((← Query.size i) >= PythOff.minSize) Err.accountDataTooSmall
  Query.check ((← Query.word i 0) == DISC_PYTH_V2) OErr.badFeedFormat
  Query.check ((← Query.byte i PythOff.verLevel) == 1) OErr.badFeedFormat
  let sameId ← Query.same (.field i PythOff.feedId) fid
  Query.check (sameId || !pin) OErr.badFeedId
  let price ← Query.word i PythOff.price
  let conf ← Query.word i PythOff.conf
  let expo ← Query.tag i PythOff.expo
  let pubTime ← Query.word i PythOff.publishTime
  let posted ← Query.word i PythOff.postedSlot
  Query.check (price > 0 && (price >>> 63) == 0) OErr.badFeedFormat
  let fresh := pythFresh slot ts pubTime posted maxAge
  Query.check (!fresh || (if (expo &&& 0x80000000) != 0 then 0 - expo <= 18 else expo <= 6))
    OErr.badFeedFormat
  -- A stale quote is scaled as zero, so that it cannot overflow.
  let p ← (DslArithU128.scaleE6 (if fresh then price else 0) expo false).query
  let c ← (DslArithU128.scaleE6 (if fresh then conf else 0) expo true).query
  priced fresh p c

/-- The latest transmission of the Chainlink ring buffer. -/
@[inline] def chainlinkQuote (i : ι) (slot maxAge : UInt64) : Query ι l Quote := do
  let size ← Query.size i
  Query.check (size >= ChainlinkOff.headerTotal + ChainlinkOff.entrySize) Err.accountDataTooSmall
  Query.check ((← Query.word i 0) == DISC_CHAINLINK) OErr.badFeedFormat
  Query.check ((← Query.byte i ChainlinkOff.version) == 2) OErr.badFeedFormat
  let dec ← Query.byte i ChainlinkOff.decimals
  let round ← Query.tag i ChainlinkOff.latestRoundId
  let len ← Query.tag i ChainlinkOff.liveLength
  let cur ← Query.tag i ChainlinkOff.liveCursor
  Query.check (round != 0 && len != 0) OErr.badFeedFormat
  let entry := ChainlinkOff.headerTotal +
    (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64 * ChainlinkOff.entrySize
  Query.check (size >= entry + ChainlinkOff.entrySize) Err.accountDataTooSmall
  let pub ← Query.word i (entry + ChainlinkOff.entrySlot)
  let lo ← Query.word i (entry + ChainlinkOff.entryAnswerLo)
  let hi ← Query.word i (entry + ChainlinkOff.entryAnswerHi)
  Query.check ((hi >>> 63) == 0 && (hi != 0 || lo != 0)) OErr.badFeedFormat
  let fresh := freshBySlot slot pub maxAge
  Query.check (!fresh || dec <= 18) OErr.badFeedFormat
  let p ← (DslArithU128.scaleU128ToE6 (if fresh then hi else 0) (if fresh then lo else 0)
    (0 - dec.toUInt32) false).query
  priced fresh p 0

@[inline] def switchboardQuote (i : ι) (slot maxAge : UInt64) : Query ι l Quote := do
  Query.check ((← Query.size i) >= SwitchboardOff.minSize) Err.accountDataTooSmall
  Query.check ((← Query.word i 0) == DISC_SWITCHBOARD) OErr.badFeedFormat
  let valLo ← Query.word i SwitchboardOff.resValLo
  let valHi ← Query.word i SwitchboardOff.resValHi
  let stdLo ← Query.word i SwitchboardOff.resStdLo
  let stdHi ← Query.word i SwitchboardOff.resStdHi
  let samples ← Query.byte i SwitchboardOff.numSamples
  let pub ← Query.word i SwitchboardOff.resSlot
  Query.check (samples != 0 && pub != 0) OErr.badFeedFormat
  Query.check ((valHi >>> 63) == 0 && (valHi != 0 || valLo != 0)) OErr.badFeedFormat
  Query.check ((stdHi >>> 63) == 0) OErr.badFeedFormat
  let fresh := freshBySlot slot pub maxAge
  let p ← (DslArithU128.scaleU128ToE6 (if fresh then valHi else 0) (if fresh then valLo else 0)
    (0 - 18) false).query
  let c ← (DslArithU128.scaleU128ToE6 (if fresh then stdHi else 0) (if fresh then stdLo else 0)
    (0 - 18) true).query
  priced fresh p c

end Percolator.Oracle
