import Percolator.Oracle.Records
import Percolator.Oracle.Impl.Scale
import LeanSVM.Verify.DslArithU128
import Percolator.Layout
import Percolator.Oracle.Impl.Formats
import Percolator.Oracle.Impl.AdapterCrankPlan

/-!
# Percolator.Oracle.Impl.AdapterRead

What a pinned feed account holds now, as a `Reading`, for recording. Content never refuses: a feed
that is malformed, has the wrong feed id or is dated in the future reads as not `ok`, and one that
is old, too wide, zero or above `MAX_PRICE` as not `usable`. Only an account too small for its
format is refused. The feed is account 1, the adapter account 0.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.OracleAdapter

variable {l : Nat}

/-- The adapter's limits and the time of the look. -/
structure Limits where
  now     : Now
  maxAge  : UInt64
  maxConf : UInt64

@[inline] def broken : Reading := ⟨false, 0, 0, 0, 0, false⟩

/-- Well formed: price and confidence are already in E6, `time` is the feed's own. `fits` says the
price could be scaled. -/
@[inline] def reading (pyth : Bool) (lim : Limits) (id time price conf : UInt64) (fits : Bool) :
    Reading :=
  ⟨true, id, price, conf, time,
    fits && freshAt pyth lim.now time lim.maxAge && price != 0 && price <= MAX_PRICE &&
      lim.maxConf <= BPS_DEN && conf <= price * lim.maxConf / BPS_DEN⟩

@[inline] def customReading (lim : Limits) : Query (Fin 2) l Reading := do
  Query.check ((← Query.size 1) >= FeedOff.size) Err.accountDataTooSmall
  let magic ← Query.tag 1 FeedOff.magic
  let price ← Query.word 1 FeedOff.price
  let conf ← Query.word 1 FeedOff.conf
  let pub ← Query.word 1 FeedOff.publishSlot
  return if magic == MAGIC_FEED && pub <= lim.now.slot then
    reading false lim pub pub price conf true else broken

/-- `10^n` for `n <= 12`. -/
@[inline] def pow10 (n : UInt64) : UInt64 := DslArithU128.pow10U64 n

@[inline] def pythReading (lim : Limits) (quote : Bool) : Query (Fin 2) l Reading := do
  Query.check ((← Query.size 1) >= PythOff.minSize) Err.accountDataTooSmall
  let disc ← Query.word 1 0
  let level ← Query.byte 1 PythOff.verLevel
  let flags ← Query.byte 0 Rec.Adapter.flagsOff
  let sameBase ← Query.same (.field 1 PythOff.feedId) (.field 0 Rec.Adapter.feedIdOff)
  let sameQuote ← Query.same (.field 1 PythOff.feedId) (.field 0 Rec.Adapter.quoteFeedIdOff)
  let price ← Query.word 1 PythOff.price
  let conf ← Query.word 1 PythOff.conf
  let expo ← Query.tag 1 PythOff.expo
  let time ← Query.word 1 PythOff.publishTime
  let posted ← Query.word 1 PythOff.postedSlot
  let pinned := (flags &&& (if quote then FLAG_PIN_QFID else FLAG_PIN_FID)) != 0
  let neg := (expo &&& 0x80000000) != 0
  let size : UInt64 := (if neg then 0 - expo else expo).toUInt64
  let ok := disc == DISC_PYTH_V2 && level == 1 &&
    (if pinned then (if quote then sameQuote else sameBase) else true) && price != 0 && (price >>> 63) == 0 &&
    size <= (if neg then 18 else 6) && (time >>> 63) == 0 && (lim.now.time >>> 63) == 0 &&
    (if time > lim.now.time then time - lim.now.time else 0) <= 30 && posted <= lim.now.slot
  -- the scaled price is at most `MAX_PRICE` or too big to use; then it is not scaled at all
  -- the decimal shift of the scaling, 0 when it only divides
  let shift := if neg then (if size > 6 then 0 else 6 - size) else 6 + size
  let bound := if (if neg then size else 0) > 6 then 0xFFFFFFFFFFFFFFFF else pow10 (12 - shift)
  -- false unless `ok`, the price is within the bound and at least the confidence; written with one
  -- comparison because the certifier does not follow `&&` here
  let fits := decide (price - 1 < (if conf <= price then (if ok then bound else 0) else 0))
  let p ← (scaleE6Shared (if fits then price else 0) expo false).query
  let c ← (scaleE6Shared (if fits then conf else 0) expo true).query
  return if ok then reading true lim time time p c fits else broken

@[inline] def chainlinkReading (lim : Limits) : Query (Fin 2) l Reading := do
  let size ← Query.size 1
  Query.check (size >= ChainlinkOff.headerTotal + ChainlinkOff.entrySize) Err.accountDataTooSmall
  let disc ← Query.word 1 0
  let version ← Query.byte 1 ChainlinkOff.version
  let dec ← Query.byte 1 ChainlinkOff.decimals
  let round ← Query.tag 1 ChainlinkOff.latestRoundId
  let len ← Query.tag 1 ChainlinkOff.liveLength
  let cur ← Query.tag 1 ChainlinkOff.liveCursor
  let index := if len == 0 then 0 else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64
  let entry := ChainlinkOff.headerTotal + index * ChainlinkOff.entrySize
  Query.check (size >= entry + ChainlinkOff.entrySize) Err.accountDataTooSmall
  let pub ← Query.word 1 (entry + ChainlinkOff.entrySlot)
  let lo ← Query.word 1 (entry + ChainlinkOff.entryAnswerLo)
  let hi ← Query.word 1 (entry + ChainlinkOff.entryAnswerHi)
  let ok := disc == DISC_CHAINLINK && version == 2 && round != 0 && len != 0 && (hi >>> 63) == 0 &&
    (hi != 0 || lo != 0) && dec <= 18 && pub <= lim.now.slot
  let d := dec.toUInt64
  let fits := ok && (if d <= 6 then hi == 0 && lo <= pow10 (6 + d) else hi < pow10 (d - 6))
  let p ← (scaleU128Shared (if fits then hi else 0) (if fits then lo else 0)
    (0 - dec.toUInt32) false).query
  return if ok then reading false lim round.toUInt64 pub p 0 fits else broken

@[inline] def switchboardReading (lim : Limits) : Query (Fin 2) l Reading := do
  Query.check ((← Query.size 1) >= SwitchboardOff.minSize) Err.accountDataTooSmall
  let disc ← Query.word 1 0
  let lo ← Query.word 1 SwitchboardOff.resValLo
  let hi ← Query.word 1 SwitchboardOff.resValHi
  let stdLo ← Query.word 1 SwitchboardOff.resStdLo
  let stdHi ← Query.word 1 SwitchboardOff.resStdHi
  let samples ← Query.byte 1 SwitchboardOff.numSamples
  let pub ← Query.word 1 SwitchboardOff.resSlot
  let ok := disc == DISC_SWITCHBOARD && samples != 0 && pub != 0 && (hi >>> 63) == 0 &&
    (hi != 0 || lo != 0) && (stdHi >>> 63) == 0 && pub <= lim.now.slot
  let fits := ok && hi < 999999999999 && (stdHi < hi || (stdHi == hi && stdLo <= lo))
  let p ← (scaleU128Shared (if fits then hi else 0) (if fits then lo else 0)
    (0 - 18) false).query
  let c ← (scaleU128Shared (if fits then stdHi else 0) (if fits then stdLo else 0)
    (0 - 18) true).query
  return if ok then reading false lim pub pub p c fits else broken

end Percolator.Oracle
