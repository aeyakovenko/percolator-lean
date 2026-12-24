import Percolator.Oracle.Records
import Percolator.Oracle.Impl.Feed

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

/-- A publication that is formed and not dated in the future. -/
@[inline] def judge (pyth : Bool) (lim : Limits) (s : Seen) : Reading :=
  if s.formed && s.dated then
    ⟨true, s.id, s.price, s.conf, s.time,
      freshAt pyth lim.now s.time lim.maxAge && s.price != 0 && s.price <= MAX_PRICE &&
        lim.maxConf <= BPS_DEN && s.conf <= s.price * lim.maxConf / BPS_DEN⟩
  else broken

@[inline] def customReading (lim : Limits) : Query (Fin 2) l Reading := do
  return judge false lim (← seeCustom 1 lim.now)

@[inline] def pythReading (lim : Limits) (quote : Bool) : Query (Fin 2) l Reading := do
  let flags ← Query.byte 0 Rec.Adapter.flagsOff
  let sameBase ← Query.same (.field 1 PythOff.feedId) (.field 0 Rec.Adapter.feedIdOff)
  let sameQuote ← Query.same (.field 1 PythOff.feedId) (.field 0 Rec.Adapter.quoteFeedIdOff)
  let pinned := (flags &&& (if quote then FLAG_PIN_QFID else FLAG_PIN_FID)) != 0
  return judge true lim (← seePyth 1 lim.now (if pinned then (if quote then sameQuote else sameBase) else true))

@[inline] def chainlinkReading (lim : Limits) : Query (Fin 2) l Reading := do
  return judge false lim (← seeChainlink 1 lim.now)

@[inline] def switchboardReading (lim : Limits) : Query (Fin 2) l Reading := do
  return judge false lim (← seeSwitchboard 1 lim.now)

end Percolator.Oracle
