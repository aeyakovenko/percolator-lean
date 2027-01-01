/-!
# When a publication is fresh
-/
set_option autoImplicit false

namespace Percolator.Oracle

/-- Now: the slot and the unix time. -/
structure Now where
  slot : UInt64
  time : UInt64

/-- A time in seconds is at most 30 ahead of Solana's clock. -/
@[inline] def notFarAhead (now : Now) (time : UInt64) : Bool :=
  (if time > now.time then time - now.time else 0) <= 30

/-- Age by the feed's own time: in seconds (at most 30 ahead) or in slots. -/
@[inline] def freshAt (inSeconds : Bool) (now : Now) (time maxAge : UInt64) : Bool :=
  if inSeconds then
    let age := if time > now.time then 0 else now.time - time
    notFarAhead now time && age <= maxAge
  else now.slot >= time && now.slot - time <= maxAge

end Percolator.Oracle
