import Percolator.Layout
import Percolator.OracleAdapter

/-!
# Percolator.Oracle.Impl.AdapterRecordPlan

What recording one look at a pinned feed does to one side (base or quote) of an adapter.
-/

set_option autoImplicit false

namespace Percolator.Oracle

/-- What one side of an adapter remembers. `price = 0`: no publication was stored yet. -/
structure Side where
  /-- The newest publication ever seen. -/
  seen     : UInt64
  /-- Whether that newest publication can be used. -/
  live     : Bool
  /-- The last usable publication: its number, price, confidence and the feed's own time. -/
  id       : UInt64
  price    : UInt64
  conf     : UInt64
  time     : UInt64
  /-- The slot of the last look. -/
  lookedAt : UInt64

/-- What the pinned feed holds now. -/
structure Reading where
  /-- The content parses, matches the pinned feed id and is not dated in the future. -/
  ok     : Bool
  id     : UInt64
  price  : UInt64
  conf   : UInt64
  time   : UInt64
  /-- Fresh, narrow enough and with a price. -/
  usable : Bool

/-- A publication the side has not stored yet: this look moves the average. -/
@[inline] def moves (s : Side) (r : Reading) : Bool :=
  r.ok && decide (s.seen ≤ r.id) && r.usable && (s.price == 0 || decide (s.id < r.id))

@[inline] def record (s : Side) (r : Reading) (slot : UInt64) : Side :=
  if !r.ok then { s with live := false, lookedAt := slot }
  else if r.id < s.seen then { s with lookedAt := slot }
  else if r.usable then
    { seen := r.id, live := true, id := r.id, price := r.price, conf := r.conf, time := r.time,
      lookedAt := slot }
  else { s with seen := r.id, live := false, lookedAt := slot }

/-- The smoothed price and the slot of the last look that moved it. `value = 0`: never moved. -/
structure Average where
  value   : UInt64
  movedAt : UInt64

/-- `price`, but not further than `maxDevBps` of `prev` from `prev`, rounded up. Off at 0 and
before the first average. -/
@[inline] def limitDeviation (prev price maxDevBps : UInt64) : UInt64 :=
  if maxDevBps == 0 || prev == 0 then price
  else
    let d := (prev * maxDevBps + (BPS_DEN - 1)) / BPS_DEN
    if price > prev then (if price - prev > d then prev + d else price)
    else if prev - price > d then prev - d else price

/-- The average after a look: a publication the side had not stored moves it, nothing else does. -/
@[inline] def average (s : Side) (r : Reading) (a : Average) (alphaBps maxDevBps slot : UInt64) :
    Average :=
  if moves s r then
    ⟨Percolator.OracleAdapter.ewmaBlendU64 a.value (limitDeviation a.value r.price maxDevBps) alphaBps,
      slot⟩
  else a

end Percolator.Oracle
