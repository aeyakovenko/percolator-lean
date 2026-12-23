import Percolator.Matchers.Impl.OracleAmmBase

/-!
# Percolator.Matchers.Impl.OracleAmmStored

The layout of the context that is built by `CreateOracleAmm` and one add per market. It is
`AmmOff` and `AmmSlotOff`, with each market slot 32 bytes longer for the key of the market's
oracle adapter. The deployed context does not have this field.

Once every market is added the context has magic `MAGIC_MRET`, `AmmOff.allowedCount` markets,
and for market `i < allowedCount` the id at `AmmOff.allowedMarkets + 8 * i` and the slot at
`slot i`.
-/

set_option autoImplicit false

namespace Percolator.OracleAmmMatcher.Stored

open LeanSVM Percolator.OracleAmmMatcher

/-- The adapter account's key in a market slot, 32 bytes. -/
def adapter : UInt64 := AmmSlotOff.minMm + 8
def slotStride : UInt64 := adapter + 32
/-- The adapter program, 32 bytes, set when the context is created: every market's oracle authority
is the `authority` of an adapter of this program. -/
def oracleProg : UInt64 := AmmOff.slotsBase + 8 * slotStride
/-- The size of the context account. -/
def size : UInt64 := oracleProg + 32
/-- Where the slot of market `i` starts. -/
@[inline] def slot (i : UInt64) : UInt64 := AmmOff.slotsBase + i * slotStride

example : adapter = 184 ∧ slotStride = 216 ∧ oracleProg = 2112 ∧ size = 2144 := by decide

end Percolator.OracleAmmMatcher.Stored
