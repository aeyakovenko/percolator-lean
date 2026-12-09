import Percolator.Program
import Mathlib.Data.Nat.Basic

namespace Percolator.Program.Tests

open Percolator.Program

example : deriveAdlU64 10000 5000000010000 = 1 := by
  norm_num

example : postAdlRawAddU64 10000000 5000000010000 10000 = 500000001000000 := by
  norm_num

example : legEffectiveQty 500000001000000 1 = 5000000 := by
  norm_num

example : syncLegMargins { oi := 10000, r := 5000000010000, cachedMm := 0, cachedIm := 0, lockedMm := 0 } 500000001000000 = { oi := 10000, r := 5000000010000, cachedMm := 5000000, cachedIm := 5000000, lockedMm := 5000000 } := by
  norm_num

end Percolator.Program.Tests
