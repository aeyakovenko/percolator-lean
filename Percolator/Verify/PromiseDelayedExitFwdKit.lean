import LeanSVM.Verify.ExitViewAuto

namespace Percolator.Verify.PromiseDelayedExitFwdKit
open LeanSVM LeanSVM.Verify

/-- The share argument of an exit instruction `[tag : u8, shares : u64]`: its offset, and its value in `ix`. -/
scoped notation "ixShares" => (1 : UInt64)

/-- The share argument of the exit instruction `ix`. -/
abbrev ixReq (ix : ByteArray) : UInt64 := byteArrayReadU64 ix (UInt64.toNat ixShares)

end Percolator.Verify.PromiseDelayedExitFwdKit
