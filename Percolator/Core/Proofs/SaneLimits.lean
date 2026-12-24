import Percolator.Core.Audit.Positions

/-! # The limits of a market of a sane DEX -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

theorem Sane.limits {c : Chain} {pid dex : Pubkey} (sane : Sane c pid dex) (k : Pubkey) (is : MarketOf c pid dex k) :
    Limits (marketAt c k) :=
  (sane.2.2.1 k is).1

/-- No premium was set in the future. -/
theorem Sane.premiumPast {c : Chain} {pid dex : Pubkey} (sane : Sane c pid dex) (k : Pubkey)
    (is : MarketOf c pid dex k) : (marketAt c k).premiumSlot.toNat ≤ c.slot.toNat :=
  (sane.2.2.1 k is).2

end Percolator.Core.Audit.Positions
