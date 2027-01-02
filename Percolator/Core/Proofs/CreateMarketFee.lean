import Percolator.Core.Proofs.CreateMarket

/-! # In every market that `CreateMarket` makes, the fee rate is below the margin rate

So each dollar of a takeover brings something to the lock: the `mmBps - liqFeeBps` that `Takeover` divides by is not 0.
The two rates never change afterwards (`Never`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CreateMarket
open Percolator Percolator.Core.Audit Percolator.Core.Audit.CreateMarket

theorem fee_below_margin (d : Call) (ok : d.ok) : d.market.after.liqFeeBps < d.market.after.mmBps := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, sound, -⟩ := (works d).mp ok
  obtain ⟨five, -, -, moves, -⟩ := sound
  have same := (exactlyAsAsked d ok).2.2
  rw [show d.market.after.liqFeeBps = d.terms.liqFeeBps by rw [same],
    show d.market.after.mmBps = d.terms.mmBps by rw [same], UInt64.lt_iff_toNat_lt]
  rw [UInt64.le_iff_toNat_le, show (1 : UInt64).toNat = 1 from rfl] at moves
  unfold CoversFiveMoves at five
  dsimp only at five
  omega

end Percolator.Core.Proofs.CreateMarket
