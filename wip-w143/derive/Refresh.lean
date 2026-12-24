import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Portfolio

/-! Old sentence of Op 10 (`PromiseCoreCranksFwd.op10_refreshLeg_constructive`: a settled position can be refreshed),
restated over the new call, from `OneOfThemWorks` alone.
The new call takes the whole portfolio, so the old premise "settled" is needed for every position, and `Sane` and
`VaultCovers` are new. This says only that the call succeeds. What it does (dex and market unchanged, side and units
stay, the new margins) is in wsteps's `OldRefreshClearClaim`: `refreshed`, `refresh_both`, `refresh_frame`. -/
set_option autoImplicit false

namespace OldFromNewRefresh
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText

/-- A position that is settled and has no unpaid gain owes nothing, so it is not broke. -/
theorem settled_not_broke {op : UInt8} (r : Call op) (l : Rec.Leg) (gain : l.posPnl = 0)
    (at_index : l.side ≠ SIDE_FLAT → l.entryK = index (r.m l) l.side) : ¬ r.Broke l := by
  have zero : r.result l = 0 := by
    unfold Call.result resultOf
    split
    · rfl
    · rename_i h
      rw [at_index h]
      simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
      have : (0 : Int) ≤ ((most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat) : Int) := Int.natCast_nonneg _
      omega
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [zero, gain]; rfl
  unfold Call.Broke Call.missing Call.debt
  rw [loss]
  simp

theorem op10_refresh (works : OneOfThemWorks) {op : UInt8} (r : Call op) (vault : Pubkey)
    (sane : Sane r.c r.pid r.dex.key) (backed : VaultCovers r.c r.pid r.dex.key vault)
    (room : tokens r.c vault < most) (dex : DexOf r.c r.pid r.dex.key)
    (portfolio : PortfolioOf r.c r.pid r.dex.key r.portfolio.key)
    (all : (r.markets.map (·.key)).Perm (r.mine.map (·.market)))
    (ordered : (r.markets.map fun k => (marketAt r.c k.key).marketId.toNat).Pairwise (· < ·))
    (writable : r.portfolio.writable)
    (markets : ∀ m ∈ r.markets, m.writable)
    (ix : r.ix = ⟨#[IxOp.refreshLeg]⟩)
    (settled : ∀ l ∈ r.mine, l.posPnl = 0 ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (r.m l) l.side)) : r.ok :=
  (works r vault sane backed room dex portfolio all ordered writable markets).1 ix
    fun l h => settled_not_broke r l (settled l h).1 (settled l h).2

end OldFromNewRefresh

#print axioms OldFromNewRefresh.settled_not_broke
#print axioms OldFromNewRefresh.op10_refresh
