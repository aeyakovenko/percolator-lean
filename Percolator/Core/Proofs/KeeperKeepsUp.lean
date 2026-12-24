import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.NeverStep

/-! # Once every portfolio is up to date, no active market owes a gain (4g of the headline page)

Every loss is booked then, so the pool alone holds every gain that is owed (the balance of 4b), and a portfolio that
is up to date keeps no gain that its market can pay. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KeeperKeepsUp
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- On a way where every loss fits, the market's money covers what is owed and not yet booked. -/
theorem owes_history (dep : Deployment) (dex k : Pubkey) (c : Chain)
    (way : ReachedWithLossesInFull dep dex k c) : Proofs.Lent.Owes c dep.progId dex k :=
  (Proofs.Lent.owes_reached Proofs.Lent.lentOpSteps way).2

/-- A settled portfolio has nothing left to book in any market. -/
theorem nothing_due (c : Chain) (p k : Pubkey) (settled : Settled c p) : Proofs.Lent.due c p k = 0 := by
  sorry

/-- When nothing is left to book, the pool alone holds every gain that is owed. -/
theorem owed_in_pool (c : Chain) (pid dex k : Pubkey) (bal : Proofs.Lent.Balanced c pid dex k)
    (none : ∀ p, PortfolioOf c pid dex p → Proofs.Lent.due c p k = 0) :
    (marketAt c k).totalPosPnl.toNat ≤ (marketAt c k).realizedPool.toNat := by
  sorry

/-- An up to date portfolio has no unpaid gain in an active market whose pool holds all that it owes. -/
theorem gain_is_paid (c : Chain) (p : Pubkey) (l : Rec.Leg) (fresh : UpToDate c p) (mine : l ∈ positions c p)
    (active : (marketAt c l.market).status = STATUS_ACTIVE)
    (held : (marketAt c l.market).totalPosPnl.toNat ≤ (marketAt c l.market).realizedPool.toNat) : l.posPnl = 0 := by
  have inv : (l.posPnl = 0 ∨ ¬Positions.CanPay (marketAt c l.market)) ∧ l.lockedMm ≤ l.cachedMm :=
    by
    have h_use := fresh.2.1
    have fwd := h_use l mine
    simp_all only [Positions.CanPay, funds, not_and, Nat.not_le, true_and, and_true, and_self]
  (grind [Positions.CanPay, funds])

/-- **4g of the headline page.** -/
theorem allUpToDateOwesNoGain : AllUpToDateOwesNoGain := by
  intro dep dex c reached ways fresh p isP l mine active
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex
  have market : MarketOf c dep.progId dex l.market := ((sane.2.1 p isP).2.2.2 l mine).1
  have bal := owes_history dep dex l.market c (ways _ market) market active
  have held := owed_in_pool c dep.progId dex l.market bal
    (fun q isQ => nothing_due c q l.market (fresh q isQ).1)
  exact gain_is_paid c p l (fresh p isP) mine active held

end Percolator.Core.Proofs.KeeperKeepsUp

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.KeeperKeepsUp."
