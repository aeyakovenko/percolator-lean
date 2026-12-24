import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.LentSteps

/-! # Cross margin in full: if the losers can pay, anybody can turn every gain into cash

Close the three `sorry`s. Allowed axioms: propext, Classical.choice, Quot.sound. No native_decide, no bv_decide.
To build on: `release`, `settle`, `Holder`, `Move` (Core/Proofs/ExitRelease.lean) refresh a list of portfolios with
nobody's signature; `Owes` and `lentOpSteps` (Core/Proofs/Lent*.lean) say what a market owes in any history. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

/-- The paid money of `p` alone pays all losses of `p` at the current prices: no gain elsewhere is needed. -/
def PaysOwnLosses (c : Chain) (p : Pubkey) : Prop :=
  ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat

/-- Warm-up 1, one call: who can pay all losses from free money has no broke position, so a refresh is not refused. -/
theorem nobody_broke (r : Call IxOp.refreshLeg) (happens : Sane r.c r.pid r.dex.key)
    (is : PortfolioOf r.c r.pid r.dex.key r.portfolio.key)
    (covered : ((r.mine.map r.debt).sum) ≤ r.h.capital.toNat) : ∀ l ∈ r.mine, ¬ r.Broke l := by
  sorry

/-- Warm-up 2, one state: once every position of an active market is settled, the market can pay every gain it owes. -/
theorem settled_market_can_pay (dep : Deployment) (dex k : Pubkey) (c : Chain)
    (reached : ReachedWithLossesInFull dep dex k c) (market : MarketOf c dep.progId dex k)
    (active : (marketAt c k).status = STATUS_ACTIVE)
    (settled : ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : CanPay (marketAt c k) := by
  sorry

/-- **Every gain becomes cash.** All positions are in active markets, and every trader's own paid money covers that
    trader's losses. Then at most two refreshes per trader, in one slot, which nobody has to sign, pay every gain in
    full. After them each trader's cash is all that the trader is worth, over all markets together: gains in one
    market have paid losses and margins in the others. The positions stay. -/
def EveryGainBecomesCash : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  traders.Nodup → (∀ p ∈ traders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders) →
  (∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
    ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) →
  ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

theorem everyGainBecomesCash : EveryGainBecomesCash := by
  sorry

end Percolator.Core.Proofs.CrossMarginFull
