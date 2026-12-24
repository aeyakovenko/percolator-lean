import Percolator.Core.Proofs.EverybodyOut
import Percolator.Core.Proofs.ExitRelease

/-! # Everybody gets out of a dead market

`NobodyStuckEver` says that nobody can hold up the release of a dead market, and `EverybodyCanLeave` that everybody
without an open position can take their money out. The goal joins them: all holders of a dead market get their money.

Issue #429. Close the two `sorry`s here; what `EverybodyOut.lean` states may be used as it is (issue #428). Allowed
axioms: propext, Classical.choice, Quot.sound. No native_decide, no bv_decide. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (Unsigned DeadMarket Holders Released PaidOut NoGainCut)

/-- **Everybody gets out of a dead market.** First at most
`2 + 3 * holders.length` calls that nobody signs release the market and pay every gain there as `PaidOut` says. Then
each holder has no position left and takes all their money out, with one withdrawal, in any order, in the same slot.
`into` is the token account that each holder names. All premises speak of the chain before the first call. What the
holders will get is not known then, so each account is asked to have room for all that is in the vault; on Solana it
always has.
WARNING: this is about holders who have positions in this market only. Who has an open position in another market too
keeps money there as its margin: they can take out what `Withdraw.Works` allows. -/
def EverybodyLeavesADeadMarket : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (into : Pubkey → Pubkey),
  DeadMarket dep c dex mkt → Holders c dep.progId dex mkt holders →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) →
  TokenInOrder c dex → (∀ p ∈ holders, CanReceive c dex p (into p) ∧
    tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) →
  let leavers := holders.map fun p => (p, into p)
  ∃ calls c₁ c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c₁ ∧ Released c₁ dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c₁ mkt holders) ∧
    Leave dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = c.slot ∧
    ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧ free c₁ p = Headline.money c₁ p ∧
      tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p)

/-! ### To prove -/

/-- The way out leaves everything that the withdrawals need. This is the larger half of the work. `Exit.wayOut` does not
say it. Hint: `windDown`, `release`, `resolve` and `claims` already carry `Ready` or can, and which portfolios there
are. They do not carry that other accounts stay, that owners stay, and that no position is new. Every single call has
these (`NothingElse`-like sentences and `PositionsStay` of its audit page), so the inductions have to be repeated with
them. -/
theorem release_leaves_the_rest {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (dead : DeadMarket dep c dex mkt) (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) (order : TokenInOrder c dex) :
    ∃ calls c₁, calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c₁ ∧
      Released c₁ dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c₁ mkt holders) ∧
      Payable c₁ dep.progId dex (vaultOf c dex) ∧ c₁.slot = c.slot ∧
      (∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
        (portfolioAt c₁ p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c₁.acctOrEmpty k = c.acctOrEmpty k := by
  sorry

theorem everybodyLeavesADeadMarket : EverybodyLeavesADeadMarket := by
  sorry

end Percolator.Core.Proofs.EverybodyOut
