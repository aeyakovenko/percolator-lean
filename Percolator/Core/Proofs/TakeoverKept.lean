import Percolator.Core.Proofs.TakeoverBooked
import Percolator.Core.Proofs.TakeoverSigned
import Percolator.Core.Proofs.TakeoverSane
import Percolator.Core.Proofs.TradeTotals

/-!
# Takeover sentences 9, 10 and 12: the market stays, nobody else loses a contract, only these accounts change
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (openIn_own)

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TradeDone.termsOf TradeDone.bookOf

/-- **9.** The market keeps its contracts, factors, prices, rules and money. Its counts of positions follow. -/
theorem marketStays {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    h.m' = { h.m with holdersLong := h.m'.holdersLong, holdersShort := h.m'.holdersShort,
                      activeLegs := h.m'.activeLegs } ∧
    CountsFollow h.before h.after h.loser h.taker h.market := by
  obtain ⟨-, rawLong, rawShort, legs, form⟩ := market_after done sane
  obtain ⟨long, short, -, open_⟩ := counted done sane
  have now : h.m' = marketAt h.after h.market := rfl
  refine ⟨by rw [now, form], ?_, long.eq, short.eq⟩
  simp only [openIn_own]
  exact open_.eq

/-- **10.** Another's position stays what it was. -/
theorem othersKeepTheirs {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {p : Pubkey}
    (is : PortfolioOf h.before h.pid h.dex p) (notLoser : p ≠ h.loser) (notTaker : p ≠ h.taker) :
    position h.after p h.market = position h.before p h.market := by
  have isM := done.records.2.2
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notM : p ≠ h.market := fun e => sizes (is.2.1.symm.trans (e ▸ isM.2.1))
  have legs : legsIn h.after p h.market = legsIn h.before p h.market := by
    unfold legsIn positions
    rw [stranger done notLoser notTaker notM]
  unfold position
  rw [legs]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  have c : contracts l (marketAt h.after h.market) = contracts l (marketAt h.before h.market) := by
    unfold Positions.contracts
    rw [factors_stay done sane isM]
  rw [c]

/-- **12.** Only the market and the two portfolios change, and of them only the data. `once` is for the caller: no
    portfolio of the two holds a market number twice afterwards. -/
theorem onlyTheseAccounts {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex)
    (once : ∀ p ∈ [h.loser, h.taker], ((positions h.after p).map (·.marketId)).Nodup) :
    (∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k) ∧
    (∀ k ∈ [h.market, h.loser, h.taker], TradeDone.SameAccount h.before h.after k) ∧
    OnlySums (portfolioAt h.before h.loser) (portfolioAt h.after h.loser) ∧
    OnlySums (portfolioAt h.before h.taker) (portfolioAt h.after h.taker) ∧ Sane h.after h.pid h.dex := by
  have only : ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k :=
    fun k out => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
      exact stranger done out.2.1 out.2.2 out.1
  have loser := party done (.inl rfl)
  have taker := party done (.inr rfl)
  refine ⟨only, fun k mem => ?_, loser.2.1, taker.2.1, sane_after done sane once⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (market_after done sane).1
    · exact loser.1
    · exact taker.1

end Percolator.Core.Proofs.TakeoverDone
