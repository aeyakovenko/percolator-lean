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

end Percolator.Core.Proofs.TakeoverDone
