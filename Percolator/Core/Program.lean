import LeanSVM.Verify.DispatchRows
import Percolator.Core.Impl.InitDex
import Percolator.Core.Impl.CreateMarket
import Percolator.Core.Impl.NewPrice
import Percolator.Core.Impl.NewPortfolio
import Percolator.Core.Impl.Deposit
import Percolator.Core.Impl.WithdrawCollateral
import Percolator.Core.Impl.PotPayout
import Percolator.Core.Impl.ClaimReward
import Percolator.Core.Impl.PortfolioProgram
import Percolator.Core.Impl.ClearPositionDsl
import Percolator.Core.Impl.StartWindDown
import Percolator.Core.Impl.Resolve
import Percolator.Core.Impl.Claim
import Percolator.Core.Impl.ClosePortfolio
import Percolator.Core.Impl.SetMatcher
import Percolator.Core.Impl.CloseMarket
import Percolator.Core.Impl.TakeoverProgramPointers
import Percolator.Core.Impl.TradeWithMatcherPointers

/-!
# The Core program: one row for each operation

The first data byte picks the row. Every row is a declared handler; a byte without a row is refused.
-/
set_option autoImplicit false

namespace Percolator.Core
open LeanSVM LeanSVM.Verify.CheckedDispatch Percolator Percolator.Core.Impl

def rows : OpcodeRows :=
  [(IxOp.initDex, initDexEntry),
   (IxOp.createMarket, CreateMarket.createEntry),
   (IxOp.updateOracle, NewPrice.priceEntry),
   (IxOp.initPortfolio, NewPortfolio.initEntry),
   (IxOp.depositCollateral, Deposit.collateralEntry),
   (IxOp.withdrawCollateral, Withdraw.withdrawEntry),
   (IxOp.depositInsurance, Deposit.insuranceEntry),
   (IxOp.withdrawInsurance, PotPayout.insuranceEntry),
   (IxOp.refreshLeg, PortfolioProgram.refresh.entry),
   -- to come: trade (11)
   (IxOp.trade, Trade.entry),
   (IxOp.liquidate, PortfolioProgram.closeBroken.entry),
   (IxOp.clearDeadLeg, ClearPosition.clearEntry),
   (IxOp.startWindDown, StartWindDown.windDownEntry),
   (IxOp.takeover, TakeoverProgram.entry),
   (IxOp.resolveMarket, Resolve.resolveEntry),
   (IxOp.claimResolved, Claim.claimEntry),
   (IxOp.closeAccount, ClosePortfolio.closePortfolioEntry),
   (IxOp.claimReward, ClaimReward.claimEntry),
   (IxOp.setPortfolioMatcher, SetMatcher.setMatcherEntry),
   -- to come: tradeWithMatcher (23)
   (IxOp.tradeWithMatcher, TradeWithMatcher.entry),
   (IxOp.depositBuffer, Deposit.bufferEntry),
   (IxOp.withdrawBuffer, PotPayout.bufferEntry),
   (IxOp.closeMarket, CloseMarket.closeMarketEntry)]

def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

def runProgram (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (program input) s

end Percolator.Core
