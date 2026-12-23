import LeanSVM.Verify.PassedWalkCommand
import Percolator.Core.Impl.PortfolioWalk

/-! The two entries of the portfolio's walk: the refresh and mode 0. -/
namespace Percolator.Core.Impl.PortfolioProgram

open LeanSVM LeanSVM.Verify Percolator

svm_passed_walk refresh := Percolator.Core.Impl.PortfolioWalk.refresh
svm_passed_walk closeBroken := Percolator.Core.Impl.PortfolioWalk.closeBroken

end Percolator.Core.Impl.PortfolioProgram
