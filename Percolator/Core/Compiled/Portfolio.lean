import LeanSVM.Verify.PassedWalkCommand
import Percolator.Core.Impl.PortfolioWalk

/-!
# Refresh and Op 12, as compiled

`svm_passed_walk` writes the entry of a walk declared in `Impl/PortfolioWalk.lean` and proves that it is the walk's
(`refresh.entry_eq`, `closeBroken.entry_eq`).
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.PortfolioProgram

open LeanSVM LeanSVM.Verify Percolator

svm_passed_walk refresh := Percolator.Core.Impl.PortfolioWalk.refresh
svm_passed_walk closeBroken := Percolator.Core.Impl.PortfolioWalk.closeBroken

end Percolator.Core.Impl.PortfolioProgram
