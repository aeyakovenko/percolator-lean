import Percolator.Proofs.KeepersCollected
import Percolator.Proofs.KeepersPaid
import Percolator.Core.Proofs.PortfolioAgain

/-! # Proofs of `Percolator.Audit.Keepers` -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers

theorem promises : Percolator.Audit.Keepers.Promises :=
  ⟨nobodyIsNamed, onlyTheirAccounts, Percolator.Core.Proofs.PortfolioThen.upToDateAfterwards,
    Percolator.Core.Proofs.PortfolioAgain.upToDateMeansNothingToDo, paidMeansSameResult, onePriceInASlot⟩

end Percolator.Proofs.Keepers
