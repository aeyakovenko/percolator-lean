import LeanSVM.Verify.Hygiene
import Percolator.Proofs.KeepersCollected
import Percolator.Proofs.KeepersExample
import Percolator.Proofs.KeepersPaid
import Percolator.Core.Proofs.PortfolioAgain

/-! # Proofs of `Percolator.Audit.Keepers` -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers

theorem orderExample : Percolator.Audit.Keepers.OrderExample := by
  obtain ⟨c₁, c₂, d, first, second, same, room, paid, early, short⟩ := KeepersExample.order_example
  exact ⟨_, _, _, c₁, c₂, d, _, _, _, first, second, early, by decide +kernel, same, room, paid, short⟩

theorem promises : Percolator.Audit.Keepers.Promises :=
  ⟨nobodyIsNamed, onlyTheirAccounts, Percolator.Core.Proofs.PortfolioThen.upToDateAfterwards,
    Percolator.Core.Proofs.PortfolioAgain.upToDateMeansNothingToDo, paidMeansSameResult, orderExample,
    onePriceInASlot⟩

end Percolator.Proofs.Keepers

#print axioms Percolator.Proofs.Keepers.promises
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Proofs.Keepers."
