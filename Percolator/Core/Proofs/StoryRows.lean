import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.StoryWorld

/-!
# The premises of the rows

What the rows of the operations ask of a chain holds on every chain that the program made: before the first DEX, where
Core owns nothing, and after a market or a portfolio is closed. The lending rows also ask `LossesFit`. That is assumed
in 4b, and `reached_in_full` shows it along one history.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never (Numbered Statuses reached_sane reached_statuses opsStep)

theorem at_the_start {c : Chain} (nothing : StartsNew dep.progId c) :
    Reached Percolator.Core.program dep c := ⟨rfl, by decide, c, [], nothing, .nil _⟩

theorem always {d : Deployment} {c : Chain} (reached : Reached Percolator.Core.program d c) :
    Numbered c d.progId ∧ Statuses c d.progId ∧ (∀ dex, Sane c d.progId dex) ∧
      (∀ dex, Exact.ExactCounts c d.progId dex) ∧
      ∀ dex, DexOf c d.progId dex → OnlyItSigns d (dexAt c dex).vaultPda →
        VaultCovers c d.progId dex (dexAt c dex).vaultPda :=
  ⟨(reached_sane opsStep reached).1, reached_statuses MarketEach.marketOpSteps reached,
    (reached_sane opsStep reached).2, fun dex => Proofs.Never.countsAreExact _ _ dex reached,
    fun dex is signs => ((Proofs.Never.staysSane _ _ dex reached is).2
      (HistoryMoneyAll.vaultIsOurs_of_only opsStep reached is signs)).2⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
