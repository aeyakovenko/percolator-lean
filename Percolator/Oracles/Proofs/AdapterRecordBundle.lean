import Percolator.Oracles.Proofs.AdapterRecordPromises
import Percolator.Oracles.Proofs.AdapterRuns

/-!
# Percolator.Oracles.Proofs.AdapterRecordBundle

All promises of `Audit/AdapterRecord.lean` together.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecordPromises
open Percolator.Oracles.Audit.AdapterRecord

theorem promises : Promises :=
  ⟨whoCan, notes, nothingElse, AdapterRecord.noted, AdapterRecord.movesWhen,
    AdapterRecord.newAverage, AdapterRecord.staysSound, AdapterRuns.recordExample⟩

end Percolator.Oracles.Proofs.AdapterRecordPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterRecordPromises."
