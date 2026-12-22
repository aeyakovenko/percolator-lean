import Percolator.Audit.ExitStepOracleAmm
import LeanSVM.Verify.Hygiene

/-! Statement-hygiene and axiom audit of the generated OracleAMM `ExitStepIff` instances (`percolator-lean#330` B1).
Kept apart from `ExitStepOracleAmm.lean`, which `ripsolve` regenerates. -/

#eval show Lean.Elab.Command.CommandElabM Unit from
  Lean.Elab.Command.liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.OracleAmmExit.")
