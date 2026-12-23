/-
  Percolator.Verify.Promise6ProgGovIncExtra — Compiled CPI-free footprints & direct `CoreRely`
  discharge for `GovernanceModule` Op 5 (`FinalizeProposal`) and Op 10 (`VetoProposal`)
  (ZERO `CoreRely` premise, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgGovIncSteps
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Helpers

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgGovIncExtra

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit
open Percolator.Verify.Promise6ProgGovIncSteps
open Percolator.GovernanceModule

private theorem pure_isWritable {acc : AccountView} : PureM (AccountView.isWritable acc) :=
  PureM.bind (fun _ _ _ h => PureM.rawLoadU8 _ _ _ _ h) fun b => PureM.pure (b != 0)

/-! ## 1. `GovernanceModule` Op 5 (`FinalizeProposal`) & Op 10 (`VetoProposal`) -/

/-- Op 5 is a declared handler without a call. -/
theorem gov_op5_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleFinalizeProposal ms sg ix hCpi) :=
  Percolator.Governance.Proofs.Decide.finalize_eq ▸ HandlerExternal.coreRely_of_exactly hB
    (HandlerExternal.coreRely_of_handler Percolator.GovernanceModule.finalizeHandler
      (Percolator.Governance.Proofs.Decide.finalize_safe _) (Percolator.Governance.Proofs.Decide.finalize_bounded _)
      (fun _ _ _ => rfl) hNe hSys hSpl hB live)

/-- Op 10 is a declared handler without a call. -/
theorem gov_op10_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleVetoProposal ms sg ix hCpi) :=
  Percolator.Governance.Proofs.Decide.veto_eq ▸ HandlerExternal.coreRely_of_exactly hB
    (HandlerExternal.coreRely_of_handler Percolator.GovernanceModule.vetoHandler
      (Percolator.Governance.Proofs.Decide.veto_safe _) (Percolator.Governance.Proofs.Decide.veto_bounded _)
      (fun _ _ _ => rfl) hNe hSys hSpl hB live)

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgGovIncExtra.")

end Percolator.Verify.Promise6ProgGovIncExtra
