import Percolator.Verify.CoreGenesisLedgerTrace
import Percolator.Verify.CoreGenesisTraceWitness
import Percolator.Verify.CoreGenesisTraceExtraWitness
import Percolator.Verify.CoreGenesisTraceOp23Witness
import Percolator.Verify.LedgerTraceInitDexAccounting
import Percolator.Verify.LedgerTraceNonNative
import Percolator.Verify.LedgerTraceOpAccounting
import Percolator.Verify.LedgerTraceSplTransferWitness
import Percolator.Verify.Promise6ProgCompanionKit
import Percolator.Verify.PromiseCertifiedForward
import Percolator.Verify.PromiseCompBackwardSafety
import Percolator.Verify.PromiseCoreBackwardSafety
import Percolator.Verify.PromiseCoreCompiledBridge
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.PromiseCoreFlatExit
import Percolator.Verify.PromiseCoreMultiDex
import Percolator.Verify.PromiseCoreOutageWindDown
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.PromiseGovIncRewardFwd
import Percolator.Verify.PromiseGovernanceAndIncentives
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.PromiseLpExitGame
import Percolator.Verify.PromiseRewardAndOracles
import Percolator.Verify.PromiseRewardClaimFwd
import Percolator.Verify.Simd0460Safety
import Percolator.Verify.TypedCertifiedElfNonVacuity

/-!
# Audit entry points

This module imports the proof families. `TypedHygieneCheck` audits their transitive closure.
The numbered claims, theorem links, assumptions and remaining gaps are in `INVARIANTS.md`.

* Start at `PromiseCoreWaveHandlersLiq.core_wave_handlers` for all 21 Core handlers.
  `TypedChainComposition.typed_of_exec` connects dispatch to the typed step relation.
  `PromiseCoreCompiledBridge.reaped_trace_safety` tracks market lifetimes across zero-lamport deletion.
* `PromiseCoreWaveHandlersSimple.core_dispatch_funding_cap` checks the serialized oracle update.
  The adapter and matcher claims are grouped in `PromiseRewardAndOracles`.
* For exit liveness see `PromiseCoreFlatWithdrawFwd`. The insurance program's promises are listed in
  `Percolator/Insurance/Audit/InsuranceAll.lean`: a request, its withdrawal with the real Core, and closing.
  `Claim.Works` with `Claim.Tokens` (`Percolator/Incentives/Audit/Claim.lean`) and `PromiseRewardClaimFwd` prove mint
  and transfer under SPL checks.
* `PromiseCertifiedForward` transfers successful runs to machine executions under certificate and
  runtime hypotheses. The witness below concerns model histories only.
-/

set_option autoImplicit false

namespace Percolator.Verify.PromiseMasterIndex

open Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.PromiseCoreWorld
open Percolator.Verify.PromiseCoreFlatExit
open Percolator.Verify.PromiseCrossProgram6

/-- Master non-vacuity witness confirming Core outage exit and 6-program Rely-Guarantee
    composition are both inhabited. -/
theorem master_promise_layers_inhabited :
    (∃ w w' u m, CoreTrace GenesisCoreWorld w ∧
      (∃ mk, w.markets m = some mk ∧ ¬ w.Fresh mk) ∧
      FullExit u w w' ∧ w'.paidOut u = 100) ∧
    (∃ sₙ, Star (MultiModuleStep (percolator6 7 9 2000)) genesis sₙ ∧
      GlobalSafe 7 9 2000 sₙ ∧ sₙ.coreVault = 205 ∧ sₙ.vNav = 40 ∧
      sₙ.insurance = 75 ∧ sₙ.gEscrow = 10) :=
  ⟨by
      obtain ⟨w, w', h1, h2, h3, h4⟩ := outage_exit_witness
      exact ⟨w, w', _, _, h1, h2, h3, h4⟩,
    by
      obtain ⟨sₙ, hTr, hSafe, h1, _, h3, _, h5, _, _, _, _, h9, _, _⟩ := percolator6_trace_witness
      exact ⟨sₙ, hTr, hSafe, h1, h3, h5, h9⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseMasterIndex."

end Percolator.Verify.PromiseMasterIndex
