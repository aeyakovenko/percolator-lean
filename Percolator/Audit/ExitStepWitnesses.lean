import Percolator.Audit.ExitStepQueueChains
import Percolator.Insurance.Abi.Insurance

/-!
# Percolator.Audit.ExitStepWitnesses

A concrete state on which the premises of `insRequest_exitStep` hold together (`percolator-lean#352`): a live
insurance market, Op 4 with exit cap 40. Success comes from the `Enabled → ok` direction of the instance.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

section Insurance
open Percolator.InsuranceModule Percolator.Insurance.Abi Percolator.Insurance.Audit
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-- Insurance 1000, 100 fronted and 1100 pool shares, so 40 requested shares are capped at 40. -/
def insLiveChain : Chain :=
  mkInsChain 1000
    [ mkInsPoolAcct 1_100 insPoolDelay insMktId
    , mkInsReceiptAcct insOwnerKey 100 0 0 0 0 10
    , mkSysAcct insOwnerKey 500_000
    , mkInsMktAcct insMktId 1_000 100 ]

abbrev insLiveMetas : List TxAccMeta := requestMetas insPoolKey insReceiptKey insOwnerKey insMktKey

theorem insLive_setup : LocalTxSetup insLiveChain insLiveMetas [insOwnerKey] (requestWithdrawIx 40) insPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem insLive_ready :
    RequestReady insLiveChain insPid insPoolKey insReceiptKey insOwnerKey insMktKey (requestWithdrawIx 40) := by
  constructor
  all_goals decide +kernel

theorem insLive_funded : Funded insLiveChain insLiveMetas := by
  unfold Funded
  decide +kernel

/-- The fixture as an Op 4 setup. -/
theorem insLive_requeue : InsRequeueReady insPid insPoolKey insReceiptKey insOwnerKey insMktKey {} insLiveChain
    insLiveChain [insOwnerKey] (requestWithdrawIx 40) :=
  { keeps := ⟨rfl, rfl⟩
    setup := PrefixWithDup.ofLocal (fun _ => trivial) insLive_setup (by decide)
    funded := insLive_funded
    auth := by decide
    writable := rfl
    request := insLive_ready
    alone := rfl }

/-- **A live Insurance request** succeeds through real dispatch and writes exit cap 40 to the receipt. -/
theorem ins_requestWithdraw_live_witness :
    insDispatch.ok insLiveChain insPid insLiveMetas [insOwnerKey] (requestWithdrawIx 40) = true ∧
      (recOf (insDispatch.run insLiveChain insPid insLiveMetas [insOwnerKey] (requestWithdrawIx 40))
        insReceiptKey).exitCap = 40 := by
  have S := insLive_requeue.setup
  have idle : (recOf insLiveChain insReceiptKey).pending = 0 := by decide +kernel
  obtain ⟨_, eval⟩ := price (q := {}) (sg := [insOwnerKey]) S.toStrict.bounds insLive_ready (by decide) idle
    (by decide +kernel)
  have en : InsRequestEnabled (Query.inputs insLiveChain insLiveMetas [insOwnerKey] (requestWithdrawIx 40) insPid
      (prefixIndex 4 S.lenLe)) ⟨insPid, insLiveMetas, [insOwnerKey]⟩ insLiveChain := ⟨rfl, _, eval⟩
  have main := insRequest_exitStep.1 insLiveChain insPid insLiveMetas [insOwnerKey] (requestWithdrawIx 40) S
    (by decide) (by decide +kernel) trivial
  refine ⟨main.1.mpr ⟨en, trivial⟩, ?_⟩
  rw [insRequeue_readback insLive_requeue idle (main.2.2.2 ⟨en, trivial⟩)]
  decide +kernel

end Insurance

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
