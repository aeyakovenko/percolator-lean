import Percolator.Oracles.Proofs.EwmaExample
import Percolator.Oracles.Audit.OraclesAll
import Percolator.Oracles.Proofs.OracleAdapterNV
import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaLatch
import Percolator.Oracles.Proofs.EwmaOracleCrank
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.EwmaSettleWorks
import Percolator.Oracles.Proofs.EwmaLatch
import Percolator.Oracles.Proofs.EwmaPythNV
import Percolator.Oracles.Abi.EwmaOracle

/-!
# Percolator.Oracles.Proofs.EwmaOracleNV

Concrete 1-to-1 non-vacuity witnesses (`*NV`) for the `EwmaOracle` promises, plus `ewmaOracle_complete`,
combined `oracles_all_complete`, and strict namespace hygiene/axiom verification.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.Decl
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit Percolator.Oracles.Abi

private theorem ewo_step_ok_of_succeeded {st : SvmStep Unit}
    (h : Contract.succeeded st = true) : ∃ post, st = .ok () post := by
  cases st with
  | ok a post =>
    cases a
    exact ⟨post, rfl⟩
  | err _ _ => simp [Contract.succeeded] at h

private def ewoCrankLiveChain : Chain :=
  ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500

private def ewoCrankTermChain : Chain :=
  ewoCrankChain 600 2 MODE_TERMINAL 500 105_000 105_000 105_000

private theorem ewoCrankLiveBounds (ix : ByteArray) (hSz : ix.size ≤ 2) :
    AgaveTxBounds ewoCrankLiveChain ewoCrankMetas [] ix := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hTot : ACC_MEM_LO.toNat + 8 +
        totalAccsBytes (txAccSpecs ewoCrankLiveChain ewoCrankMetas []) + 8 + 2 + 32 < 2 ^ 64 := by
      decide +kernel
    omega

private theorem ewoCrankTermBounds :
    AgaveTxBounds ewoCrankTermChain ewoCrankMetas [] ewoCrankIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoCrankLive_ok :
    ∃ post, ewmaDispatchWith ewoCrankLiveChain ewoPid ewoCrankMetas [] ewoCrankIx
      acceptOracleCpi = .ok () post :=
  ewo_step_ok_of_succeeded
    (st := ewmaDispatchWith ewoCrankLiveChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi)
    (by decide +kernel)

theorem ewmaCrankGuardAndBoundsNV_proved : EwmaCrankGuardAndBoundsNV := by
  obtain ⟨post, hOk⟩ := ewoCrankLive_ok
  exact ⟨ewoCrankLiveChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey,
    acceptOracleCpi, post, ewoCrankLiveBounds ewoCrankIx (by decide), by decide, rfl,
    by decide +kernel, hOk⟩

private theorem ewoCrankTerm_err :
    (match ewmaDispatchWith ewoCrankTermChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
      | .err _ t => t.cpiTrace.isEmpty
      | .ok _ _ => false) = true := by
  decide +kernel

/-- A refused instruction leaves the chain's accounts alone. -/
theorem ewo_refused {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (no : ewmaOk c ewoPid ms sg ix = false) : (runEwma c ewoPid ms sg ix).accts = c.accts := by
  cases run : Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix ewoPid) with
  | err e t => exact (ewo_exec_err_accts run).2
  | ok u t =>
    simp [ewmaOk, Contract.succeeded, run] at no

theorem ewmaCrankRejectsTerminatedOrSpoofedNV_proved : EwmaCrankRejectsTerminatedOrSpoofedNV := by
  obtain ⟨post, hLiveOk⟩ := ewoCrankLive_ok
  have hTermSt : (readEwma (ewoCrankTermChain.acctOrEmpty ewoCfgKey).data).state =
      STATE_TERMINATED := by decide +kernel
  have hLiveSt : (readEwma (ewoCrankLiveChain.acctOrEmpty ewoCfgKey).data).state =
      STATE_LIVE := by decide +kernel
  have hRefused : ∃ e t, ewmaDispatchWith ewoCrankTermChain ewoPid ewoCrankMetas [] ewoCrankIx
      acceptOracleCpi = .err e t ∧ t.cpiTrace = [] := by
    have ran := ewoCrankTerm_err
    cases run : ewmaDispatchWith ewoCrankTermChain ewoPid ewoCrankMetas [] ewoCrankIx
        acceptOracleCpi with
    | ok u t =>
      rw [run] at ran
      cases ran
    | err e t =>
      rw [run] at ran
      exact ⟨e, t, rfl, List.isEmpty_iff.mp ran⟩
  obtain ⟨e, t, hErr, hTr⟩ := hRefused
  have hFalse : ewmaOk ewoCrankTermChain ewoPid ewoCrankMetas [] ewoCrankIx = false := by
    decide +kernel
  have hAccts := ewo_refused hFalse
  exact ⟨ewoCrankTermChain, ewoCrankLiveChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey,
    ewoPdaKey, ewoPercKey, acceptOracleCpi, e, t, post, ewoCrankTermBounds,
    ewoCrankLiveBounds ewoCrankIx (by decide), by decide, rfl, hTermSt, hLiveSt,
    hErr, hTr, hFalse, hAccts, hLiveOk⟩

private def ewoSettleTermChain : Chain :=
  ewoSettleChain 220 STATE_LIVE MODE_TERMINAL 200 110_000 210

private def ewoSettleAhChain : Chain :=
  ewoSettleChain 220 STATE_LIVE MODE_AFTER_HOURS 200 110_000 210

private theorem ewoSettleTermBounds :
    AgaveTxBounds ewoSettleTermChain ewoSettleMetas [] ewoSettleIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoSettleMetas, triggerSettleMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoSettleAhBounds :
    AgaveTxBounds ewoSettleAhChain ewoSettleMetas [] ewoSettleIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoSettleMetas, triggerSettleMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoSettleTermLive : EwmaLive ewoSettleTermChain ewoSettleMetas := by
  intro k hW a hA
  simp only [ewoSettleMetas, triggerSettleMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hW
  subst hW
  have h1 : a.lamports = 1 := by
    have hEq : ewoSettleTermChain.accts ewoCfgKey =
        some (mkInitEwmaAcct STATE_LIVE MODE_TERMINAL 200 0 100 500 100 500 10_000 500_000 100_000) := rfl
    rw [hEq] at hA
    cases hA
    rfl
  rw [h1]
  decide

private theorem ewoSettleTerm_ok :
    ewmaOk ewoSettleTermChain ewoPid ewoSettleMetas [] ewoSettleIx = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem ewmaTriggerSettleMonotonicAndFrameNV_proved : EwmaTriggerSettleMonotonicAndFrameNV := by
  have committed : ((runEwma ewoSettleTermChain ewoPid ewoSettleMetas [] ewoSettleIx).accts
      ewoCfgKey).any (fun a => decide (EwmaImmutableEq (readEwma a.data)
        (readEwma (ewoSettleTermChain.acctOrEmpty ewoCfgKey).data)) &&
        (readEwma a.data).state == STATE_SETTLING) = true := by
    decide +kernel
  obtain ⟨a', hAccts, holds⟩ := (Option.any_eq_true _ _).mp committed
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at holds
  exact ⟨ewoSettleTermChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPercKey, a',
    ewoSettleTermBounds, ewoSettleTermLive, by decide, rfl,
    by decide +kernel, by decide +kernel, ewoSettleTerm_ok, hAccts, holds.1, holds.2⟩

theorem ewmaTriggerSettleRejectsAfterHoursOrPrematureNV_proved :
    EwmaTriggerSettleRejectsAfterHoursOrPrematureNV := by
  have hAhMode : (readEwma (ewoSettleAhChain.acctOrEmpty ewoCfgKey).data).mode =
      MODE_AFTER_HOURS := by decide +kernel
  have hTermMode : (readEwma (ewoSettleTermChain.acctOrEmpty ewoCfgKey).data).mode =
      MODE_TERMINAL := by decide +kernel
  have hFalse : ewmaOk ewoSettleAhChain ewoPid ewoSettleMetas [] ewoSettleIx = false := by
    decide +kernel
  exact ⟨ewoSettleAhChain, ewoSettleTermChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey,
    ewoPercKey, ewoSettleAhBounds, ewoSettleTermBounds, by decide, rfl, hAhMode, hTermMode,
    hFalse, ewo_refused hFalse, ewoSettleTerm_ok⟩

theorem ewmaUnknownOpRejectsNV_proved : EwmaUnknownOpRejectsNV := by
  obtain ⟨post, hGood⟩ := ewoCrankLive_ok
  let ixBad : ByteArray := ⟨#[3]⟩
  obtain ⟨⟨e, t, hErr, hTr⟩, hFalse, hAccts⟩ :=
    ewmaUnknownOpRejects_proved ewoCrankLiveChain ewoPid ewoCrankMetas [] ixBad acceptOracleCpi
      (ewoCrankLiveBounds ixBad (by decide)) (Or.inr (by decide))
  exact ⟨ewoCrankLiveChain, ewoPid, ewoCrankMetas, ixBad, ewoCrankIx, acceptOracleCpi,
    e, t, post, ewoCrankLiveBounds ixBad (by decide),
    ewoCrankLiveBounds ewoCrankIx (by decide), by decide, by decide,
    hErr, hTr, hFalse, hAccts, hGood⟩

/-- Complete Half 2 `EwmaOracle` master bundle: the universal promises and the `*NV` witnesses. -/
theorem ewmaOracle_complete : EwmaOraclePromises := by
  unfold EwmaOraclePromises
  exact ⟨EwmaInit.initPromises,
    EwmaCrankProgram.crankProgram,
    EwmaCrankPlan.crankPromises,
    EwmaSettle.settlePromises,
    EwmaLatch.settlePriceIsFinal,
    EwmaLatch.settingsFixed,
    ewmaUnknownOpRejects_proved,
    ewmaCrankGuardAndBoundsNV_proved,
    ewmaCrankRejectsTerminatedOrSpoofedNV_proved,
    ewmaCrankPythLoadedNV_proved,
    ewmaCrankSettlingNV_proved,
    ewmaCrankAfterHoursNV_proved,
    ewmaTriggerSettleMonotonicAndFrameNV_proved,
    ewmaTriggerSettlePythNV_proved,
    ewmaTriggerSettleRejectsAfterHoursOrPrematureNV_proved,
    ewmaUnknownOpRejectsNV_proved⟩

/-- Combined Phase 6 Companion Oracles master bundle (`OracleAdapter` + `EwmaOracle`). -/
theorem oracles_all_complete : OraclesAllPromises := by
  unfold OraclesAllPromises
  exact ⟨oracleAdapter_complete, ewmaOracle_complete⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.")

end Percolator.Oracles.Proofs
